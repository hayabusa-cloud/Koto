import FacetDerive

/-! An executable client of the general compiler. All three runs use
the same sites, old traffic, graph, placement options and prices.
Only the source answer to the proposed letter varies. -/
open Koto.Braid Koto.Facet
namespace Example

abbrev Bits := Fin 2 → Bool
abbrev Inputs2 := Fin 2 → Bits
abbrev Rule := Bits → Bool
abbrev Offer := Fin 5

def two := indices 2
def a := layout 2

def put (q : Fin 4) (t : Fin 2) := a.pack (push (a.unpack q) t)

def network : Network (Fin 4) (Fin 2) :=
  ⟨0,indices 4,two,fun q t r => put q t == r⟩

def world (rule : Rule) : World (Fin 4) (Fin 3) Bool where
  answer q op := op != 2 || rule (a.unpack q)
  next q op := if h : op.val < 2 then put q ⟨op.val,h⟩ else q

def labels : Labels (Fin 2) (Fin 3) Bool :=
  ⟨fun t => t.castSucc,fun _ => true⟩

-- The first site supplies either resource. The second has two
-- interchangeable sources for resource 1. Each old report is one bit.
def pool (x : Inputs2) : Bits :=
  fun t => x 0 t || (t == 1 && ((x 1 0) || (x 1 1)))

def base (_ : Fin 2) (_ : Fin 1) (_ : Fin 2) := true
def limit (p : Offer) (i : Fin 2) :=
  if i == 0 then #[0,1,1,2,2][p.val]! else #[0,0,1,0,2][p.val]!
def fee (p : Offer) := #[1,2,3,5,7][p.val]!

-- Cache the wait checker by requested receipt set.
def decisions (r : Rule) :=
  Vector.ofFn fun q : Fin 4 =>
    accepted two a.unpack network
      (pass (world r) network labels id (indices 4) (indices 3) 2 true) (a.unpack q)

abbrev wires (p : Offer) :=
  fun i => Fin 1 ⊕ Fin (limit p i)

def ports (p : Offer) : Cover (Sigma (wires p)) where
  items := two.items.flatMap fun i =>
    (combine (indices 1) (indices (limit p i))).items.map (Sigma.mk i)
  full x := by
    obtain ⟨i,k⟩ := x
    exact List.mem_flatMap.mpr ⟨i,two.full _,
      List.mem_map.mpr ⟨k,(combine (indices 1) (indices (limit p i))).full _,rfl⟩⟩

-- Retain the selected supports by value. This avoids embedding
-- provision in the inner loop that constructs the page.
@[noinline] def retained {h : Nat} (f : Fin 1 ⊕ Fin h → Bits) :=
  (a.pack (f (.inl 0)), Vector.ofFn fun j => a.pack (f (.inr j)))

def reuse {h : Nat} (row : Fin 4 × Vector (Fin 4) h) : Fin 1 ⊕ Fin h → Bits :=
  Sum.elim (fun _ => a.unpack row.1) (fun j => a.unpack (row.2.get j))

-- All offers compare the same client observations.
@[noinline] def comparisons (probe : Fin 2 → Probe (Fin 2)) :=
  Vector.ofFn fun i => flat (fun x y => probe i (a.unpack x) (a.unpack y))

@[noinline] def exercise (p : Offer) (r : Rule)
    (test : Inputs2 → Fin 1 → Bits → Bool)
    (left : Fin 4 × Vector (Fin 4) (limit p 0))
    (right : Fin 4 × Vector (Fin 4) (limit p 1)) : IO Unit := do
  let send : (i : Fin 2) → wires p i → Bits :=
    Fin.cases (reuse left) (Fin.cases (reuse right) (fun i => Fin.elim0 i))
  letI : DecidableEq (Sigma (wires p)) := by
    rintro ⟨i,r⟩ ⟨j,s⟩
    by_cases e : i = j
    · subst j
      exact if h : r = s then isTrue (h ▸ rfl) else isFalse (by intro k; cases k; exact h rfl)
    exact isFalse (fun k => e (congrArg Sigma.fst k))
  let bus := packCover (ports p)
  for z in (indices 4).items do
    let tab := page a two bus send (fun x _ => test x 0 (a.unpack z)) ()
    for qs in (assignments (indices 4) 2).items do
      let x := fun i => a.unpack (qs i)
      let (bit,cost) := Koto.Braid.read tab (address two bus send x)
      unless bit == some (r (joinBits (pool x) (a.unpack z))) && cost == 1 do
        throw (IO.userError "invalid service")

@[noinline] def solve (name : String) (r : Rule) (waits : Vector Bool 4) : IO Unit := do
  let test := fun (x : Inputs2) (_ : Fin 1) (z : Bits) =>
    waits.get (a.pack (joinBits (pool x) z))
  let matrices := comparisons (client a a (indices 1) test)
  let questions := fun i x y => (matrices.get i).get (index (a.pack x) (a.pack y))
  let ok := fun p => available two (indices 1) a two base questions (limit p)
  let some p := pick (indices 5) ok fee | throw (IO.userError "no placement")
  if h : ok p = true then
    let plan := routes two (indices 1) a base questions (limit p) h
    exercise p r test (retained (plan 0)) (retained (plan 1))
    let bits := s!"extra bits {limit p 0} + {limit p 1}"
    let pageSize := 2^(ports p).items.length
    IO.println s!"{name}  fee {fee p}  {bits}  page entries {pageSize}  waits {waits.toList}"
  else throw (IO.userError "infeasible winner")

def showPlan (name : String) (r : Rule) : IO Unit := solve name r (decisions r)

end Example

def main : IO Unit := do
  Example.showPlan "either" (fun x => x 0 || x 1)
  Example.showPlan "first " (fun x => x 0)
  Example.showPlan "both  " (fun x => x 0 && x 1)
