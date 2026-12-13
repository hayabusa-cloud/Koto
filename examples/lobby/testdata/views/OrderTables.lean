import OrderRoom

/-! Compile the complete graph twice. Only the prices of A → B
and B → C change. The three observers and their endpoints stay fixed. -/
namespace Koto.Regions.SixTables.Repeat
open SignalCut
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def silent : Edges Mode := fun _ _ => false

private def chain (ab bc : Bool) : Network Mode :=
  ⟨id,fun i j => (ab && i == .bit && j == .four) || (bc && i == .four && j == .residue)⟩

theorem pairwise :
    Feasible (chain true false) silent ∧ Feasible (chain false true) silent ∧
    ¬ Feasible (chain true true) silent := by
  simp only [placement]
  refine ⟨⟨fun _ => true,?_⟩,⟨fun _ => false,?_⟩,fun both => ?_⟩
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> decide
  · exact ((paths _ _).mp both).2 .residue
      (.step (i := .four) (.step (i := .bit) (.source rfl) rfl rfl) rfl rfl) rfl

def demo : Network Mode := ⟨id,fun i j => i != j⟩

private def sites : List Mode := [.bit,.four,.residue]

private def fees (late : Bool) : List (Mode × Mode × Nat) :=
  [(.bit,.four,if late then 5 else 1),(.four,.residue,if late then 1 else 5),
   (.bit,.residue,1),(.residue,.bit,1),(.residue,.four,1),(.four,.bit,1)]

def choice (late : Bool) := SignalCut.plan (graph demo) sites (fees late)

def marked (late : Bool) := signals (graph demo) (choice late)

/-- Both optima cost four. Only one of A → B and B → C
needs an alternate entry. -/
theorem solution (late : Bool) :
    marked late .bit .four = (!late) ∧ marked late .four .residue = late ∧
    price (fees late) (marked late) = 4 ∧ Feasible demo (marked late) ∧
    ∀ budget, Feasible demo budget → 4 ≤ price (fees late) budget := by
  have selected : marked late .bit .four = (!late) ∧ marked late .four .residue = late ∧
      price (fees late) (marked late) = 4 := by cases late <;> decide
  have best := optimal demo sites (by intro i; cases i <;> decide) (fees late)
  exact ⟨selected.1,selected.2.1,selected.2.2,best.1,fun _ h =>
    Nat.le_trans (Nat.le_of_eq selected.2.2.symm) (best.2 _ h)⟩

#koto_audit pairwise
#koto_audit solution

private def code (m : Mode) : Q m → Nat
  | .inl q => number m q
  | .inr d => (rows m).length - 2 + d.toNat

/-- The extra cell, if any, always belongs to the same source
state. Its position is implicit in the row length. -/
private def table (f : Mode → Bool) (a b : Mode) : List Nat :=
  if demo.edge a b then
    let send := move a (f a) b (f b)
    (rows a).map (code b ∘ send false) ++
      if signalOn a (f a) b (f b) then [code b (send true (key a))] else []
  else []

private def matrix (late : Bool) :=
  sites.map fun a => sites.map fun b => table (choice late) a b

private def pos : Mode → Nat
  | .bit => 0
  | .four => 1
  | .residue => 2

private def index (m : Mode) (q : Q m) (k : Cut) (length : Nat) :=
  let width := (rows m).length
  let special := if m = .residue then 1 else 0
  if length > width ∧ code m q = special ∧ k = .afterOne then width else code m q

private theorem read_entry (a b : Mode) (edge : demo.edge a b = true)
    (f : Mode → Bool) (q : Q a) (k : Cut) :
    let row := table f a b
    row[index a q k row.length]? = some (code b (build demo f a b k q)) := by
  have stored : (rows a)[code a q]? = some q := by
    rcases q with q|d
    · cases a <;> revert q <;> simp only [State] <;> decide
    · cases a <;> cases d <;> decide
  have inside := (List.getElem?_eq_some_iff.mp stored).choose
  have special : code a (key a) = (if a = .residue then 1 else 0) := by cases a <;> rfl
  have same : code a q = code a (key a) ↔ q = key a := by
    constructor
    · intro eq
      rw [eq] at stored
      have atKey : (rows a)[code a (key a)]? = some (key a) := by cases a <;> rfl
      exact Option.some.inj (stored.symm.trans atKey)
    · exact fun eq => congrArg _ eq
  simp only [table,edge,ite_true,index,← special,same,List.length_append,List.length_map]
  change _ = some (code b (move a (f a) b (f b) (label a (f a) b (f b) k q) q))
  unfold label
  cases on : signalOn a (f a) b (f b)
  · rw [ite_eq_right (by simp),List.getElem?_append_left (by simpa using inside)]
    simp [stored]
  · simp only [ite_true,Bool.true_and]
    split
    · rename_i h
      rw [h.2.1,h.2.2,List.getElem?_append_right (by simp)]
      simp
    · rename_i h
      have hidden : (q == key a && k == Cut.afterOne) = false := by
        apply Bool.eq_false_iff.mpr
        intro eq
        simp only [Bool.and_eq_true,beq_iff_eq] at eq
        exact h ⟨by simp,eq⟩
      rw [List.getElem?_append_left (by simpa using inside)]
      rw [hidden]
      simp [stored]

theorem lookup (late : Bool) (a b : Mode) (edge : demo.edge a b = true) (k : Cut) (q : Q a) :
    let entry := do
      let targets ← (matrix late)[pos a]?
      let row ← targets[pos b]?
      row[index a q k row.length]?
    entry = some (code b (build demo (choice late) a b k q)) := by
  have site (m : Mode) : sites[pos m]? = some m := by cases m <;> rfl
  simp only [matrix,List.getElem?_map,site,Option.map_some,Option.bind_eq_bind,Option.bind_some]
  exact read_entry a b edge (choice late) q k

#koto_audit lookup

private def unitFees : List (Fee demo) :=
  sites.flatMap fun a => (sites.filter (demo.edge a)).flatMap fun b =>
    (rows a).map fun q => ⟨a,b,q,1⟩

/-- Count explicit state entries. There are 30 source cells across
the six edges, including terminal indices. In this layout four
extra cells suffice and four distinct permissions are necessary. -/
theorem size (late : Bool) :
    unitFees.length = 30 ∧ (matrix late).flatten.flatten.length = 34 ∧
    cost demo unitFees (request demo (choice late)) = 4 ∧
    ∀ cells p, Permitted demo p cells → Correct demo p → 4 ≤ cost demo unitFees cells := by
  have count : (matrix late).flatten.flatten.length = 34 ∧
      cost demo unitFees (request demo (choice late)) = 4 := by cases late <;> decide
  refine ⟨by decide,count.1,count.2,?_⟩
  intro cells p valid ok
  have best := optimal_cells demo sites (by intro i; cases i <;> decide) unitFees
  have lower := best.2.2.2 cells p ((permissions demo p cells).mp valid) ((exact_room demo p).mpr ok)
  exact Nat.le_trans (Nat.le_of_eq (by decide)) lower

#koto_audit size

def exportChanges (basePath : String) : IO Unit := do
  let out := Lean.toJson (bits.map matrix)
  IO.FS.writeFile (basePath ++ "-repeat.json") (out.compress ++ "\n")

end Koto.Regions.SixTables.Repeat
