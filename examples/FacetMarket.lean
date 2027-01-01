import FacetSelect

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I X U : Type} {n h : Nat} {ct : Cover T} {ci : Cover I}
  {a : Layout T n} {v : Bag T → V} {f : I → T → Bool} {cmp : Probe T}

def supply (a : Layout T n) (p : Fin h → Fin n) := fun i => a.unpack (p i)

def packetCode (a : Layout T n) (f : I → T → Bool) (p : Fin h → Fin n) :=
  Sum.elim f (supply a p)

theorem combined {p : Fin h → Fin n} :
    status (groups (packetCode a f p)) =
      augmented (status (groups f)) (status (groups (supply a p))) := by
  funext x i
  cases i <;> rfl

variable [BEq T] [LawfulBEq T]

def provision (ct : Cover T) (ci : Cover I) (a : Layout T n) (f : I → T → Bool)
    (cmp : Probe T) (h : Nat) :=
  (assignments (indices n) h).items.find? fun p =>
    admits a ct (combine ci (indices h)) (packetCode a f p) cmp

theorem provisioned {p : Fin h → Fin n} (e : Exact cmp v)
    (k : provision ct ci a f cmp h = some p) :
    Reads (status (groups (packetCode a f p))) v := by
  unfold provision at k
  have ok := List.find?_some k
  exact (admitsIff e).mp ok

theorem feasible (e : Exact cmp v) :
    (provision ct ci a f cmp h).isSome = true ↔
    Coloring (status (groups f)) v (Fin h) := by
  constructor
  · intro l
    obtain ⟨p,k⟩ := Option.isSome_iff_exists.mp l
    have r := provisioned e k
    rw [combined] at r
    exact colorNecessary (fun _ _ => report) ⟨_,fun _ _ => report,r⟩
  rintro ⟨color,c⟩
  let p := fun i => Classical.choose (express a (keys color i))
  have s : groups (supply a p) = keys color :=
    funext fun i => Classical.choose_spec (express a (keys color i))
  have ok : admits a ct (combine ci (indices h)) (packetCode a f p) cmp = true := by
    rw [admitsIff e,combined,s]
    exact colored (fun _ _ => report) c
  cases k : provision ct ci a f cmp h with
  | some q => rfl
  | none =>
    unfold provision at k
    have l := List.find?_eq_none.mp k p ((assignments (indices n) h).full _)
    simp [ok] at l

variable [DecidableEq U] {view : (U → Bag T) → V} {tests : U → Probe T}
  {c : Cover U} {base : U → I → T → Bool}

def available (ct : Cover T) (ci : Cover I) (a : Layout T n) (c : Cover U)
    (base : U → I → T → Bool) (tests : U → Probe T) (limit : U → Nat) :=
  c.items.all fun i => (provision ct ci a (base i) (tests i) (limit i)).isSome

theorem availableIff (e : ∀ i, Exact (tests i) (localView view i)) {limit : U → Nat} :
    available ct ci a c base tests limit = true ↔
    Deploys (fun i => status (groups (base i))) view (fun i => Fin (limit i)) := by
  rw [available,every,distribute c (fun _ _ _ => report)]
  exact forall_congr' (fun i => feasible (e i))

theorem place (ct : Cover T) (ci : Cover I) (a : Layout T n) (c : Cover U)
    (offers : Cover X) (fee : X → Nat) (limit : X → U → Nat)
    (base : U → I → T → Bool) (e : ∀ i, Exact (tests i) (localView view i)) :
    Optimal (fun p => Deploys (fun i => status (groups (base i))) view
      (fun i => Fin (limit p i))) fee
      (pick offers (fun p => available ct ci a c base tests (limit p)) fee) :=
  optimal offers fee fun _ => availableIff e

end Koto.Facet
