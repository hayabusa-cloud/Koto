import WeftLower
import FacetSynthesis

namespace Koto.Weft
open Braid

variable {s m n : Nat} (c : Circuit s m n) (a : Mask m)

theorem answers : feasible c a ↔
    ∀ i x y, key c a (labels c a) i (c.due i) x = key c a (labels c a) i (c.due i) y →
      c.answer i x = c.answer i y := by
  have eq (i : Fin s) (x y : Fin n) :
      key c a (labels c a) i (c.due i) x = key c a (labels c a) i (c.due i) y ↔
      same (plant c) (slots c a) (best (plant c) (slots c a)) i (c.due i) x y := by
    rw [same_best,← memory c a (faithful_wires c a _) _ _ (byDue c i)]
    exact Iff.rfl
  rw [feasible,handles_best]
  constructor
  · exact fun h i x y k => h i _ x y ((eq i x y).mp k) rfl
  rintro h i _ x y k rfl
  exact h i x y ((eq i x y).mpr k)

def assess (r : Vector (Word n) m) :=
  (List.finRange s).all fun i =>
    let v := Vector.ofFn (key c a (fun j => (r.get j).get) i (c.due i))
    (List.finRange n).all fun x => (List.finRange n).all fun y =>
      !(v.get x == v.get y) || c.answer i x == c.answer i y

def test := assess c a (layer c a (limit c))

theorem reflects : test c a = true ↔ feasible c a := by
  rw [answers]
  simp [test,assess,fetched]
  constructor
  · exact fun h i x y k => (h i x y).resolve_left (fun n => n k)
  intro h i x y
  exact Classical.or_iff_not_imp_left.mpr fun k => h i x y (Classical.byContradiction k)

def masks (m : Nat) : Cover (Mask m) :=
  Facet.assignments ⟨[false,true],by intro b; cases b <;> simp⟩ m

variable {P : Type} (places : Cover P) (instantiate : P → Circuit s m n)
  (allowed : P → Mask m → Bool) (price : P × Mask m → Nat)

def eligible (x : P × Mask m) := allowed x.1 x.2 = true ∧ feasible (instantiate x.1) x.2

def plan := Facet.pick (cross places (masks m))
  (fun x => allowed x.1 x.2 && test (instantiate x.1) x.2) price

/-- Placement-dependent calendars are checked against every legal
encoder by reflection. There is no assumption that some plan works. -/
theorem minimum :
    Facet.Optimal (eligible instantiate allowed) price (plan places instantiate allowed price) :=
  Facet.optimal _ price (by intro x; simp only [Bool.and_eq_true,reflects,eligible])

end Koto.Weft
