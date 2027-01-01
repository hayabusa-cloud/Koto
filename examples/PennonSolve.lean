import PennonWire

namespace Koto.Pennon
open Braid Skiff
variable {E K W X : Type} [DecidableEq E]
variable (ce : Cover E) (ck : Cover K) (cw : Cover W) (d : Matrix E K W)

def fill : Nat → List E → List E
  | 0,u => u
  | n+1,u =>
    match ce.items.find? (fun i => decide (i ∉ u) && openAt ce ck cw d i u) with
    | none => u
    | some i => fill n (i::u)

def solve := fill ce ck cw d (ce.items.length+1) []

omit [DecidableEq E] in
theorem consSet (i : E) (u : List E) : listSet (i::u) = add i (listSet u) := by
  funext j; simp [listSet,add]

def Greatest (a : Plant E E) (u : Mark E) :=
  a.Reach u ∧ ∀ v, a.Reach v → Sub v u

theorem fill_spec (n : Nat) (u : List E) (r : (direct (meaning d)).Reach (listSet u))
    (f : u.Nodup) (l : ce.items.length < u.length + n) :
    Greatest (direct (meaning d)) (listSet (fill ce ck cw d n u)) := by
  induction n generalizing u with
  | zero =>
    have t := f.length_le_of_subset (fun i _ => ce.full i)
    omega
  | succ n ih =>
    rw [fill]
    split
    next e =>
      refine ⟨r,?_⟩
      intro v h
      induction h with
      | stop => exact fun _ t => t.elim
      | @more v i _ ok le =>
        intro j g
        rcases g with rfl|b
        · apply Classical.byContradiction
          intro z
          have m := (opened ce ck cw d j u).mpr ((direct (meaning d)).mono le ok)
          exact List.find?_eq_none.mp e _ (ce.full j)
            (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (show j ∉ u from z),m⟩)
        exact le j b
    next i e =>
      have val := List.find?_some e
      obtain ⟨t,b⟩ := Bool.and_eq_true_iff.mp val
      apply ih (i::u)
      · rw [consSet]; exact .more r ((opened _ _ _ _ _ _).mp b)
      · exact List.nodup_cons.mpr ⟨of_decide_eq_true t,f⟩
      simp only [List.length_cons]; omega

theorem largest : Greatest (direct (meaning d)) (listSet (solve ce ck cw d)) :=
  fill_spec _ _ _ _ _ _ (by
    rw [show listSet ([] : List E) = empty E by funext x; simp [listSet,empty]]
    exact .stop _) (by simp) (by simp)

def finishes := ce.items.all fun i => decide (i ∈ solve ce ck cw d)

theorem complete : finishes ce ck cw d = true ↔ (direct (meaning d)).Reach (fun _ => True) := by
  obtain ⟨r,g⟩ := largest ce ck cw d
  simp only [finishes,List.all_eq_true,ce.full,forall_const,decide_eq_true_eq]
  constructor
  · intro h
    have e : listSet (solve ce ck cw d) = (fun _ => True) :=
      funext fun i => propext ⟨fun _ => trivial,fun _ => h i⟩
    rwa [e] at r
  exact fun t i => g _ t i trivial

theorem placement (cx : Cover X) (routes : X → Matrix E K W) (fee : X → Nat) :
    Facet.Optimal (fun x => (direct (meaning (routes x))).Reach (fun _ => True)) fee
      (Facet.pick cx (fun x => finishes ce ck cw (routes x)) fee) :=
  Facet.optimal _ _ (fun _ => complete _ _ _ _)

end Koto.Pennon
