import PilotCapacity

/-! A single forced relocation after union with an alternative entry
population separates every failure of contextual substitution. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

variable {b : Block S n} {f : Move S n} {P R : S → Prop}
  {home dst : Fin k} {G : Goal k}

theorem now (h : Can b P home G) : G [] := by
  cases h with
  | done a => exact a
  | node _ a _ _ => exact a

theorem idle (b : Block S n) (P : S → Prop) (home : Fin k) :
    Can b P home (fun _ => True) := by
  induction b generalizing P home with
  | nil => exact .done trivial
  | cons f b ih =>
    exact .node ⟨fun _ => home,fun _ => 0,fun _ => 0⟩ trivial
      ⟨fun _ _ e => (e rfl).elim,fun _ _ _ _ e => (e rfl).elim⟩ (fun _ _ _ => ih _ _)

def force (dst : Fin k) (m : Nat) : Goal k
  | [] => True
  | a::_ => a.dst = dst ∧ a.width ≤ m

theorem forced [NeZero n] (diff : home ≠ dst) {m : Nat} :
    Can (f::b) P home (force dst m) ↔ Encodes (f::b) P m := by
  constructor
  · intro h
    cases h with
    | node o _ ok more =>
      have routed (q) (u : P q) : o.dest q = dst ∧ o.size (o.dest q) ≤ m := by
        let t := f q 0
        have l := now (more (o.dest q) t.1 ⟨t.2,q,u,rfl,0,rfl⟩)
        change o.dest q = dst ∧ width home (o.dest q) (o.size (o.dest q)) ≤ m at l
        have e : home ≠ o.dest q := fun a => diff (a.trans l.1)
        exact ⟨l.1,by simpa [width,e] using l.2⟩
      have ne (q) (u : P q) : home ≠ o.dest q := fun a => diff (a.trans (routed q u).1)
      exact ⟨o.send,fun q u => Nat.lt_of_lt_of_le (ok.1 _ u (ne q u)) (routed q u).2,
        fun q u r v => ok.2 _ u _ v (ne q u) ((routed q u).1.trans (routed r v).1.symm)⟩
  rintro ⟨enc,fit,ok⟩
  refine .node ⟨fun _ => dst,fun _ => m,enc⟩ trivial
    ⟨fun q u _ => fit q u,fun q u r v _ _ => ok q u r v⟩ ?_
  rintro d v ⟨_,q,_,e,_⟩
  change dst = d at e
  subst d
  simpa only [force,mark,width,ite_eq_right diff,Nat.le_refl,and_self] using
    idle b (following f P (fun _ => dst) dst v) dst

def Refines (b : Block S n) (P R : S → Prop) (home : Fin k) :=
  ∀ (U : S → Prop) (G : Goal k),
    Can b (fun q => R q ∨ U q) home G → Can b (fun q => P q ∨ U q) home G

theorem contextual [NeZero n] (diff : home ≠ dst) :
    Refines (f::b) P R home ↔ Included (f::b) P (f::b) R := by
  constructor
  · intro h q u
    obtain ⟨m,⟨enc,fit,ok⟩,least⟩ := minimumCapacity (f::b) R
    have start : Can (f::b) (fun y => R y ∨ R y) home (force dst m) :=
      (forced diff).mpr ⟨enc,fun _ a => fit _ (or_self_iff.mp a),
        fun _ a _ c => ok _ (or_self_iff.mp a) _ (or_self_iff.mp c)⟩
    have after : Can (f::b) (fun y => y = q ∨ R y) home (force dst m) := by
      apply (h R _ start).pull rfl
      intro y e
      exact ⟨y,e.imp_left (fun (z : y = q) => z.symm ▸ u),fun _ => rfl⟩
    apply Classical.byContradiction
    intro no
    have a := additional (P:=R) (q:=q) (b:=f::b) no ((forced diff).mp after)
    have le := least _ a.2
    have pos := a.1
    omega
  intro h U G t
  apply t.pull rfl
  rintro q (a|c)
  · obtain ⟨r,u,e⟩ := h _ a
    exact ⟨r,.inl u,e⟩
  exact ⟨q,.inr c,fun _ => rfl⟩

end Koto.Pilot
