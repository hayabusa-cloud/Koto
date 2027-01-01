import SkiffRun

namespace Koto.Skiff
variable {E : Type} {R : Order E} {C : Permit E} {u v : Mark E}

theorem pastCut (R : Order E) (e : E) : Cut R (R e) := fun _ _ => R.via

theorem Built.authorized (h : Built R C u) (x : E) (hx : u x) :
    C.ok (Together R x) := by
  unfold Built at h
  induction h with
  | stop => exact False.elim hx
  | @push a b t s ih =>
    by_cases f : a x
    · exact ih f
    apply C.less _ s.auth
    exact fun y q => ⟨s.closed hx q.1,fun g => f (Built.cut t g q.2)⟩

theorem gather (R : Order E) (C : Permit E) (u : Mark E)
    (each : ∀ x, u x → Built R C (R x)) (l : List E) :
    Built R C (fun e => ∃ x ∈ l, u x ∧ R x e) := by
  induction l with
  | nil =>
    have a : (fun e => ∃ x ∈ ([] : List E), u x ∧ R x e) = fun _ => False := by simp
    rw [a]
    exact .stop _
  | cons a l ih =>
    have eq : (fun e => ∃ x ∈ a::l, u x ∧ R x e) =
        SumOf (fun e => u a ∧ R a e) (fun e => ∃ x ∈ l, u x ∧ R x e) := by
      funext e
      simp only [SumOf,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [eq]
    apply Built.union _ ih
    by_cases p : u a
    · simpa only [p,true_and] using each a p
    simp only [p,false_and]
    exact .stop _

theorem collect (fin : Small u) (cut : Cut R u)
    (each : ∀ x, u x → Built R C (R x)) : Built R C u := by
  obtain ⟨l,h⟩ := fin
  have e : (fun a => ∃ x ∈ l, u x ∧ R x a) = u := by
    funext a
    apply propext
    exact ⟨fun ⟨_,_,c,b⟩ => cut c b,fun g => ⟨a,h a g,g,R.self a⟩⟩
  exact e ▸ gather R C u each l

theorem principal (x : E) (l : List E) (fin : ∀ y, R x y → y ∈ l)
    (ok : ∀ y, R x y → C.ok (Together R y)) : Built R C (R x) := by
  classical
  suffices goal : ∀ n (k : List E), k.length ≤ n →
      ∀ a, (∀ y, R a y → y ∈ k) → (∀ y, R a y → C.ok (Together R y)) →
      Built R C (R a) from goal _ l (Nat.le_refl _) x fin ok
  intro n
  induction n with
  | zero =>
    intro k a e c _
    have h := c e (R.self e)
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero a)
    simp [eq] at h
  | succ n ih =>
    intro k bound a c h
    let before := fun i => R a i ∧ ¬R i a
    have old : Built R C before := by
      refine collect ⟨k,fun i p => c i p.1⟩ ?_ ?_
      · intro i j p q
        exact ⟨R.via p.1 q,fun t => p.2 (R.via q t)⟩
      intro i g
      apply ih (k.erase a)
      · rw [List.length_erase_of_mem (c a (R.self a))]
        omega
      · intro y m
        have ne : y ≠ a := fun t => g.2 (t ▸ m)
        exact (List.mem_erase_of_ne ne).mpr (c y (R.via g.1 m))
      exact fun y m => h y (R.via g.1 m)
    refine Run.push old ⟨fun _ f => f.1,pastCut _ _,⟨k,fun i p => c i p.1⟩,?_⟩
    exact C.less (fun i p => ⟨p.1,Classical.byContradiction fun t => p.2 ⟨p.1,t⟩⟩)
      (h a (R.self a))

theorem realizable :
    Built R C u ↔ Cut R u ∧ Small u ∧ ∀ x, u x → C.ok (Together R x) := by
  refine ⟨fun h => ⟨h.cut,h.small,h.authorized⟩,?_⟩
  rintro ⟨c,f,h⟩
  apply collect f c
  intro i g
  obtain ⟨l,p⟩ := f
  exact principal i l (fun y t => p y (c g t)) (fun y t => h y (c g t))

def Live (R : Order E) (C : Permit E) (x : E) := ∃ u, Built R C u ∧ u x

theorem live (x : E) :
    Live R C x ↔ Small (R x) ∧ ∀ y, R x y → C.ok (Together R y) := by
  constructor
  · rintro ⟨u,h,g⟩
    exact ⟨h.small.sub (fun _ a => h.cut g a),fun y t => h.authorized y (h.cut g t)⟩
  rintro ⟨⟨l,a⟩,h⟩
  exact ⟨R x,principal x l a h,R.self x⟩

theorem Live.past {x y : E} (h : Live R C x) (t : R x y) : Live R C y := by
  obtain ⟨u,h,b⟩ := h
  exact ⟨u,h,h.cut b t⟩

theorem Live.built {x : E} (h : Live R C x) : Built R C (R x) :=
  (realizable).mpr ⟨pastCut _ _,(live x).mp h⟩

end Koto.Skiff
