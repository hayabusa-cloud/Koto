import SkiffFair

namespace Koto.Skiff
variable {E K : Type}

/-- Source judgments for an issued version and a reading version.
An irrelevant sender/reader pair accepts every row. -/
abbrev Law (E K : Type) := E → E → Bool → Bool → K → Bool

def Stable (d : Law E K) := ∀ i j k,
  d i j false false k = true ∧ d i j false true k = true ∧ d i j true true k = true

def need (d : Law E K) : Edges E := fun i j => ∃ k, d i j true false k ≠ true

def Serves (d : Law E K) (u : Mark E) :=
  ∀ i j a b k, (a = true → u i) → (b = true ↔ u j) → d i j a b k = true

theorem ends (d : Law E K) (start : Serves d (fun _ => False))
    (finish : Serves d (fun _ => True)) : Stable d :=
  fun i j k => ⟨start i j false false k (by simp) (by simp),
    finish i j false true k (by simp) (by simp),finish i j true true k (by simp) (by simp)⟩

theorem propagate {D : Edges E} {u : Mark E} (g : ∀ i j, D i j → u i → u j) :
    Cut (close D) u := by
  intro i j t h
  induction h with
  | stay => exact t
  | next d _ ih => exact ih (g _ _ d t)

theorem mixed {d : Law E K} (s : Stable d) : Serves d = Cut (close (need d)) := by
  funext u
  apply propext
  constructor
  · intro g
    apply propagate
    rintro i j ⟨k,t⟩ x
    exact Classical.byContradiction fun n =>
      t (g i j true false k (fun _ => x) (by simp [n]))
  intro c i j a b k l r
  obtain ⟨f,o,t⟩ := s i j k
  cases a <;> cases b
  · exact f
  · exact o
  · exact Classical.byContradiction fun bad =>
      Bool.false_ne_true (r.mpr (c (l rfl) (edge ⟨k,bad⟩)))
  exact t

theorem minimal {d : Law E K} (s : Stable d) :
    must (Serves d) = close (need d) := by rw [mixed s,recover]

/-- Independent specification of rollout by a sequence of authorized edits.
The source mentions only the rows that must be served at each boundary. -/
inductive Install (P : Policy E) (C : Permit E) : Mark E → Prop where
  | beginAt (start : P (fun _ => False)) : Install P C (fun _ => False)
  | edit {u v} (r : Install P C u) (add : Sub u v) (small : Small (Extra u v))
      (ok : C.ok (Extra u v)) (safe : P v) : Install P C v

theorem install {R : Order E} {C : Permit E} {u} :
    Install (Cut R) C u ↔ Built R C u := by
  constructor
  · intro h
    induction h with
    | beginAt => exact .stop _
    | edit _ e f g c ih => exact .push ih ⟨e,c,f,g⟩
  intro h
  unfold Built at h
  induction h with
  | stop => exact .beginAt (regular _).empty
  | push _ s ih => exact .edit ih s.keep s.finite s.auth s.closed

theorem Install.valid {P : Policy E} {C : Permit E} {u} (r : Install P C u) :
    P (fun _ => False) ∧ P u := by
  induction r with
  | beginAt a => exact ⟨a,a⟩
  | edit _ _ _ _ b ih => exact ⟨ih.1,b⟩

theorem buffered {d : Law E K} {C : Permit E} {u v}
    (_r : Install (Serves d) C u) (t : Install (Serves d) C v)
    (f : Sub u v) (i j : E) (a b : Bool) (k : K)
    (posted : a = true ↔ u i) (read : b = true ↔ v j) : d i j a b k = true :=
  t.valid.2 i j a b k (fun h => f _ (posted.mp h)) read

end Koto.Skiff
