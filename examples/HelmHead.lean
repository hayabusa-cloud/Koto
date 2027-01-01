import Init

/-! Scheduling needs the current local instruction and, for a stalled
instruction, a necessary next owner. There is no event graph input. -/
namespace Koto.HelmHead

inductive Head (I O S : Type) where
  | fire (label : O) (next : S)
  | wait (owner : I)
  | stop

abbrev Code (I O S : Type) := S → I → Head I O S

variable {I O S : Type} (f : Code I O S)

/-- Independently executable heads commute, including both outputs.
A wait cannot change until the named owner steps. -/
structure Laws : Prop where
  square : ∀ {s t u i j a b}, i ≠ j → f s i = .fire a t → f s j = .fire b u →
    ∃ v, f u i = .fire a v ∧ f t j = .fire b v
  hold : ∀ {s u i j k b}, f s i = .wait k → f s j = .fire b u → j ≠ k → f u i = .wait k
  final : ∀ {s u i j b}, f s i = .stop → f s j = .fire b u → f u i = .stop

inductive Run : S → List (I × O) → S → Prop where
  | nil (s) : Run s [] s
  | cons {s i a t xs u} : f s i = .fire a t → Run t xs u → Run s ((i,a)::xs) u

def Hits (i : I) (xs : List (I × O)) := i ∈ xs.map Prod.fst

/-- An executable test for the first mandatory head. The budget
counts owners inspected including the ready one. -/
def pull (s : S) : Nat → I → Option (I × O × S)
  | 0, _ => none
  | k+1,i => match f s i with
    | .stop => none
    | .wait j => pull s k j
    | .fire a t => some (i,a,t)

variable {f} {s t u : S} {i j : I} {a : O} {xs ys : List (I × O)} {n : Nat}

theorem append (l : Run f s xs t) (r : Run f t ys u) : Run f s (xs ++ ys) u := by
  induction l with
  | nil => exact r
  | cons step _ ih => exact .cons step (ih r)

theorem hit {b : O} : Hits i ((j,b)::xs) ↔ i = j ∨ Hits i xs := by
  simp [Hits]

theorem stopped (law : Laws f) (e : Run f s xs t) (h : f s i = .stop) :
    ¬ Hits i xs := by
  induction e with
  | nil => simp [Hits]
  | cons step _ ih =>
    intro m
    rcases hit.mp m with rfl|k
    · rw [h] at step
      contradiction
    exact ih (law.final h step) k

/-- Strictly shorter witness. This also excludes infinite regress
even with an infinite population of active sites. -/
theorem before (law : Laws f) (e : Run f s xs t) (h : f s i = .wait j) (m : Hits i xs) :
    ∃ ys u, Run f s ys u ∧ Hits j ys ∧ ys.length < xs.length ∧ ∀ l, Hits l ys → Hits l xs := by
  induction e with
  | nil => simp [Hits] at m
  | @cons s k b t xs u step _ ih =>
    have tail : Hits i xs := (hit.mp m).resolve_left fun eq => by
      subst i
      rw [h] at step
      contradiction
    by_cases z : k = j
    · subst k
      refine ⟨[(j,b)],t,.cons step (.nil _),hit.mpr (.inl rfl),?_,by simp [Hits]⟩
      have l := List.length_pos_of_mem tail
      simp only [List.length_map] at l
      simp [l]
    obtain ⟨ys,v,r,p,l,w⟩ := ih (law.hold h step z) tail
    exact ⟨(k,b)::ys,v,.cons step r,hit.mpr (.inr p),Nat.succ_lt_succ l,
      fun x g => hit.mpr ((hit.mp g).imp_right (w x))⟩

theorem found (law : Laws f) (p : pull f s n i = some (j,a,u)) :
    f s j = .fire a u ∧ ∀ xs t, Run f s xs t → Hits i xs → Hits j xs := by
  induction n generalizing i with
  | zero => simp [pull] at p
  | succ n ih =>
    rw [pull] at p
    split at p
    · contradiction
    next k h =>
      obtain ⟨g,z⟩ := ih p
      refine ⟨g,?_⟩
      intro xs t e m
      obtain ⟨ys,v,r,b,_,w⟩ := before law e h m
      exact w j (z ys v r b)
    next q y h =>
      cases p
      exact ⟨h,fun _ _ _ m => m⟩

theorem enough (law : Laws f) (e : Run f s xs t) (m : Hits i xs) (l : xs.length ≤ n) :
    ∃ j a u, pull f s n i = some (j,a,u) := by
  induction n generalizing xs t i with
  | zero =>
    have := List.length_pos_of_mem m
    simp only [List.length_map] at this
    omega
  | succ n ih =>
    rw [pull]
    split
    next h => exact False.elim (stopped law e h m)
    next k h =>
      obtain ⟨ys,v,r,b,g,_⟩ := before law e h m
      exact ih r b (by omega)
    next a v _ => exact ⟨i,a,v,rfl⟩

end Koto.HelmHead
