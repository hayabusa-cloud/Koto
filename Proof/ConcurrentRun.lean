/-! Finite runs in a labeled system whose distinct enabled steps commute. -/
namespace Koto.Concurrent

variable {State Event Role Port : Type}

inductive Path (step : State → Event → State → Prop) : State → List Event → State → Prop where
  | nil : Path step s [] s
  | cons : step s e t → Path step t es u → Path step s (e :: es) u

theorem Path.append {step : State → Event → State → Prop} (first : Path step s w t)
    (rest : Path step t z u) : Path step s (w ++ z) u := by
  induction first with
  | nil => exact rest
  | cons st _ ih => exact .cons st (ih rest)

structure Commutes (step : State → Event → State → Prop) (view : Role → Event → Option Port) :
    Prop where
  unique : ∀ {s a t u}, step s a t → step s a u → t = u
  diamond : ∀ {s a b t u}, step s a t → step s b u → a ≠ b →
    ∃ v, step t b v ∧ step u a v
  separate : ∀ {s a b t u}, step s a t → step s b u → a ≠ b →
    ∀ r, view r a = none ∨ view r b = none

variable {step : State → Event → State → Prop} {view : Role → Event → Option Port}

private theorem project_cons {w z : List Event} {r : Role}
    (eq : w.filterMap (view r) = z.filterMap (view r)) (a : Event) :
    (a :: w).filterMap (view r) = (a :: z).filterMap (view r) := by
  cases h : view r a <;> simp [h, eq]

private theorem project_swap {a b : Event} {r : Role}
    (disjoint : view r a = none ∨ view r b = none) (w : List Event) :
    (a :: b :: w).filterMap (view r) = (b :: a :: w).filterMap (view r) := by
  rcases disjoint with h | h
  · cases k : view r b <;> simp [h, k]
  · cases k : view r a <;> simp [h, k]

private theorem pull (law : Commutes step view) {s f u : State}
    (reference : Path step s h f) (stop : ∀ e t, ¬ step f e t) (chosen : step s b u) :
    ∃ rest, Path step u rest f ∧ (b :: rest).length = h.length ∧
      ∀ r, (b :: rest).filterMap (view r) = h.filterMap (view r) := by
  induction reference generalizing b u with
  | nil => exact (stop _ _ chosen).elim
  | @cons s a t w f first rest ih =>
    by_cases same : a = b
    · subst b
      cases law.unique first chosen
      exact ⟨w, rest, rfl, fun _ => rfl⟩
    · obtain ⟨v, second, across⟩ := law.diamond first chosen same
      obtain ⟨tail, finish, len, projections⟩ := ih stop second
      refine ⟨a :: tail, .cons across finish, ?_, ?_⟩
      · simp only [List.length_cons] at len ⊢
        omega
      · intro r
        exact (project_swap (law.separate first chosen same r) tail).symm.trans
          (project_cons (projections r) a)

/-- Any executable prefix can finish at the reference state with the same
    total length and the same sequence at each observer. -/
theorem complete_prefix (law : Commutes step view) {s u f : State} (run : Path step s w u)
    (reference : Path step s h f) (stop : ∀ e t, ¬ step f e t) :
    ∃ tail, Path step u tail f ∧ (w ++ tail).length = h.length ∧
      ∀ r, (w ++ tail).filterMap (view r) = h.filterMap (view r) := by
  induction run generalizing h with
  | nil => exact ⟨h, reference, rfl, fun _ => rfl⟩
  | @cons s a t w u first _ ih =>
    obtain ⟨remaining, rest, len, projections⟩ := pull law reference stop first
    obtain ⟨tail, finish, len', projections'⟩ := ih rest
    refine ⟨tail, finish, ?_, ?_⟩
    · simp only [List.cons_append, List.length_cons, len', ← len]
    · intro r
      exact (project_cons (projections' r) a).trans (projections r)

end Koto.Concurrent
