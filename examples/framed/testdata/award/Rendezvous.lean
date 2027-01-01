import Init

/-! A private exchange commits once at both participants. Each participant
    remembers its own order, including the full labels of its exchanges. -/
namespace Koto.Port.Rendezvous

variable {E : Type} (ends : E → Nat × Nat)

def view (i : Nat) (xs : List E) : List E :=
  xs.filter fun e => i == (ends e).1 || i == (ends e).2

def Agrees (xs ys : List E) := ∀ i, view ends i xs = view ends i ys

variable [DecidableEq E]

-- Participants absent from the history have an empty view.
def ready (past plan : List E) : Bool :=
  let fits i := (view ends i past).isPrefixOf (view ends i plan)
  past.all fun e => fits (ends e).1 && fits (ends e).2

theorem ready_iff (past plan : List E) :
    ready ends past plan ↔ ∀ i, view ends i past <+: view ends i plan := by
  simp only [ready,List.all_eq_true,Bool.and_eq_true_iff,List.isPrefixOf_iff_prefix]
  constructor
  · intro h i
    by_cases seen : ∃ e ∈ past, i = (ends e).1 ∨ i = (ends e).2
    · obtain ⟨e,mem,rfl | rfl⟩ := seen
      · exact (h e mem).1
      · exact (h e mem).2
    · have empty : view ends i past = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e mem
        simpa using fun eq => seen ⟨e,mem,eq⟩
      simp [empty]
  · exact fun h _ _ => ⟨h _,h _⟩

-- Delete just one occurrence, even if the same pair repeats an exchange.
def pending (past plan : List E) := past.foldl List.erase plan

private theorem project (f : E → Bool) (e : E) (xs : List E) :
    (xs.erase e).filter f = if f e then (xs.filter f).erase e else xs.filter f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : x = e
    · subst x
      cases h : f e <;> simp [h]
    · cases hx : f x <;> cases he : f e <;> simp [eq,hx,he,ih]

/-- One suffix works for all participants. It accounts for exactly the
    unused occurrences, even when independent pairs ran out of order. -/
theorem resume {past plan : List E} (ok : ready ends past plan) :
    Agrees ends (past ++ pending past plan) plan ∧
    (past ++ pending past plan).Perm plan := by
  replace ok := (ready_iff _ _ _).mp ok
  induction past generalizing plan with
  | nil => exact ⟨fun _ => rfl, .refl _⟩
  | cons e past ih =>
    have mem : e ∈ plan := by
      have seen : e ∈ view ends (ends e).1 (e :: past) := by simp [view]
      exact (List.mem_filter.mp ((ok _).mem seen)).1
    have peel (i : Nat) (xs tail : List E) :
        view ends i (e :: xs) ++ tail = view ends i plan ↔
        view ends i xs ++ tail = view ends i (plan.erase e) := by
      obtain ⟨_,h⟩ := ok i
      unfold view at h ⊢
      rw [project,← h]
      cases a : (i == (ends e).1 || i == (ends e).2) <;> simp [a]
    have step (i : Nat) : view ends i past <+: view ends i (plan.erase e) := by
      obtain ⟨tail,h⟩ := ok i
      exact ⟨tail,(peel i _ _).mp h⟩
    obtain ⟨same,perm⟩ := ih step
    refine ⟨?_,(perm.cons e).trans (List.perm_cons_erase mem).symm⟩
    intro i
    change view ends i (e :: (past ++ pending past (plan.erase e))) = _
    rw [← List.append_nil (view ends i (e :: _)),peel,List.append_nil,same i]

/-- If any continuation works, the check accepts. -/
theorem feasible (past plan : List E) :
    ready ends past plan ↔ ∃ rest, Agrees ends (past ++ rest) plan := by
  constructor
  · exact fun ok => ⟨_,(resume ends ok).1⟩
  · rintro ⟨rest,same⟩
    apply (ready_iff _ _ _).mpr
    exact fun i => ⟨view ends i rest, by rw [← same i]; simp [view]⟩

-- Reading committed ports in plan order can rearrange independent
-- exchanges. It must account for the same occurrences as the live run.
theorem reconstruct {past old : List E} {used : E → Bool}
    (ok : ready ends past old) (seen : past.Perm (old.filter used)) :
    Agrees ends past (old.filter used) := by
  intro i
  have all : past.filter used = past := List.filter_eq_self.mpr fun e h =>
    (List.mem_filter.mp (seen.mem_iff.mp h)).2
  have size : (view ends i past).length = (view ends i (old.filter used)).length :=
    (seen.filter _).length_eq
  have commute (xs : List E) :
      view ends i (xs.filter used) = (view ends i xs).filter used := by
    simp only [view,List.filter_filter,Bool.and_comm]
  apply List.IsPrefix.eq_of_length _ size
  obtain ⟨tail,h⟩ := (ready_iff _ _ _).mp ok i
  refine ⟨tail.filter used,?_⟩
  rw [commute,← h,List.filter_append,← commute,all]

theorem samePlan {xs ys : List E} (same : Agrees ends xs ys) (perm : xs.Perm ys)
    (plan : List E) :
    ready ends xs plan = ready ends ys plan ∧ pending xs plan = pending ys plan := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    unfold Agrees at same
    simp only [ready_iff,same]
  · clear same
    induction perm generalizing plan with
    | nil => rfl
    | cons e _ ih => exact ih (plan.erase e)
    | swap a b xs => simp only [pending,List.foldl_cons,List.erase_comm a b]
    | trans _ _ ih₁ ih₂ => exact (ih₁ plan).trans (ih₂ plan)

#print axioms reconstruct
#print axioms samePlan
#print axioms resume
#print axioms feasible
end Koto.Port.Rendezvous
