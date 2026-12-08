import Proof.BufferedCheck
import Proof.ObserverSchedule

namespace Koto.Link.Buffered.Disclosure

/-- At a held receiver, test any combination of monotone progress reports.
    The candidate schedule caps the sender just before the required
    commitment and runs every other enabled action within the two limits. -/
theorem guard_iff {s f : Room n} {cap : Capacity} {z : List Turn}
    (focus sender : Fin n) (held need : Nat) (lower : Fin n → Nat)
    (last : Run cap s z f)
    (receiverBound : (localWord focus z).length ≤ held)
    (missed : (localWord sender z).length < need)
    (stalled : ∀ i : Fin n, ready cap f i = true →
      (i = focus ∧ (localWord focus z).length = held) ∨
      (i = sender ∧ (localWord sender z).length + 1 = need)) :
    (∀ {w u}, Run cap s w u → (localWord focus w).length = held →
      (∀ i : Fin n, lower i ≤ (localWord i w).length) →
      need ≤ (localWord sender w).length) ↔
      (localWord focus z).length < held ∨ ∃ i : Fin n, (localWord i z).length < lower i := by
  constructor
  · intro safe
    by_cases early : (localWord focus z).length < held
    · exact Or.inl early
    · right
      apply Classical.byContradiction
      intro covered
      have all (i : Fin n) : lower i ≤ (localWord i z).length :=
        Nat.le_of_not_lt (fun h => covered ⟨i,h⟩)
      have contradiction := safe last (by omega) all
      omega
  · intro excluded w u run heldNow observed
    apply Classical.byContradiction
    intro insufficient
    let budgets : List (Nat × Nat) := [(focus.val,held),(sender.val,need-1)]
    have fits : ∀ b ∈ budgets, Concurrent.Observer.count (Turn.view b.1) z ≤ b.2 := by
      intro b hb
      rcases (by simpa [budgets] using hb : b = (focus.val,held) ∨ b = (sender.val,need-1)) with rfl | rfl
      · exact receiverBound
      · change (localWord sender z).length ≤ need - 1
        omega
    have within : ∀ b ∈ budgets, Concurrent.Observer.count (Turn.view b.1) w ≤ b.2 := by
      intro b hb
      rcases (by simpa [budgets] using hb : b = (focus.val,held) ∨ b = (sender.val,need-1)) with rfl | rfl
      · exact Nat.le_of_eq heldNow
      · change (localWord sender w).length ≤ need - 1
        omega
    have stop : ∀ e t, Step cap f e t → ∃ b ∈ budgets,
        Concurrent.Observer.count (Turn.view b.1) z = b.2 ∧ (e.view b.1).isSome = true := by
      intro e t st
      let actor : Fin n := ⟨e.actor, e.actor_lt st.legal⟩
      rcases stalled actor st.ready with ⟨same,atLimit⟩ | ⟨same,atLimit⟩
      · refine ⟨(focus.val,held), by simp [budgets], atLimit, ?_⟩
        have eq : e.actor = focus.val := congrArg Fin.val same
        simp [Turn.view,eq]
      · refine ⟨(sender.val,need-1), by simp [budgets], ?_, ?_⟩
        · change (localWord sender z).length = need - 1
          omega
        · have eq : e.actor = sender.val := congrArg Fin.val same
          simp [Turn.view,eq]
    obtain ⟨tail,_,words⟩ := Concurrent.Observer.bounded_complete (commutes cap n) budgets
      last fits stop run within
    have le (i : Fin n) : (localWord i w).length ≤ (localWord i z).length := by
      have eq := congrArg List.length (words i)
      simp only [List.filterMap_append, List.length_append] at eq
      change (w.filterMap (Turn.view i)).length ≤ (z.filterMap (Turn.view i)).length
      omega
    rcases excluded with early | ⟨i,beyond⟩
    · have := le focus; omega
    · exact (Nat.not_lt_of_ge (Nat.le_trans (observed i) (le i))) beyond

end Koto.Link.Buffered.Disclosure
