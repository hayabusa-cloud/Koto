import FurlFair

/-! The converse is physical. Wake on any watched nonempty FIFO,
with no peek, buffering or priority rule. A bad test has a finite
counterexecution from a drained residual. -/
namespace Koto.FurlObstruction
open FurlFlow FurlHead FurlQueue FurlEvent FurlRun RippleCut FurlEvent.Action

variable {P X : Type} [DecidableEq P] (f : Flow) (p : Nat → P) (w : Nat → P → Prop)
  (x : Nat → X)

def Correct := ∀ i es ys t q, Exec f p w x (beginAt i) (fun _ => []) es ys t q →
  (t.sent t.next → ∃ r v vs, w t.next r ∧ q r = v :: vs) ∧
  ∀ r v vs, w t.next r → q r = v :: vs → t.sent t.next ∧ p t.next = r ∧ x t.next = v

def Loaded (c : Cut) (q : FIFO P X) := ∀ j, pending c j → q (p j) ≠ []

theorem load (c q) (a : Loaded p c q) (i : Nat) :
    Loaded p (push c i) (write q (p i) (x i)) := by
  rintro j ⟨(rfl|s),h⟩
  · simp [write]
  by_cases e : p i = p j
  · simp [write,e]
  simpa [write,e] using a j ⟨s,h⟩

theorem fill {c q es} {t : Cut} (a : Loaded p c q) (eq : c.next = t.next)
    (s : Steps (dep f) (events c) es (events t)) :
    ∃ u, Exec f p w x c q es [] t u ∧ Loaded p t u := by
  induction es generalizing c q with
  | nil =>
    have e : events c = events t := by generalize events t = y at s ⊢; cases s; rfl
    obtain rfl := FurlRun.unique e
    exact ⟨_,.nil _ _,a⟩
  | cons b es ih =>
    have mem := ((items s b).mp (List.mem_cons_self ..)).1
    cases s with
    | cons r tail =>
      cases b with
      | offer i =>
        rw [← sendEq] at tail
        obtain ⟨u,e,z⟩ := ih (load _ _ _ _ a _) eq tail
        exact ⟨u,.issue ((putReady _).mp r) e,z⟩
      | accept i =>
        have z := ((getReady _).mp r).1
        change i < t.next at mem
        omega

theorem counter (ok : Correct f p w x) : Protected f p w := by
  intro i j lt watch
  by_cases a : f.paid i j
  · exact .inl a
  let t := cone f i j
  have sub : Sub (events (beginAt i)) (events t) := by
    rintro (k|k) h
    · exact .inl h
    exact h
  have s : ∃ es, Steps (dep f) (events (beginAt i)) es (events t) := by
    apply complete (xs := pool (j+1)) rank ranked (legal.mp (witness _ _ _ a)) sub
    rintro (k|k) h no
    · rw [covered]
      change k < j+1
      rcases h with l|rfl|e
      · omega
      · omega
      have := f.back e
      omega
    exact False.elim (no h)
  obtain ⟨es,e⟩ := s
  have init : Loaded p (beginAt i) (fun _ => ([] : List X)) :=
    fun _ m => False.elim (Nat.not_le_of_gt m.1 m.2)
  obtain ⟨q,r,b⟩ := fill f _ w x (t := t) init rfl e
  have ne := b j ⟨.inr (.inl rfl),Nat.le_of_lt lt⟩
  cases head : q (p j) with
  | nil => exact False.elim (ne head)
  | cons v vs =>
    obtain ⟨m,h,_⟩ := (ok i _ _ _ _ r).2 _ _ _ watch head
    exact .inr ⟨(m.resolve_left (Nat.lt_irrefl i)).resolve_left (Nat.ne_of_lt lt),h⟩

theorem character : Correct f p w x ↔ Safe f p w := by
  constructor
  · intro ok
    refine ⟨?_,counter _ _ _ _ ok⟩
    intro i
    have can : Can f (beginAt i) i :=
      ⟨Nat.lt_irrefl _,fun _ h => f.back h,fun _ h => f.back (f.post h)⟩
    obtain ⟨r,v,vs,l,e⟩ := (ok i _ _ _ _ (.issue can (.nil _ _))).1 (.inl rfl)
    by_cases eq : p i = r
    · exact eq.symm ▸ l
    simp [write,eq] at e
  intro h i es ys t q e
  have m := (forward h (FurlQueue.empty i) e).2.2
  refine ⟨(ready h m).mp,?_⟩
  intro r v vs l a
  obtain ⟨b,d,k,_⟩ := dequeue h m _ l _ _ a
  exact ⟨b,d,k⟩

end Koto.FurlObstruction
