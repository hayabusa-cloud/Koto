import FurlQueue

/-! An independent event semantics. Closure is necessary and sufficient
for reachability of a finite cut, including counterexamples to protection. -/
namespace Koto.FurlEvent
open FurlFlow RippleCut

inductive Action where
  | offer (i : Nat)
  | accept (i : Nat)
open Action

def dep (f : Flow) : Edge Action
  | offer i, offer j => f.issued i j
  | accept i, offer j => f.paid i j
  | offer i, accept j => i = j
  | accept i, accept j => i < j

def events (c : Cut) : Seen Action
  | offer i => c.sent i
  | accept i => i < c.next

def rank : Action → Nat
  | offer i => 2*i
  | accept i => 2*i+1

def pool (n : Nat) := (List.range n).map offer ++ (List.range n).map accept

variable {f : Flow} {c : Cut}
theorem ranked (a b) (e : dep f a b) : rank a < rank b := by
  cases a <;> cases b <;> simp only [dep,rank] at *
  · have := f.back e
    omega
  · omega
  · have := f.back (f.post e)
    omega
  omega

theorem legal : Legal f c ↔ Closed (dep f) (events c) := by
  constructor
  · intro h a b m e
    cases a <;> cases b <;> simp only [dep,events] at *
    · exact h.closed _ _ m e
    · subst_vars
      exact h.consumed _ m
    · exact h.received _ _ m e
    omega
  intro h
  exact ⟨fun i t => h (offer i) (accept i) t rfl,
    fun i j m e => h (offer i) (offer j) m e,fun i j m e => h (accept i) (offer j) m e⟩

theorem putReady (i) : Ready (dep f) (events c) (offer i) ↔ Can f c i := by
  constructor
  · exact fun h => ⟨h.1,fun j => h.2 (offer j),fun j => h.2 (accept j)⟩
  intro h
  refine ⟨h.1,?_⟩
  rintro (j|j)
  · exact h.2.1 j
  exact h.2.2 j

theorem getReady (i) :
    Ready (dep f) (events c) (accept i) ↔ i = c.next ∧ c.sent i := by
  constructor
  · intro h
    have n : ¬ i < c.next := h.1
    have le : i ≤ c.next :=
      Nat.le_of_not_gt fun lt => Nat.lt_irrefl _ (show c.next < c.next from h.2 (accept c.next) lt)
    exact ⟨by omega,h.2 (offer i) rfl⟩
  rintro ⟨rfl,m⟩
  refine ⟨Nat.lt_irrefl _,?_⟩
  rintro (j|j) e
  · change j = _ at e
    subst j
    exact m
  exact e

theorem sendEq (i) : events (push c i) = insert (events c) (offer i) := by
  funext a
  cases a <;> simp [events,push,RippleCut.insert]

theorem readEq : events (pop c) = insert (events c) (accept c.next) := by
  funext a
  cases a <;> simp [events,pop,RippleCut.insert]
  omega

theorem covered (n) (i : Action) : i ∈ pool n ↔ events (beginAt n) i := by
  cases i <;> simp [pool,events,beginAt]

theorem initialEmpty (i : Action) : ¬ events start i := by
  cases i <;> simp [events,start,beginAt]

theorem reachable (n) (limit : ∀ i, c.sent i → i < n) :
    Legal f c ↔ ∃ l, Steps (dep f) (events start) l (events c) := by
  constructor
  · intro h
    apply complete (xs := pool n) rank ranked (legal.mp h) (fun a t => False.elim (initialEmpty a t))
    rintro (i|i) t _
    · exact (covered n _).mpr (limit _ t)
    exact (covered n _).mpr (limit _ (h.consumed _ t))
  rintro ⟨l,s⟩
  exact legal.mpr (closed (legal.mp (initial f 0)) s)

theorem conflict (f : Flow) (i j) (lt : i < j) (no : ¬ f.paid i j) :
    ∃ l, Steps (dep f) (events start) l (events (cone f i j)) := by
  apply (reachable (j+1) _).mp (witness f i j no)
  rintro k (u|rfl|e)
  · omega
  · omega
  have := f.back e
  omega

end Koto.FurlEvent
