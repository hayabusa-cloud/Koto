import Proof.CompletionBatch

/-! Raw completions are correlated when polled, then delivered by their
    position in the capture stream. A prefix may end with undelivered copies. -/
namespace Koto.CompletionBatch.Capture

open Lifetime (Key Event)

inductive Input where
  | admit (key : Key)
  | fetch (notice : Notice)
  | deliver (index : Nat)
  deriving DecidableEq

structure State where
  active : List (Nat × Nat) := []
  next : Nat := 0
  pending : List (Nat × Event) := []
  emitted : List Event := []

/-- A terminal can leave the application ledger only after any previously
    fetched intermediate notice for the same request has been accounted for. -/
def canDeliver (pending : List (Nat × Event)) : Event → Bool
  | .cqe q more => more || !pending.any (fun row => decide (row.2 = .cqe q true))
  | .admit _ => true
  | .result _ => true
  | .cancel _ => true
  | .release _ => true

def advance (s : State) : Input → Option State
  | .admit q =>
    if (s.active.lookup q.token).isNone then
      some { s with active := (q.token, q.generation) :: s.active, emitted := .admit q :: s.emitted }
    else none
  | .fetch n => do
    let event ← matchNotice (fun t => s.active.lookup t) n
    let active := if n.more then s.active else s.active.filter (fun row => row.1 != n.token)
    return { s with active, next := s.next + 1, pending := (s.next, event) :: s.pending }
  | .deliver i => do
    let event ← s.pending.lookup i
    if canDeliver s.pending event then
      return { s with pending := s.pending.filter (fun row => row.1 != i), emitted := event :: s.emitted }
    else none

def run (s : State) : List Input → Option State
  | [] => some s
  | op :: rest => (advance s op).bind (fun next => run next rest)

theorem run_append (s : State) (a b : List Input) :
    run s (a ++ b) = (run s a).bind (fun next => run next b) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, run]
    cases advance s op with
    | none => rfl
    | some next => exact ih next

theorem fetch_matches (s : State) (n : Notice) (generation : Nat)
    (owner : s.active.lookup n.token = some generation) :
    (advance s (.fetch n)).map (fun t => t.pending.lookup s.next) =
      some (some (.cqe ⟨n.token, generation⟩ n.more)) := by
  have matched : matchNotice (fun t => s.active.lookup t) n = some (.cqe ⟨n.token, generation⟩ n.more) := by
    rw [matchNotice, owner]; rfl
  rw [advance, matched]
  change some (((s.next, Event.cqe ⟨n.token, generation⟩ n.more) :: s.pending).lookup s.next) = _
  rw [List.lookup_cons, show (s.next == s.next) = true from Nat.beq_refl _]

theorem delivery_matches (s : State) (i : Nat) (event : Event) (saved : s.pending.lookup i = some event)
    (ready : canDeliver s.pending event = true) :
    (advance s (.deliver i)).map (fun t => t.emitted) = some (event :: s.emitted) := by
  simp [advance, saved, ready]

theorem terminal_waits (s : State) (i j : Nat) (q : Key)
    (terminal : s.pending.lookup i = some (.cqe q false)) (earlier : (j, .cqe q true) ∈ s.pending) :
    advance s (.deliver i) = none := by
  have h : s.pending.any (fun row => decide (row.2 = .cqe q true)) =
      true := List.any_eq_true.mpr ⟨_, earlier, by simp⟩
  simp [advance, terminal, canDeliver, h]

private theorem beq_false {i j : Nat} (h : i ≠ j) : (i == j) = false := by
  cases eq : Nat.beq i j with
  | false => exact eq
  | true => exact (h (Nat.eq_of_beq_eq_true eq)).elim

private theorem lookup_drop (rows : List (Nat × Event)) (i j : Nat) :
    (rows.filter (fun row => row.1 != j)).lookup i = if i = j then none else rows.lookup i := by
  induction rows with
  | nil => by_cases h : i = j <;> simp only [List.filter_nil, List.lookup_nil, h, ↓reduceIte]
  | cons p tail ih =>
    obtain ⟨t, event⟩ := p
    by_cases same : t = j
    · subst t
      have drop : ¬ ((fun row : Nat × Event => row.1 != j) (j, event)) := by
        change ¬ (!Nat.beq j j) = true
        rw [Nat.beq_refl]; decide
      rw [List.filter_cons_of_neg (p := fun row : Nat × Event => row.1 != j) (a := (j, event)) drop, ih]
      by_cases hit : i = j
      · simp only [ite_eq_left hit]
      · simp only [ite_eq_right hit, List.lookup_cons, beq_false hit]
    · have keep : (fun row : Nat × Event => row.1 != j) (t, event) := by
        change (!(t == j)) = true
        rw [beq_false same]; rfl
      rw [List.filter_cons_of_pos (p := fun row : Nat × Event => row.1 != j) (a := (t, event)) keep]
      by_cases hit : i = t
      · subst i
        simp only [ite_eq_right same, List.lookup_cons, show (t == t) = true from Nat.beq_refl _]
      · simp only [List.lookup_cons, beq_false hit, ih]

private theorem step_receipt (s next : State) (op : Input) (i : Nat) (prior : i < s.next)
    (ok : advance s op = some next) :
    s.next ≤ next.next ∧ next.pending.lookup i =
      if op = .deliver i then none else s.pending.lookup i := by
  cases op with
  | admit q =>
    cases h : s.active.lookup q.token <;> simp [advance, h] at ok
    subst next; exact ⟨Nat.le_refl _, rfl⟩
  | fetch n =>
    cases h : matchNotice (fun t => s.active.lookup t) n <;> simp [advance, h] at ok
    subst next
    exact ⟨Nat.le_succ _, by simp only [List.lookup_cons, beq_false (Nat.ne_of_lt prior), reduceCtorEq, ↓reduceIte]⟩
  | deliver j =>
    cases h : s.pending.lookup j <;> simp [advance, h] at ok
    obtain ⟨_, rfl⟩ := ok
    refine ⟨Nat.le_refl _, ?_⟩
    by_cases eq : i = j
    · subst j; simp [lookup_drop]
    · simp [lookup_drop, eq, Ne.symm eq]

/-- Once a position has been fetched, every legal suffix preserves its
    binding through arbitrary token reuse until delivery, which consumes it. -/
theorem pending_until_delivery (s last : State) (ops : List Input) (i : Nat)
    (prior : i < s.next) (ok : run s ops = some last) :
    last.pending.lookup i = if Input.deliver i ∈ ops then none else s.pending.lookup i := by
  induction ops generalizing s with
  | nil => cases ok; simp
  | cons op tail ih =>
    simp only [run, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    obtain ⟨grows, row⟩ := step_receipt s mid op i prior step
    rw [ih mid (Nat.lt_of_lt_of_le prior grows) rest, row]
    by_cases now : op = .deliver i
    · subst op; simp
    · simp [now, Ne.symm now]

def correlated : Event → Bool
  | .admit _ | .cqe _ _ => true
  | _ => false

def evidence (input : List Input) : Option (List Event × List (Nat × Event)) :=
  (run {} input).map fun s => (s.emitted.reverse, s.pending.reverse)

end Koto.CompletionBatch.Capture
