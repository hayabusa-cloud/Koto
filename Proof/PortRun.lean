import Proof.PortNetwork

namespace Koto.Port
open Sequence (Resource)

structure Cursor where
  rest : List Op
  held : List Resource
  data : List Nat := []
  ledger : Lifetime.State := {}
  worker : Nat := 0
  deriving DecidableEq, Repr

def start (p : Interface) : Cursor := {rest := p.code, held := p.inputs}

inductive Event where
  | host (e : Lifetime.Event)
  | move (worker owner : Nat)
  | poll (worker : Nat) (commit : Bool) (message : Option Nat)
  deriving Repr

def relinquish (loans : Lifetime.Loans) (c : Cursor) (r : Resource) : Option Cursor := do
  guard (r ∈ c.held)
  let ledger ← Lifetime.advance loans c.ledger (.release r)
  return {c with held := c.held.erase r, ledger}

def poll (loans : Lifetime.Loans) (c : Cursor) (commit : Bool) (v : Option Nat) :
    Option Cursor := do
  let a :: rest := c.rest | none
  guard (calls a = 1)
  if !commit then
    guard v.isNone
    return c
  let next := {c with rest}
  match a with
  | .recv _ n _ =>
    let some i := v | none
    guard (i < n)
    return {next with data := c.data ++ [i]}
  | .send _ n _ e =>
    let x := e.eval c.data
    guard (v == some x && x < n)
    return next
  | .ret .. => none
  | _ =>
    guard v.isNone
    match a with
    | .acquire r | .accept r =>
      guard (r ∉ c.held ∧ r ∉ c.ledger.retired)
      return {next with held := r :: c.held}
    | .delegate r | .release r => relinquish loans next r
    | _ => return next

def advance (loans : Lifetime.Loans) (c : Cursor) : Event → Option Cursor
  | .move w owner => if w = c.worker ∧ owner = 0 then some {c with worker := w + 1} else none
  | .poll w ok rank => if w = c.worker then poll loans c ok rank else none
  | .host e => do
    match e with
    | .release _ => failure
    | .admit key => guard ((loans key).all (c.held.contains ·))
    | _ => pure ()
    let ledger ← Lifetime.advance loans c.ledger e
    return {c with ledger}

def run (l : Lifetime.Loans) : Cursor → List Event → Option Cursor
  | c, [] => some c
  | c, e :: es => (advance l c e).bind fun d => run l d es

theorem release_requires_clear {l : Lifetime.Loans} {c d : Cursor}
    {q : Lifetime.Key} {r : Resource} (live : q ∈ c.ledger.live) (loan : r ∈ l q) :
    relinquish l c r ≠ some d := by
  unfold relinquish
  intro h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,h,_⟩ := h
  exact Lifetime.live_loan_blocks_release live loan (Lifetime.advance_iff.mp h)

theorem append (l : Lifetime.Loans) (c : Cursor) (xs ys : List Event) :
    run l c (xs ++ ys) = (run l c xs).bind (fun d => run l d ys) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,run]
    cases advance l c x with
    | none => rfl
    | some d => exact ih d

/-- A handoff is a change of worker. The owner of the kernel operation, its
    pending loans, the received values and the program counter stay put. -/
theorem resume {l : Lifetime.Loans} {c d : Cursor} {xs : List Event}
    (h : run l c xs = some d) (ys : List Event) :
    run l c (xs ++ .move d.worker 0 :: ys) = run l {d with worker := d.worker+1} ys := by
  rw [append,h]
  simp [run,advance]

theorem stale (l : Lifetime.Loans) (c : Cursor) (ok : Bool) (v : Option Nat) :
    advance l {c with worker := c.worker+1} (.poll c.worker ok v) = none := by
  simp [advance]

theorem pending (l : Lifetime.Loans) (c : Cursor) (w : Nat) (v : Option Nat) (d : Cursor)
    (h : advance l c (.poll w false v) = some d) : d = c := by
  simp only [advance] at h
  split at h
  · unfold poll at h
    cases he : c.rest <;> simp [he, bind, Option.bind_eq_some_iff] at h
    exact h.2.2.symm
  · contradiction

-- Native framed receipt. A successful lookup may still expose a terminal
-- result whose last loan has not settled. A stale handle cannot retire it.
inductive Answer where | wait | closed | reclaimed deriving DecidableEq, Repr

def receipt (current visible done released : Bool) : Answer :=
  if !current then (if visible then .wait else .closed)
  else if !done || !released then .wait else .reclaimed

theorem receipt_exact (current visible done released : Bool) :
    receipt current visible done released = .reclaimed ↔
      current ∧ done ∧ released := by
  cases current <;> cases visible <;> cases done <;> cases released <;> decide

def returnFrame (l : Lifetime.Loans) (c : Cursor) (r : Resource)
    (current visible done released : Bool) : Option Cursor :=
  match receipt current visible done released with
  | .wait => some c
  | .closed => none
  | .reclaimed => relinquish l c r

theorem retained_until_release (l : Lifetime.Loans) (c : Cursor) (r : Resource)
    (visible done : Bool) : returnFrame l c r true visible done false = some c := by
  cases done <;> rfl

theorem frame_needs_both {l : Lifetime.Loans} {c d : Cursor} {r : Resource}
    {current visible done released : Bool}
    (moved : d ≠ c) (h : returnFrame l c r current visible done released = some d) :
    current ∧ done ∧ released ∧ Lifetime.Clear l c.ledger r := by
  unfold returnFrame at h
  split at h
  · simp_all
  · contradiction
  · rename_i answer
    obtain ⟨a,b,e⟩ := (receipt_exact ..).mp answer
    exact ⟨a,b,e,fun q live loan => release_requires_clear live loan h⟩

/-- Replay both endpoints from the same exchange witness. The sender
    computes the ordinal itself. A matching receive must commit that ordinal. -/
def outcome (ps : List Interface) (plan : List Beat) (messages : List (Option Nat)) (i : Nat) :
    Option Nat := do
  guard (plan.length = messages.length)
  let p ← ps[i]?
  let events := (plan.zip messages).filterMap fun (beat,value) => do
    let a ← beat.atRole i
    guard (calls a = 1)
    return Event.poll 0 true value
  let c ← run (fun _ => []) (start p) events
  let [.ret n v] := c.rest | none
  guard c.held.isEmpty
  let x := v.eval c.data
  guard (x < n)
  return x

end Koto.Port
