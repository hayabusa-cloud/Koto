import EndpointProgram
import ReceiptModel

namespace Koto.Framed
open Urex.Receipt
open Koto.Sequence (Action Config Control Step)

def control : Reply → Control
  | .success => .ok
  | .pending => .wouldBlock
  | .closed => .fail 0

def residual (r : Sequence.Resource) (rest : Sequence.Program) (s : Sequence.State)
    (reply : Reply) : Config :=
  match reply with
  | .success => ⟨rest, {s with owned := s.owned.erase r}⟩
  | _ => ⟨.seq (.release r) rest, s⟩

/-- Read the actual receipt operations at an issued handle. Only the matching
    terminal incarnation can advance the source and select a charge to reclaim. -/
theorem release_poll (shape : Shaped l w) (issued : Issued l h)
    (owned : r ∈ s.owned) (rest : Sequence.Program) :
    ∃ o, (lookupGo w h).map (observeWith program.step h) = .ok o ∧
      Step ⟨.seq (.release r) rest, s⟩ ⟨0, control o.returned⟩ (residual r rest s o.returned) ∧
      (o.returned = .success ↔ ∃ old, matching w h = some old ∧
        old.phase = .receipt ∧ old.result.done = true ∧ old.result.released = true) ∧
      o.reclaim = (if o.returned = .success then some h else none) := by
  let o := observeWith contract h (matching w h)
  refine ⟨o, methods_refine program certified shape issued, ?_, ?_⟩
  · cases hr : o.returned with
    | success => exact Step.commit (.release owned)
    | pending => exact Step.wait (by decide)
    | closed => exact Step.wait (by decide)
  · cases m : matching w h with
    | none => simp [o, m, observeWith]
    | some old =>
      cases ph : old.phase <;> cases d : old.result.done <;> cases b : old.result.released <;>
        simp [o, m, observeWith, contract, ph, d, b]

/-- Every successful native return vacates precisely this slot, retaining its
    generation, returning the saved ticket and closing all copies of the handle. -/
theorem return_cut : ReturnsSavedTicket program :=
  selected_return_cut program certified

theorem exact_debit : Ledger.IssuedReturn program debit :=
  Ledger.issued_return_debits program certified

def payload : Sequence.Resource := ⟨.buffer, 0⟩

def pending : Sequence.Machine := ⟨Certificate.target, 2, ⟨[payload], none⟩⟩

private abbrev initial : Sequence.Machine := ⟨Certificate.target, 0, Certificate.initial⟩

/-- Admission replaces even an old receipt for a different generation of the same slot. -/
theorem stored_at_admission (previous submitted : Handle) :
    receiptAfter previous (some submitted) = submitted := by rfl

/-- Borrow, commit and admission errors all return before the receipt store. -/
theorem refused_send (previous : Handle) (c : Control) (refused : c ≠ .ok) :
    receiptAfter previous none = previous ∧ Sequence.MachineStep initial ⟨0, c⟩ initial :=
  ⟨rfl, .wait (f := Certificate.target) (i := 0) (a := .send (.bool true)) rfl refused⟩

/-- The generated sender calls send and close before its first release poll. -/
private theorem through_close (tail : Sequence.MachineRun pending os last) :
    Sequence.MachineRun initial (⟨0, .ok⟩ :: ⟨0, .ok⟩ :: os) last := by
  have send : Sequence.MachineStep ⟨Certificate.target, 0, Certificate.initial⟩ ⟨0, .ok⟩
      ⟨Certificate.target, 1, ⟨[payload], some .end⟩⟩ :=
    .commit (f := Certificate.target) (i := 0) (a := .send (.bool true)) rfl .send
  have close : Sequence.MachineStep ⟨Certificate.target, 1, ⟨[payload], some .end⟩⟩
      ⟨0, .ok⟩ pending :=
    .commit (f := Certificate.target) (i := 1) (a := .close) rfl .close
  exact .cons send (.cons close tail)

theorem admitted_and_closed :
    Sequence.MachineRun initial [⟨0, .ok⟩, ⟨0, .ok⟩] pending :=
  through_close .nil

/-- Link the extracted native decision for an issued handle to the generated release address. -/
theorem compiled_release (shape : Shaped l w) (issued : Issued l h) :
    ∃ o next, (lookupGo w h).map (observeWith program.step h) = .ok o ∧
      Sequence.MachineStep pending ⟨0, control o.returned⟩ next ∧
      next.view = residual payload (.pure (.bool true)) pending.state o.returned ∧
      (o.returned = .success ↔ ∃ old, matching w h = some old ∧
        old.phase = .receipt ∧ old.result.done = true ∧ old.result.released = true) ∧
      o.reclaim = (if o.returned = .success then some h else none) := by
  obtain ⟨o, obs, source, ready, handle⟩ := release_poll (r := payload) (s := pending.state)
    shape issued (by decide) (.pure (.bool true))
  have step : Step pending.view ⟨0, control o.returned⟩ _ := source
  obtain ⟨next, moves, view⟩ := Sequence.source_machine_step step
  exact ⟨o, next, obs, moves, view, ready, handle⟩

/-- A successful lookup has already passed both Go array bounds. The layout
    lets us use those bounds at a later owner cut, even after slot reuse. -/
private theorem issued_of_read (shape : Shaped l w) (read : lookupGo w h = .ok (some row)) :
    Issued l h := by
  intro f owner
  cases policy : (w.providers f).policy with
  | none => simp [lookupGo, owner, policy, pure, Except.pure] at read
  | some p =>
    simp only [lookupGo, owner, policy, Bind.bind, Except.bind, Pure.pure, Except.pure, index] at read
    split at read
    · cases read
    · cases conn : (w.providers f).connections[h.endpoint.slot]? with
      | none => rw [conn] at read; cases read
      | some c =>
        cases cell : c.records[h.slot]? with
        | some r =>
          exact ⟨shape.connections f ▸ (Array.getElem?_eq_some_iff.mp conn).choose,
            shape.records f _ c conn ▸ (Array.getElem?_eq_some_iff.mp cell).choose⟩
        | none =>
          rw [conn] at read
          dsimp only at read
          split at read
          · cases read
          · cases resident : (w.residents p)[h.endpoint.slot]? with
            | none => rw [resident] at read; cases read
            | some s =>
              rw [resident] at read
              dsimp only at read
              split at read
              · cases read
              · rw [cell] at read
                cases read

/-- The phase operand comes from TrySend and the two comparisons come from Draft.lookup. -/
theorem admission_guard (generation : Bool) (phase : Phase) :
    rejectRecord generation (phase == phaseAtSend) = false ↔ generation = true ∧ phase = .sealed := by
  cases generation <;> cases phase <;> decide

/-- Given the successful send and close, use the record looked up at admission
    to identify what this compiled sender can reclaim at any later release poll. -/
theorem admitted_release (previous submitted : Handle) (atSend : Shaped l entry)
    (read : lookupGo entry submitted = .ok (some row))
    (eligible : rejectRecord true (row.phase == phaseAtSend) = false) (atRelease : Shaped l w) :
    let h := receiptAfter previous (some submitted)
    row.phase = .sealed ∧ ∃ o next, (lookupGo w h).map (observeWith program.step h) = .ok o ∧
      Sequence.MachineRun initial [⟨0, .ok⟩, ⟨0, .ok⟩, ⟨0, control o.returned⟩] next ∧
      next.view = residual payload (.pure (.bool true)) pending.state o.returned ∧
      (o.returned = .success ↔ ∃ old, matching w submitted = some old ∧
        old.phase = .receipt ∧ old.result.done = true ∧ old.result.released = true) ∧
      o.reclaim = (if o.returned = .success then some submitted else none) := by
  dsimp only
  rw [stored_at_admission]
  obtain ⟨o, next, obs, step, view, ready, reclaim⟩ :=
    compiled_release atRelease (issued_of_read atSend read)
  exact ⟨((admission_guard true row.phase).mp eligible).2,
    o, next, obs, through_close (.cons step .nil), view, ready, reclaim⟩

/-- Even if a later record occupies the same physical slot, the old sender
    observes closed, keeps its release instruction and reclaims nothing. -/
theorem reused_slot (previous submitted : Handle) (atSend : Shaped l entry)
    (read : lookupGo entry submitted = .ok (some row)) (atRelease : Shaped l w)
    (owner : submitted.provider = some f)
    (conn : (w.providers f).connections[submitted.endpoint.slot]? = some c)
    (slot : c.records[submitted.slot]? = some replacement)
    (fresh : replacement.generation ≠ submitted.generation) :
    let h := receiptAfter previous (some submitted)
    (lookupGo w h).map (observeWith program.step h) = .ok ⟨none, .closed, none⟩ ∧
      Sequence.MachineStep pending ⟨0, control .closed⟩ pending := by
  have missing : matching w submitted = none := by simp [matching, owner, conn, slot, fresh]
  dsimp only
  rw [stored_at_admission, lookup_refines atRelease (issued_of_read atSend read), missing]
  exact ⟨rfl, .wait (f := Certificate.target) (i := 2) (a := .release payload) rfl (by decide)⟩

/-- Stopping fixes the outcome. While the last target holds the bytes, every
    source poll at that cut must preserve the residual. Written may vary. -/
theorem stopped_pending (found : matching w h = some old) (ph : old.phase = .receipt)
    (done_ : old.result.done = true) (held : old.result.released = false) :
    observeWith program.step h (matching w h) = ⟨some old.result, .pending, none⟩ := by
  rw [found]
  simp only [observeWith, ph, done_, held, certified .receipt true false]
  rfl

#print axioms release_poll
#print axioms return_cut
#print axioms exact_debit
#print axioms stored_at_admission
#print axioms refused_send
#print axioms admission_guard
#print axioms admitted_and_closed
#print axioms compiled_release
#print axioms admitted_release
#print axioms reused_slot
#print axioms stopped_pending
end Koto.Framed
