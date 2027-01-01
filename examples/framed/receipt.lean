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

/-- The same extracted receipt decision governs a protocol slot. A commit
    requires the matching native return and a clear endpoint loan ledger.
    A refused call preserves the position and all received registers. -/
theorem port_release (shape : Shaped l w) (issued : Issued l h)
    (loans : Lifetime.Loans) (c : Port.Cursor) (r : Sequence.Resource)
    (rest : List Port.Op) (atSlot : c.rest = .release r :: rest) :
    ∃ o, (lookupGo w h).map (observeWith program.step h) = .ok o ∧
      (o.returned = .success ↔ ∃ old, matching w h = some old ∧
        old.phase = .receipt ∧ old.result.done = true ∧ old.result.released = true) ∧
      o.reclaim = (if o.returned = .success then some h else none) ∧
      Port.poll loans c (decide (o.returned = .success)) none =
        (if o.returned = .success then Port.relinquish loans {c with rest} r else some c) ∧
      (∀ d, Port.poll loans c (decide (o.returned = .success)) none = some d →
        d ≠ c → o.reclaim = some h ∧ Lifetime.Clear loans c.ledger r) := by
  obtain ⟨o,obs,_,ready,reclaim⟩ := release_poll (r := r)
    (s := ⟨[r],none⟩) shape issued (by simp) (.pure (.bool true))
  have step : Port.poll loans c (decide (o.returned = .success)) none =
      (if o.returned = .success then Port.relinquish loans {c with rest} r else some c) := by
    cases ho : o.returned <;> simp [Port.poll, atSlot, Port.calls, guard]
  refine ⟨o,obs,ready,reclaim,step,fun d next moved => ?_⟩
  rw [step] at next
  split at next
  · rename_i accepted
    refine ⟨by simpa [accepted] using reclaim, fun q live loan => ?_⟩
    exact Port.release_requires_clear (c := {c with rest}) live loan next
  · cases next
    contradiction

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
theorem issued_of_read (shape : Shaped l w) (read : lookupGo w h = .ok (some row)) :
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

/-- The saved handle still names this generation and the native owner has released its bytes. -/
def CanReturn (w : Heap) (h : Handle) : Prop :=
  ∃ row, matching w h = some row ∧ row.phase = .receipt ∧
    row.result.done = true ∧ row.result.released = true

/-- Poll the saved receipt in order until the compiled release commits or the caller stops polling. -/
def pollReceipts (h : Handle) : List Heap → Except Fault (List Observation)
  | [] => .ok []
  | w :: ws => do
    let o ← (lookupGo w h).map (observeWith program.step h)
    if o.returned = .success then return [o]
    return o :: (← pollReceipts h ws)

def pollEvent (o : Observation) : Sequence.Observation := ⟨0, control o.returned⟩

/-- A prefix of unsuccessful polls preserves the whole machine at a handoff. Any
    subsequent owner can continue with the same receipt and any suffix of polls. -/
theorem pending_prefix (issued : Issued l h) (ws suffix : List Heap)
    (shapes : ∀ w ∈ ws, Shaped l w) (waiting : ∀ w ∈ ws, ¬ CanReturn w h) :
    ∃ os, os.length = ws.length ∧ (∀ o ∈ os, o.reclaim = none ∧ o.returned ≠ .success) ∧
      pollReceipts h (ws ++ suffix) = (pollReceipts h suffix).map (os ++ ·) ∧
      ∀ {tail last}, Sequence.MachineRun pending tail last →
        Sequence.MachineRun pending (os.map pollEvent ++ tail) last := by
  induction ws with
  | nil =>
    refine ⟨[], rfl, by simp, ?_, by simp⟩
    rw [List.nil_append]
    cases pollReceipts h suffix <;> rfl
  | cons w ws ih =>
    obtain ⟨o, next, read, step, _, ready, reclaim⟩ :=
      compiled_release (shapes w (by simp)) issued
    have refused : o.returned ≠ .success := fun yes => waiting w (by simp) (ready.mp yes)
    have blocked : (pollEvent o).control ≠ .ok := by
      cases outcome : o.returned <;> simp_all [pollEvent, control]
    obtain rfl := step.noncommitting blocked
    obtain ⟨os, size, kept, rest, run⟩ := ih
      (fun v hv => shapes v (by simp [hv])) (fun v hv => waiting v (by simp [hv]))
    refine ⟨o :: os, by simp [size], ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | member
      · exact ⟨by simpa [refused] using reclaim,refused⟩
      · exact kept a member
    · rw [List.cons_append, pollReceipts, read]
      cases ends : pollReceipts h suffix <;>
        simp [Except.map, Except.bind, Except.pure, Bind.bind, pure, refused, rest, ends]
    · intro tail last trace
      exact .cons step (run trace)

/-- The first returnable snapshot ends polling, even if the unused suffix contains
    stale or invalid heaps. The machine discharges the admitted claim exactly there. -/
theorem first_return (previous submitted : Handle) (atSend : Shaped l entry)
    (read : lookupGo entry submitted = .ok (some row))
    (eligible : rejectRecord true (row.phase == phaseAtSend) = false)
    (ws : List Heap) (shapes : ∀ w ∈ ws, Shaped l w)
    (waiting : ∀ w ∈ ws, ¬ CanReturn w submitted)
    (atReturn : Shaped l w) (ready : CanReturn w submitted) (unused : List Heap) :
    let h := receiptAfter previous (some submitted)
    row.phase = .sealed ∧ ∃ os o, os.length = ws.length ∧
      (∀ p ∈ os, p.reclaim = none ∧ p.returned ≠ .success) ∧
      o.returned = .success ∧ o.reclaim = some submitted ∧
      pollReceipts h (ws ++ w :: unused) = .ok (os ++ [o]) ∧
      Sequence.MachineRun initial
        (⟨0, .ok⟩ :: ⟨0, .ok⟩ :: (os.map pollEvent ++ [pollEvent o]))
        ⟨Certificate.target, 3, ⟨[], none⟩⟩ := by
  dsimp only
  rw [stored_at_admission]
  have issued := issued_of_read atSend read
  obtain ⟨os, size, kept, before, run⟩ := pending_prefix issued ws (w :: unused) shapes waiting
  obtain ⟨o, _, lookup, _, _, canReturn, reclaim⟩ := compiled_release atReturn issued
  have success := canReturn.mpr ready
  refine ⟨((admission_guard true row.phase).mp eligible).2,
    os, o, size, kept, success, by simpa [success] using reclaim, ?_, ?_⟩
  · rw [before, pollReceipts, lookup]
    simp [Except.map, Except.bind, Except.pure, Bind.bind, pure, success]
  · apply through_close
    apply run
    rw [show pollEvent o = ⟨0, .ok⟩ by simp [pollEvent, success, control]]
    exact .cons (.commit (f := Certificate.target) (i := 2) (a := .release payload)
      rfl (.release (by decide))) .nil

def releaseEvent (o : Observation) : BranchExecution.Event :=
  .poll (.release payload) ⟨pollEvent o,false⟩

/-- The numeric endpoint must accept the actual receipt answers even when
    workers change between polls. A handoff may change the syntax of the
    remaining program. The host keeps the issued handle. -/
def Follows (slots : Installed.Slots) (graph : Branch.Code) (pc : Nat)
    (os : List Observation) (expected : Branch.Program) : Prop :=
  ∀ plan : LiveRevision.Plan graph (os.map releaseEvent),
    ∃ dst q, plan.play slots pc = some dst ∧ Branch.Represents dst.code dst.pc q ∧
      EndpointBehavior.normal q = EndpointBehavior.normal expected ∧
      plan.erase.run (EndpointTarget.table graph).toArray pc =
        some ((EndpointTarget.table dst.code).toArray,dst.pc,os.length)

private theorem follows_of_drive (start : Branch.Represents graph pc p)
    (driver : Installed.drive (EndpointTarget.table graph) slots pc (os.map releaseEvent) = some i)
    (last : Branch.Represents graph i q) : Follows slots graph pc os q := by
  intro plan
  have sim := LiveRevision.simulation (slots := slots) plan (.refl start)
  rw [driver] at sim
  generalize play : plan.play slots pc = result at sim
  cases sim with
  | some eq =>
    obtain ⟨_,_,left,right,same⟩ := eq
    cases EndpointReplacement.unique_residual last left
    refine ⟨_,_,rfl,right,same.symm,?_⟩
    have count : ((os.map releaseEvent).flatMap BranchExecution.Event.replies).length = os.length := by
      clear driver play plan
      induction os with
      | nil => rfl
      | cons o os ih =>
        simp [releaseEvent,BranchExecution.Event.replies] at ih ⊢
        exact ih
    rw [← count]
    exact LiveRevision.erase_guards plan play

private theorem release_waits {slots : Installed.Slots}
    (schema : slots payload.name = payload.kind)
    (row : graph[pc]? = some (Branch.Instruction.action (.release payload) dst))
    (os : List Observation) (refused : ∀ o ∈ os, o.returned ≠ .success)
    (tail : List BranchExecution.Event) :
    Installed.drive (EndpointTarget.table graph) slots pc (os.map releaseEvent ++ tail) =
      Installed.drive (EndpointTarget.table graph) slots pc tail := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    have blocked : (pollEvent o).control ≠ .ok := by
      have no := refused o (by simp)
      cases e : o.returned <;> simp_all [pollEvent,control]
    have next : Installed.next (EndpointTarget.table graph) slots pc (releaseEvent o) = some pc := by
      simp [releaseEvent,Installed.next,Installed.named,schema,EndpointTarget.action_offer row,
        EndpointTarget.Row.next,blocked,guard]
    rw [List.map_cons,List.cons_append,Installed.drive,next]
    exact ih (by intro p hp; exact refused p (by simp [hp]))

/-- No assumption that there will ever be a settlement. Each observed
    prefix keeps the same release pending under every revision schedule. -/
theorem moving_pending {slots : Installed.Slots} (schema : slots payload.name = payload.kind)
    (code : Branch.Represents graph pc (.seq (.release payload) rest))
    (issued : Issued l h) (ws : List Heap)
    (shapes : ∀ w ∈ ws, Shaped l w) (waiting : ∀ w ∈ ws, ¬ CanReturn w h) :
    ∃ os, os.length = ws.length ∧ (∀ o ∈ os, o.reclaim = none) ∧
      pollReceipts h ws = .ok os ∧ Follows slots graph pc os (.seq (.release payload) rest) := by
  obtain ⟨os,size,kept,trace,_⟩ := pending_prefix issued ws [] shapes waiting
  refine ⟨os,size,fun o ho => (kept o ho).1,?_,follows_of_drive code ?_ code⟩
  · simpa [pollReceipts,Except.map] using trace
  · cases code with
    | seq fetch _ =>
      simpa only [List.append_nil,Installed.drive] using
        release_waits schema fetch os (fun p hp => (kept p hp).2) []

/-- The first matching terminal receipt determines the successful release
    across all schedules. The continuation after release is arbitrary. -/
theorem moving_return {slots : Installed.Slots} (schema : slots payload.name = payload.kind)
    (code : Branch.Represents graph pc (.seq (.release payload) rest))
    (previous submitted : Handle) (atSend : Shaped l entry)
    (read : lookupGo entry submitted = .ok (some row))
    (eligible : rejectRecord true (row.phase == phaseAtSend) = false)
    (ws : List Heap) (shapes : ∀ w ∈ ws, Shaped l w)
    (waiting : ∀ w ∈ ws, ¬ CanReturn w submitted)
    (atReturn : Shaped l w) (ready : CanReturn w submitted) (unused : List Heap) :
    ∃ os o, os.length = ws.length ∧ (∀ p ∈ os, p.reclaim = none) ∧
      o.returned = .success ∧ o.reclaim = some submitted ∧
      pollReceipts (receiptAfter previous (some submitted)) (ws ++ w :: unused) =
        .ok (os ++ [o]) ∧
      Follows slots graph pc os (.seq (.release payload) rest) ∧
      Follows slots graph pc (os ++ [o]) rest := by
  obtain ⟨_,os,o,n,kept,success,paid,observed,_⟩ :=
    first_return previous submitted atSend read eligible ws shapes waiting atReturn ready unused
  refine ⟨os,o,n,fun p hp => (kept p hp).1,success,paid,observed,?_⟩
  cases code with
  | seq fetch tail =>
    have start := Branch.Represents.seq fetch tail
    have wait := release_waits schema fetch os (fun p hp => (kept p hp).2)
    constructor
    · apply follows_of_drive start _ start
      simpa only [List.append_nil,Installed.drive] using wait []
    · apply follows_of_drive start _ tail
      rw [List.map_append,wait]
      simp [Installed.drive,releaseEvent,Installed.next,Installed.named,schema,
        EndpointTarget.action_offer fetch,EndpointTarget.Row.next,pollEvent,success,control,guard]

/-- A successor that must reproduce the next source reply has to distinguish
    a stopped send that still lends its bytes from its settled state. This holds
    for every representation of the information available to that successor. -/
theorem handoff_distinguishes_settlement (issued : Issued l h)
    (atHold : Shaped l held) (atReturn : Shaped l settled)
    (found : matching held h = some row) (ph : row.phase = .receipt)
    (done_ : row.result.done = true) (lent : row.result.released = false)
    (ready : CanReturn settled h) (report : Heap → R) (reply : R → Control)
    (faithful : ∀ w o, Shaped l w →
      (lookupGo w h).map (observeWith program.step h) = .ok o →
      reply (report w) = control o.returned) : report held ≠ report settled := by
  have heldRead : (lookupGo held h).map (observeWith program.step h) =
      .ok ⟨some row.result, .pending, none⟩ := by
    rw [lookup_refines atHold issued]
    exact congrArg Except.ok (stopped_pending found ph done_ lent)
  obtain ⟨o, _, read, _, _, canReturn, _⟩ := compiled_release atReturn issued
  have wait := faithful held _ atHold heldRead
  have commit := faithful settled o atReturn read
  intro same
  rw [same] at wait
  rw [wait, canReturn.mpr ready] at commit
  cases commit

#print axioms handoff_distinguishes_settlement
#print axioms pending_prefix
#print axioms first_return
#print axioms moving_pending
#print axioms moving_return

#print axioms port_release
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
