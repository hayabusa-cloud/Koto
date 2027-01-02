import OwnerSource
import Proof.PhysicalOwner

/-! The single-record services store exactly one receipt. Project the
    provider's reservation, queue and routed kernel writes to the endpoint
    ledger. The live data inventory is computed from the queue, never from
    an assumed list of Koto admissions and completions. -/
namespace Koto.Exchange
open Urex Urex.Retirement Urex.SendQueue

open PhysicalOwner (Stock Input Inventory)
open Sequence (Resource)
open Lifetime (Key Loans)

structure Config where
  owner : Owner
  one : owner.records = 1
  width : Nat
  framed : Bool
  closed : Nat

def Config.header (c : Config) : Nat :=
  if c.framed then OutputIssue.width c.width else 0

namespace Budget
open Urex.Receipt.Ledger

-- The receipt model budgets the maximum frame header. The byte stream
-- reserves neither its eight bytes nor its span. The sixth column counts
-- output receipts and is zero for input, control and message reservations.
def physical (framed : Bool) (v : Receipt.Ledger.Vector) : Receipt.Ledger.Vector :=
  if framed then v else fun a => v a - (if a = 0 then 8 else if a = 3 then 1 else 0) * v 5

theorem output (n : Nat) :
    physical false (Receipt.Framed.evalColumns Receipt.Source.bookedColumns n) =
      Receipt.Framed.evalColumns [(8192,0),(1,0),(0,1),(1,0),(0,0),(0,1),(0,0)] n := by
  rw [Receipt.Source.issued_amount]
  funext ⟨i,lt⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i <;>
    simp [physical,framedAmount,Receipt.Framed.evalColumns,show (5 : Fin 7).val = 5 from rfl] <;> omega

theorem unchanged (v : Receipt.Ledger.Vector) (none : v 5 = 0) : physical framed v = v := by
  cases framed <;> simp [physical,none]

theorem booking (s : Receipt.Ledger.State) (i : Nat) (e : Receipt.Endpoint)
    (v : Receipt.Ledger.Vector) (f : Bool) :
    let k := (s.cells i).control
    physical f ((book s i e v).used k) = fun a => physical f (s.used k) a + physical f v a := by
  funext a
  cases f <;> simp [book,change,physical,Int.mul_add] <;> omega

theorem returned {s t : Receipt.Ledger.State} (paid : returnTicket .subtract s key = some t)
    (f : Bool) :
    let cell := s.cells key.slot.toNat
    physical f (t.used cell.control) =
      fun a => physical f (s.used cell.control) a - physical f cell.amount a := by
  unfold returnTicket at paid
  split at paid
  · cases paid
    funext a
    cases f <;> simp [Receipt.Ledger.debit,change,physical,Int.mul_sub] <;> omega
  · contradiction

end Budget

theorem wait_exact (done released : Bool) :
    Source.waitFor.eval done released = !(done && released) := by
  cases done <;> cases released <;> decide

-- The owner stores the receipt and the request under the same outcome.
-- The generation counter can wrap to zero, in which case Valid refuses it.
def propose (issued : List Key) : Key := ⟨1,(issued.length+1) % (2^64)⟩

def submit (issued : List Key) (q : Key) (accepted : Bool) : Option Key :=
  if q = propose issued ∧ q.generation ≠ 0 ∧ q ∉ issued ∧
      Source.commit accepted = true ∧ Source.keepsReceipt = true then some q else none

theorem submitted : submit issued q accepted = some q ↔
    q = propose issued ∧ q.generation ≠ 0 ∧ q ∉ issued ∧ accepted = true := by
  simp [submit,Source.commit,Source.keepsReceipt]

theorem refused : submit issued q false = none := by
  simp [submit,Source.commit]

def boot (c : Config) (id ordinary controls : Nat) : State :=
  Preparation.resident c.owner (Preparation.Source.run
    (Receipt.Custody.initial id (controls+1+(ordinary+1)) (controls+1))
    c.owner.endpoint c.owner.inputBlocks true)

structure Send where
  key : Key
  entry : Entry
  blocks : List Nat

def Send.record (j : Send) : PhysicalOwner.Record :=
  ⟨j.key,j.entry.binding.endpoint.slot,j.entry.binding.endpoint.generation.toNat,
    j.entry.slot,j.entry.generation.toNat,j.blocks⟩

def admitted {c : Config} {s : State} (a : IssuedSend.Admission c.owner s) (key : Key) : Send :=
  ⟨key,a.entry,s.backing.free.take (OutputIssue.blocks a.size)⟩

inductive Phase where
  | empty
  | queued (j : Send) (events : List Receipt.Framed.Event)
  | retained (j : Send)

def Phase.queue : Phase → List Entry
  | .queued j _ => [j.entry]
  | _ => []

def Phase.pending : Phase → List PhysicalOwner.Record
  | .queued j _ => [j.record]
  | _ => []

def Phase.kept : Phase → List PhysicalOwner.Record
  | .empty => []
  | .queued j _ | .retained j => [j.record]

structure Cut where
  heap : State
  ends : Ends
  phase : Phase
  held : List Resource
  issued : List Key := []
  retired : List Resource := []

def Cut.stock (x : Cut) : Stock :=
  ⟨x.held,x.issued,x.phase.pending,x.phase.kept,x.retired⟩

def initial (c : Config) (rs : List Resource) (id ordinary controls : Nat) : Cut :=
  ⟨boot c id ordinary controls,Source.preparedEnds,.empty,rs,[],[]⟩

def Backs (s : State) : Phase → Prop
  | .empty => True
  -- The queue stores the admission snapshot. The routed flight supplies
  -- the observable result until the head is popped, including a stopped
  -- target whose logical completion precedes its block return.
  | .queued j _ => s.backing.held j.entry.slot = j.blocks ∧
      (s.record j.entry.slot).result.done = false ∧
      (s.record j.entry.slot).result.released = false
  | .retained j => s.backing.held j.entry.slot = [] ∧
      (s.record j.entry.slot).phase = .receipt ∧
      (s.record j.entry.slot).generation = j.entry.generation ∧
      s.custody.fields (.output j.entry.slot) = some j.entry.binding ∧
      (s.record j.entry.slot).result.released = true ∧ (s.record j.entry.slot).result.done = true

def Routing (c : Config) : Phase → Prop
  | .queued _ events => ∃ f route,
      Receipt.Framed.Routed Receipt.Source.blockSize c.header c.width c.closed events f route ∧
      (Receipt.Framed.result c.header f).released = false
  | _ => True

structure Valid (c : Config) (x : Cut) : Prop where
  funded : Accounted c.owner x.heap
  queue : History c.owner.records x.ends x.heap x.phase.queue
  storage : Backs x.heap x.phase
  routing : Routing c x.phase

variable {c : Config} {x y z : Cut} {loans : Loans} {es : List Input}

theorem prepared (c : Config) (rs : List Resource) (id ordinary controls : Nat) :
    Valid c (initial c rs id ordinary controls) := by
  have ok := Preparation.Source.initial_resident c.owner id ordinary controls (by rw [c.one]; decide)
  exact ⟨ok.1,ok.2,trivial,trivial⟩

def enqueueOne (x : Cut) (a : IssuedSend.Admission c.owner x.heap) (q : Key) : Cut :=
  { x with
    heap := a.admit x.ends, ends := Source.pushEnds x.ends a.slot,
    phase := .queued (admitted (c := c) a q) [], issued := q :: x.issued }

-- A refused sealed record consumes generations in both pools. Only
-- the logical request history stutters.
def discard (x : Cut) (b : IssuedSend.Admission c.owner x.heap) : Cut :=
  {x with heap := returnOutput (sealRecord b.toBorrow.issue b.slot b.length) b.slot}

def progress (x : Cut) (j : Send) (events : List Receipt.Framed.Event) (f : Receipt.Framed.Flight) : Cut :=
  { x with
    phase := .queued j events, heap :=
      setOffset (markHost x.heap x.ends.head.toNat (Receipt.Framed.loan f.stage).isSome)
        x.ends.head.toNat f.offset }

def pop (x : Cut) (j : Send) (result : Receipt.SendResult) : Cut :=
  let i := (Source.popRecord (Source.savedSlot x.ends.head x.ends.tail) x.ends.head x.ends.tail).toNat
  { x with
    phase := .retained j, heap := finishHead x.heap i result,
    ends := x.ends.pop (Source.nextHead x.ends.head x.ends.tail (x.heap.record i).next) }

def ticket (c : Config) (j : Send) :=
  handle c.owner j.entry.slot j.entry.generation

def refund (c : Config) (x : Cut) (j : Send) : Cut :=
  { x with phase := .empty, heap := returnReceipt Receipt.Source.program c.owner x.heap (ticket c j) }

-- The accepted route must extend exactly this send's physical history.
-- Pauses include unrelated completions. A cancellation has a separate token.
abbrev Route (c : Config) := Receipt.Framed.Routed Receipt.Source.blockSize c.header c.width c.closed

inductive Transition (c : Config) (loans : Loans) : Cut → List Input → Cut → Prop where
  | issue {a : Cut} (empty : a.phase = .empty) (b : IssuedSend.Admission c.owner a.heap)
      (size : b.size = c.width) (full : b.length = c.width)
      (q : Key) (stored : submit a.issued q true = some q) (owned : ∀ r ∈ loans q, r ∈ a.held)
      (ok : reply.observation.control = .ok) :
      Transition c loans a [.inl (.send (.bool bit),reply,some q)] (enqueueOne (c := c) a b q)
  | reject {a : Cut} (empty : a.phase = .empty) (b : IssuedSend.Admission c.owner a.heap)
      (refusal : reply.observation.control ≠ .ok) :
      Transition c loans a [.inl (.send (.bool bit),reply,none)] (discard (c := c) a b)
  | update {a : Cut} (head : a.phase = .queued j old)
      (post : Route c (ev :: old) f route) (live : (Receipt.Framed.result c.header f).released = false) :
      Transition c loans a [] (progress a j (ev :: old) f)
  | callback {a : Cut} (head : a.phase = .queued j old)
      (ops : Calls Receipt.Source.program c.owner a.heap heap) :
      Transition c loans a [] {a with heap}
  | complete {a : Cut} (head : a.phase = .queued j old)
      (post : Route c (ev :: old) f route) (last : (Receipt.Framed.result c.header f).released = true) :
      Transition c loans a [.inr j.key] (pop a j (Receipt.Framed.result c.header f))
  | give {a : Cut} (slot : a.phase = .retained j)
      (accepted : reclaimable Receipt.Source.program c.owner (ticket c j) a.heap = true) :
      Transition c loans a [] (refund c a j)
  | release {a : Cut} (empty : a.phase = .empty) (held : r ∈ a.held)
      (ok : reply.observation.control = .ok) :
      Transition c loans a [.inl (.release r,reply,none)]
        {a with held := a.held.erase r, retired := r :: a.retired}
  | call {a : Cut} (act : Sequence.Action) (reply : Branch.Reply)
      (localCall : reply.observation.control = .ok → act = .close ∨ ∃ ty, act = .recv ty) :
      Transition c loans a [.inl (act,reply,none)] a
  | idle {a : Cut} : Transition c loans a [] a

theorem Transition.valid (step : Transition c loans x es y) (v : Valid c x) : Valid c y := by
  have fifo := v.queue
  have storage := v.storage
  cases step with
  | issue empty b =>
    rw [empty] at fifo
    obtain ⟨queued,funded⟩ := b.funded v.funded fifo
    refine ⟨funded,?_,?_,⟨_,_,.start,rfl⟩⟩
    · exact queued
    · refine ⟨congrArg IssuedSend.Frame.blocks (b.frame v.funded fifo),
        congrArg IssuedSend.Frame.done (b.frame v.funded fifo),?_⟩
      change ((b.admit _).record b.slot).result.released = false
      simp [IssuedSend.Admission.admit,enqueue,OutputIssue.sealRecord,OutputIssue.issue,
        Receipt.Ledger.change]
      split <;> rfl
  | reject empty b =>
    rw [empty] at fifo
    have draft : (b.toBorrow.issue.record b.slot).phase = .draft := by
      simp [IssuedSend.Borrow.issue,OutputIssue.issue,Receipt.Ledger.change]
    have paid := seal_accounted (b.toBorrow.storage v.funded).1 draft b.length
    simp only [discard,empty]
    refine ⟨returnOutput_accounted paid b.slot,?_,trivial,trivial⟩
    apply fifo.other
    · simp [Phase.queue]
    · intro i _ queued
      by_cases same : i = b.slot
      · simp [returnOutput,Receipt.Ledger.change,same,Receipt.vacateRecord] at queued
      · apply b.toBorrow.was_queued
        simpa [returnOutput,sealRecord,Receipt.Ledger.change,same] using queued
  | update head post live =>
    rw [head] at fifo storage
    exact ⟨setOffset_accounted (markHost_accounted v.funded _ _) _ _,
      (fifo.mark _).offset _,storage,⟨_,_,post,live⟩⟩
  | @callback j old heap a head ops =>
    rw [head] at fifo storage
    have front := IssuedSend.Head.ofQueue fifo
    have keep := ops.queued Receipt.Source.certified front.queued
    have queued : (heap.record j.entry.slot).phase = .queued := by rw [keep.1,front.queued]
    refine ⟨ops.accounted v.funded,?_,?_,v.routing⟩
    · simp only [head]
      apply fifo.other
      · intro i m
        rw [List.mem_singleton.mp m]
        exact keep
      · exact fun _ _ h => ops.was_queued h
    · simp only [head,Backs,keep.1,ops.queued_blocks queued]
      exact storage
  | @complete j old ev f route _ head post last =>
    rw [head] at fifo
    have front := IssuedSend.Head.ofQueue fifo
    refine ⟨?_,Source.completed fifo _,?_,trivial⟩
    · simp only [pop,Source.completed_slot,front.address,Int.toNat_natCast]
      exact finishHead_accounted v.funded front.queued last
    · have done : (Receipt.Framed.result c.header f).done = true := by
        cases f with | mk off stage => cases stage <;> first | rfl | contradiction
      simp [pop,Backs,Source.completed_slot,front.address,finishHead,Receipt.Ledger.change,
        front.generation,front.booking,last,done]
  | give slot accepted =>
    rw [slot] at fifo
    refine ⟨?_,?_,trivial,trivial⟩
    · simp only [refund,returnReceipt,accepted,ite_true]
      exact returnOutput_accounted v.funded _
    · apply fifo.other
      · simp [Phase.queue]
      · intro i _ h
        simp only [refund,returnReceipt,accepted,ite_true,returnOutput,Receipt.Ledger.change] at h
        split at h
        · simp [Receipt.vacateRecord] at h
        · exact h
  | release | idle | call => exact ⟨v.funded,v.queue,v.storage,v.routing⟩

theorem return_ready (v : Valid c x) (retained : x.phase = .retained j) :
    let r := x.heap.record j.entry.slot
    Source.waitFor.eval r.result.done r.result.released = false ∧
    reclaimable Receipt.Source.program c.owner (ticket c j) x.heap = true := by
  have b := v.storage
  rw [retained,Backs] at b
  obtain ⟨_,phase,gen,_,released,done⟩ := b
  simp [reclaimable,ticket,handle,phase,gen,done,released,wait_exact,
    Receipt.Source.certified .receipt,Receipt.contract]

/-- The debit is irreversible for this ticket. It does not return blocks a
    second time. The debit test uses the release's extracted guard. -/
theorem debit (v : Valid c x)
    (accepted : reclaimable Receipt.Source.program c.owner (ticket c j) x.heap = true) :
    let charge := (x.heap.record j.entry.slot).charge
    let next := (refund c x j).heap
    Receipt.Ledger.returnTicket .subtract x.heap.custody.ledger charge = some next.custody.ledger ∧
    Receipt.Ledger.returnTicket .subtract next.custody.ledger charge = none ∧
    next.backing = x.heap.backing := by
  have paid := Retirement.Source.selected_debit v.funded accepted
  exact ⟨paid.1,paid.2,receipt_backing Receipt.Source.certified _ _ _⟩

theorem no_early_debit (v : Valid c x) (h : x.phase = .queued j old) :
    reclaimable Receipt.Source.program c.owner (ticket c j) x.heap = false := by
  have fifo := v.queue
  rw [h] at fifo
  have front := IssuedSend.Head.ofQueue fifo
  simp [reclaimable,ticket,handle,front.queued,Receipt.Source.certified .queued,Receipt.contract]

open Receipt.Framed in
theorem extent (run : Route c events f route) :
    Safe Receipt.Source.blockSize c.header c.width f := by
  have pos : 0 < Receipt.Source.blockSize := by decide
  induction run with
  | start => exact ⟨Nat.zero_le _,by simp [loan]⟩
  | post _ tok rem ih => exact step_safe (closed := c.closed) pos ih (.submit _ tok rem)
  | stopReady _ ih => exact step_safe (closed := c.closed) pos ih (.stopReady _)
  | stopLive _ ih => exact step_safe (closed := c.closed) pos ih (.stopLive _ _)
  | target _ held _ reply bounded ih => exact step_safe (closed := c.closed) pos ih (.settle _ _ _ reply held rfl bounded)
  | pause _ ih | observe _ ih | cancel _ _ _ ih | controlFirst _ ih | controlLast _ ih => exact ih

/- Once the kernel owns a range, only that target's own reply can
    end the loan. Stopping changes the flight but retains the range. -/
open Receipt.Framed in
theorem last_use (v : Valid c x) (head : x.phase = .queued j old)
    (next : Route c (ev :: old) f route) (last : (result c.header f).released = true) :
    let before := (replay c.header c.width c.closed old).1
    (ev = .stop ∧ before.stage = .ready) ∨
    ∃ span reply, ev = .target span.token reply ∧ loan before.stage = some span ∧
      span.start = before.offset ∧ span.stop = sliceEnd 8192 c.header c.width before.offset ∧
      countBytes reply ≤ span.stop - span.start := by
  have live := v.routing
  rw [head,Routing] at live
  obtain ⟨before,r,prior,unreleased⟩ := live
  have openCut := replay_state prior
  rw [← openCut] at unreleased
  cases next with
  | stopReady old => exact .inl ⟨rfl,by rw [replay_state old]⟩
  | target old held _ reply bound =>
    have range := (extent old).2 _ held
    right
    rw [replay_state old]
    exact ⟨_,_,rfl,held,range.1,range.2.1,bound⟩
  | pause old | observe old | post old | stopLive old | cancel old | controlFirst old | controlLast old =>
    rw [replay_state old] at unreleased
    exact Bool.noConfusion (unreleased.symm.trans last)

open Receipt.Framed in
/-- Materialize the stopped flight at the provider's callback boundary.
    Even an observer that returns other claims sees the same charge here.
    The matching target returns the blocks before the final observer runs. -/
theorem stopped {observe : HostQueue.Observer α} (v : Valid c x)
    (head : x.phase = .queued j events)
    (held : Route c events ⟨offset,.stopped span c.closed⟩ route)
    (legal : ∀ h client w, Accounted c.owner w →
      Calls Receipt.Source.program c.owner w (observe h client w).2)
    (client : α) (reply : Reply) (bounded : countBytes reply ≤ span.stop - span.start) :
    let keep := marked c.owner x.heap
    let slot := j.entry.slot
    let cut := Source.stopQueue c.owner observe c.closed (fun _ => Int.ofNat (offset-c.header))
      1 x.ends true client x.heap
    let done := HostQueue.settle c.owner observe c.closed slot c.header offset reply cut
    let ready := publish (markHost cut.state slot false) slot c.closed
      (Int.ofNat (offset + countBytes reply - c.header))
    let seen := (cut.state.record slot).result
    Source.waitFor.eval seen.done seen.released = true ∧
      cut.state.custody.fields (.output slot) = some j.entry.binding ∧
      cut.state.backing.restrict keep = x.heap.backing.restrict keep ∧
      done.state.backing.restrict keep = (x.heap.backing.restrict keep).release slot ∧
      Accounted c.owner done.state ∧
      HostQueue.ReturnCuts Receipt.Source.program c.owner j.entry cut.state ready ∧
      Transition c loans x [.inr j.key] (pop x j
        (result c.header (written (c.header+c.width) c.closed ⟨offset,.stopped span c.closed⟩ reply))) := by
  have fifo := v.queue
  have storage := v.storage
  rw [head] at fifo storage
  change History _ _ _ [j.entry] at fifo
  obtain ⟨next,_,_,visible,charge,retained,_,_,funded,freed,cuts⟩ :=
    Source.matched_target fifo v.funded (marked_hidden v.funded) storage.2.1 storage.2.2
      legal held reply bounded (fun _ => Int.ofNat (offset-c.header)) rfl client
  refine ⟨?_,charge,retained,freed,funded,cuts,.complete head next rfl⟩
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at visible
  rw [visible,wait_exact]
  rfl

/-- Independent of the worker log. Every queued slot in the table must
    occur in the recovered inventory, including a second queued borrower. -/
theorem scan (h : History n e s xs) (i : Nat) (inside : i < n) :
    (s.record i).phase = .queued ↔ i ∈ xs.map Entry.slot :=
  h.represents.queued_iff inside

theorem omission (p : History n e s (a :: b :: xs)) :
    ¬History n e' s [a] := by
  intro short
  have distinct := p.represents.chain.distinct_slots
  have ne : a.slot ≠ b.slot := (List.nodup_cons.mp distinct).1 ∘
    (fun eq => List.mem_cons.mpr (Or.inl eq))
  have bound : b.slot < n := by
    cases p.represents.chain with
    | cons _ _ _ _ _ _ _ rest => cases rest; assumption
  have live := p.represents.chain.phase (show b ∈ a :: b :: xs by simp)
  exact ne (List.mem_singleton.mp ((scan short b.slot bound).mp live)).symm

theorem shorter_replays (r : Resource) (q : Key) :
    (Installed.replay (fun _ => [r]) ⟨[r],{}⟩
      [.host (.admit q),.host (.cqe q false),.poll (.release r) ⟨⟨0,.ok⟩,false⟩]).isSome := by
  simp [Installed.replay,Installed.observe,Execution.HostAllowed,Execution.retire,Lifetime.advance,
    Lifetime.State.complete,Lifetime.Clear]

theorem Valid.scan (v : Valid c x) (i : Nat) (inside : i < c.owner.records) :
    (x.heap.record i).phase = .queued ↔ i ∈ x.stock.pending.map PhysicalOwner.Record.slot := by
  rw [Exchange.scan v.queue i inside]
  unfold Cut.stock
  cases x.phase <;> rfl

theorem Valid.exclusive (v : Valid c x) (m : r ∈ x.stock.pending) (b : Nat)
    (borrowed : b ∈ r.blocks) : b ∉ x.heap.backing.free := by
  have storage := v.storage
  simp only [Cut.stock] at m
  cases e : x.phase with
  | empty | retained => simp [e,Phase.pending] at m
  | queued j events =>
    simp only [e,Phase.pending,List.mem_singleton] at m
    rw [e] at storage
    subst r
    have live : b ∈ x.heap.backing.held j.entry.slot := by
      rw [show x.heap.backing.held j.entry.slot = j.blocks from storage.1]
      exact borrowed
    exact fun free => OutputBacking.free_separate v.funded.arena.partition free live rfl

theorem Transition.produces (step : Transition c loans x es y) :
    PhysicalOwner.Step loans x.stock es y.stock := by
  cases step with
  | @issue bit _ _ empty b _ _ q stored owned ok =>
    have fresh := (submitted.mp stored).2.2.1
    have op := PhysicalOwner.Step.book (v := .bool bit) (s := x.stock) (loans := loans)
      (admitted (c := c) b q).record fresh (by simp [Cut.stock,empty,Phase.kept]) owned ok
    simp only [Cut.stock,enqueueOne,empty,PhysicalOwner.Stock.book,Phase.kept,Phase.pending] at op ⊢
    exact op
  | update head =>
    simp only [Cut.stock,progress,head,Phase.kept,Phase.pending]
    exact .idle
  | callback => exact .idle
  | reject _ _ refused => exact .poll _ _ (fun h => (refused h).elim)
  | @complete j _ _ _ _ _ head =>
    have op := PhysicalOwner.Step.finish (loans := loans) (s := x.stock) j.record
      (by simp [Cut.stock,head,Phase.pending])
    simpa [Cut.stock,pop,head,Phase.kept,Phase.pending,PhysicalOwner.Stock.finish,Send.record] using op
  | @give j _ slot =>
    have op := PhysicalOwner.Step.debit (loans := loans) (s := x.stock) j.record
      (by simp [Cut.stock,slot,Phase.kept]) (by simp [Cut.stock,slot,Phase.pending])
    simpa [Cut.stock,refund,slot,Phase.kept,Phase.pending,PhysicalOwner.Stock.debit] using op
  | release empty held ok =>
    exact .retire _ held (by simp [Kernel.Sites.Uses,Cut.stock,empty,Phase.pending]) ok
  | call _ _ localCall => exact .poll _ _ localCall
  | idle => exact .idle

inductive Run (c : Config) (loans : Loans) : Cut → List Input → Cut → Prop where
  | nil {a} : Run c loans a [] a
  | cons {a b d xs ys} : Transition c loans a xs b → Run c loans b ys d →
      Run c loans a (xs ++ ys) d

theorem Run.project (path : Run c loans x es y) (v : Valid c x) :
    Valid c y ∧ PhysicalOwner.Prefix loans x.stock es y.stock := by
  induction path with
  | nil => exact ⟨v,.nil⟩
  | cons step _ ih =>
    obtain ⟨valid,next⟩ := ih (step.valid v)
    exact ⟨valid,.cons step.produces next⟩

/-- From the initialized resident, for arbitrary repeated turns and
    arbitrary cuts through a submitted write. No observation history,
    initial funding proof, matching inventory or ledger replay as input. -/
theorem execution (checked : EndpointExecution.Checked bytes g e)
    (path : Run c loans (initial c e.start.host.held ownerID ordinary controls) es y)
    (calls : (Independent.run (PhysicalOwner.invoke g e.slots) 0 (Independent.actions es)).isSome) :
    Valid c y ∧ Kernel.Future e.program Role.Recursive.gate loans e.start
      (es.flatMap PhysicalOwner.expand) y.stock.host ∧
    Independent.Merge PhysicalOwner.signal (Independent.actions es)
      (Independent.reports PhysicalOwner.signal es) es ∧
    Inventory e.start.host.held y.stock ∧ (PhysicalOwner.admissions es).Nodup ∧
    ∀ r ∈ y.stock.held, (Kernel.Sites.settle loans y.stock.host (.inr r)).isSome ↔
      ¬Kernel.Sites.Uses y.stock.pending (fun x => loans x.key) r := by
  obtain ⟨valid,physical⟩ := path.project (prepared c _ _ _ _)
  exact ⟨valid,PhysicalOwner.reconstruct checked physical calls⟩

/-- The calls and the owner's replay use exactly the same ordered events.
    There is no input trace to complete, sort or merge after the fact. -/
theorem emitted (checked : EndpointExecution.Checked bytes g e)
    (saved : EndpointGo.accepts binding e.names decls e.boolean direct g file = true)
    (path : Run c loans (initial c e.start.host.held ownerID ordinary controls) es y)
    (calls : (Independent.run (PhysicalOwner.invoke g e.slots) 0 (Independent.actions es)).isSome) :
    let events := es.flatMap PhysicalOwner.expand
    ∃ b arms j, EndpointGo.read binding e.names decls = some b ∧
      EndpointGo.render b e.boolean direct arms = some file ∧
      Installed.drive (EndpointTarget.table g) e.slots 0 events = some j ∧
      Role.Switch.Calls arms 0 events j (Role.Execution.polls events).length ∧
      Installed.replay loans e.start.host events = some y.stock.host :=
  EndpointExecution.method checked saved (execution checked path calls).2.1

#print axioms execution
#print axioms emitted
#print axioms Budget.output
#print axioms Budget.unchanged
#print axioms Budget.booking
#print axioms Budget.returned
#print axioms submitted
#print axioms refused
#print axioms return_ready
#print axioms debit
#print axioms no_early_debit
#print axioms last_use
#print axioms stopped
#print axioms Valid.scan
#print axioms Valid.exclusive
#print axioms omission
#print axioms shorter_replays
end Koto.Exchange
