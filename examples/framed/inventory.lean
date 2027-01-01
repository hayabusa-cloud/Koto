import TableBridge
import Flow

/-! Physical custody of the original and retransmission banks. The owner
    retains publication bits and issued record identities after returning
    receipts. The two counts are history variables. -/
namespace Koto.Framed.Table
open Urex.Receipt

abbrev Address := Flow.Address

structure Stock where
  slots : Address → Option Handle
  sent : Address → Bool
  issued : Handle → Bool
  accepted : Handle → Nat
  returned : Handle → Nat

def Stock.empty : Stock := ⟨fun _ => none,fun _ => false,fun _ => false,fun _ => 0,fun _ => 0⟩

def Stock.allow (s : Stock) (a : Address) (h : Handle) : Bool :=
  !s.sent a && !s.issued h

def Stock.admit (s : Stock) (a : Address) (h : Handle) : Stock :=
  {s with slots := fun b => if b = a then some h else s.slots b,
          sent := fun b => if b = a then true else s.sent b,
          issued := fun k => if k = h then true else s.issued k,
          accepted := fun k => if k = h then s.accepted k + 1 else s.accepted k}

def Stock.retire (s : Stock) (a : Address) (h : Handle) : Stock :=
  {s with slots := fun b => if b = a then none else s.slots b,
          returned := fun k => if k = h then s.returned k + 1 else s.returned k}

def Stock.poll (s : Stock) (a : Address) (h : Handle) (w : Heap) : Stock :=
  let o := observeWith attempt h (matching w h)
  if o.returned == .success then s.retire a h else s

/-- Both normal drain and shutdown visit the same individual entries.
    Inactive grants, refused admissions and worker changes leave these
    fields untouched. The host supplies the entry heaps in owner order. -/
inductive Reached (l : Layout) : Stock → Prop where
  | start : Reached l .empty
  | send {s a h w row} (past : Reached l s)
      (guard : s.allow a h = true)
      (shape : Shaped l w) (read : lookupGo w h = .ok (some row))
      (eligible : rejectRecord true (row.phase == phaseAtSend) = false) :
      Reached l (s.admit a h)
  | poll {s a h w} (past : Reached l s)
      (held : s.slots a = some h) (shape : Shaped l w) : Reached l (s.poll a h w)

structure Recorded (s : Stock) : Prop where
  vacant : ∀ a, s.sent a = false → s.slots a = none
  fresh : ∀ h, s.issued h = false ↔ s.accepted h = 0

theorem recorded (r : Reached l s) : Recorded s := by
  induction r with
  | start => constructor <;> simp [Stock.empty]
  | @send s a h _ _ _ _ _ _ _ ih =>
    constructor
    · intro b absent
      by_cases eq : b = a
      · simp [Stock.admit,eq] at absent
      · simpa [Stock.admit,eq] using ih.vacant b (by simpa [Stock.admit,eq] using absent)
    · intro k
      by_cases eq : k = h
      · simp [Stock.admit,eq]
      · simpa [Stock.admit,eq] using ih.fresh k
  | @poll s a h _ _ _ _ ih =>
    dsimp only [Stock.poll]
    split
    · refine ⟨?_,ih.fresh⟩
      intro b absent
      simp [Stock.retire,ih.vacant b absent]
    · exact ih

/-- Derive the premises of physical conservation from tests on the
    live owner. The caller supplies neither vacancy nor freshness. -/
theorem admission (r : Reached l s) :
    s.allow a h = true ↔ s.sent a = false ∧ s.slots a = none ∧ s.accepted h = 0 := by
  have history := recorded r
  simp only [Stock.allow,Bool.and_eq_true,Bool.not_eq_true',history.fresh]
  exact ⟨fun ⟨free,fresh⟩ => ⟨free,history.vacant _ free,fresh⟩,fun p => ⟨p.1,p.2.2⟩⟩

theorem poll_history (s : Stock) (a : Address) (h : Handle) (w : Heap) :
    (s.poll a h w).sent = s.sent ∧ (s.poll a h w).issued = s.issued := by
  dsimp only [Stock.poll]
  split <;> exact ⟨rfl,rfl⟩

structure Balanced (l : Layout) (s : Stock) : Prop where
  once : ∀ h, s.accepted h ≤ 1
  live : ∀ a h, s.slots a = some h →
    Issued l h ∧ s.accepted h = 1 ∧ s.returned h = 0 ∧ ∀ b, s.slots b = some h → b = a
  absent : ∀ h, (∀ a, s.slots a ≠ some h) → s.returned h = s.accepted h

private theorem Balanced.admit (inv : Balanced l s) (empty : s.slots a = none)
    (fresh : s.accepted h = 0) (issued : Issued l h) : Balanced l (s.admit a h) := by
  have unseen : ∀ b, s.slots b ≠ some h := by
    intro b seen
    have := (inv.live b h seen).2.1
    omega
  constructor
  · intro k
    by_cases eq : k = h
    · simp [Stock.admit,eq,fresh]
    · simpa [Stock.admit,eq] using inv.once k
  · intro b k hb
    by_cases atNew : b = a
    · subst b
      have : h = k := by simpa [Stock.admit] using hb
      subst k
      refine ⟨issued,by simp [Stock.admit,fresh],(inv.absent h unseen).trans fresh,?_⟩
      intro c hc
      apply Classical.byContradiction
      intro ne
      exact unseen c (by simpa [Stock.admit,ne] using hc)
    · have held : s.slots b = some k := by simpa [Stock.admit,atNew] using hb
      have ne : k ≠ h := by rintro rfl; exact unseen b held
      obtain ⟨bound,one,zero,only⟩ := inv.live b k held
      refine ⟨bound,by simp [Stock.admit,ne,one],zero,?_⟩
      intro c hc
      by_cases atC : c = a
      · simp [Stock.admit,atC,Ne.symm ne] at hc
      · exact only c (by simpa [Stock.admit,atC] using hc)
  · intro k no
    have ne : k ≠ h := by rintro rfl; exact no a (by simp [Stock.admit])
    have gone : ∀ b, s.slots b ≠ some k := by
      intro b held
      by_cases atB : b = a
      · simp [atB,empty] at held
      · exact no b (by simp [Stock.admit,atB,held])
    simpa [Stock.admit,ne] using inv.absent k gone

private theorem Balanced.retire (inv : Balanced l s) (held : s.slots a = some h) :
    Balanced l (s.retire a h) := by
  obtain ⟨_,one,zero,only⟩ := inv.live a h held
  constructor
  · exact inv.once
  · intro b k hb
    by_cases atB : b = a
    · simp [Stock.retire,atB] at hb
    have before : s.slots b = some k := by simpa [Stock.retire,atB] using hb
    have ne : k ≠ h := by rintro rfl; exact atB (only b before)
    obtain ⟨bound,issued,pending,unique⟩ := inv.live b k before
    refine ⟨bound,issued,by simp [Stock.retire,ne,pending],?_⟩
    intro c hc
    by_cases atC : c = a
    · simp [Stock.retire,atC] at hc
    · exact unique c (by simpa [Stock.retire,atC] using hc)
  · intro k no
    by_cases eq : k = h
    · simp [Stock.retire,eq,one,zero]
    have gone : ∀ b, s.slots b ≠ some k := by
      intro b seen
      by_cases atB : b = a
      · simp [atB,held,Ne.symm eq] at seen
      · exact no b (by simp [Stock.retire,atB,seen])
    simpa [Stock.retire,eq] using inv.absent k gone

/-- Every prefix has at most one usable slot per physical admission.
    Removing a slot consumes the obligation exactly once. -/
theorem conservation (r : Reached l s) : Balanced l s := by
  induction r with
  | start => constructor <;> simp [Stock.empty]
  | send past guard shape read _ ih =>
    obtain ⟨_,empty,fresh⟩ := (admission past).mp guard
    exact ih.admit empty fresh (issued_of_read shape read)
  | poll _ held _ ih =>
    dsimp only [Stock.poll]
    split
    · exact ih.retire held
    · exact ih

/-- A terminal error or short write can retire a physical copy. Neither
    one authorizes the application to commit a successful delivery. -/
theorem completion (r : Reached l s) (held : s.slots a = some h) (shape : Shaped l w) :
    ∃ o, (lookupGo w h).map (observeWith attempt h) = .ok o ∧
      (s.poll a h w = s.retire a h ↔ CanReturn w h) ∧
      (¬ CanReturn w h → s.poll a h w = s) ∧
      (commit o = true ↔ ∃ row, matching w h = some row ∧ row.phase = .receipt ∧
        row.result.done = true ∧ row.result.released = true ∧ row.result.error = none ∧
        row.result.written = 4) := by
  have issued := ((conservation r).live a h held).1
  have diff : s ≠ s.retire a h := by
    intro e
    have atA := congrArg (fun t => t.slots a) e
    simp [Stock.retire,held] at atA
  obtain ⟨_,ready,ok⟩ := outcomes w h
  let o := observeWith contract h (matching w h)
  refine ⟨o,?_,?_,?_,ok⟩
  · rw [lookup_refines shape issued,attempt_eq]
    rfl
  · simp [Stock.poll,attempt_eq,diff,← ready]
  · intro no
    simp [Stock.poll,attempt_eq,mt ready.mp no]

private theorem atNotice {header xs p next n failed released}
    (prefixOk : Flow.run header .free xs = some p)
    (note : Flow.step header p (.notice n failed released) = some next) :
    (released = true ↔ (xs.map Flow.Event.start).sum = (xs.map Flow.Event.finish).sum) ∧
    (failed = false → released = true ∧ n = 4) := by
  have count := (Flow.balance prefixOk).1
  cases p <;> simp only [Flow.step] at note <;> try contradiction
  rename_i s
  cases target : s.flight <;> cases failed <;> cases released <;>
    simp [Flow.Phase.loan,target] at note count ⊢ <;> omega

/-- Poll the saved receipt at a terminal notification for this generation.
    The outstanding target count determines retirement, even on a stopped
    send. Only the error-free case can commit the four-byte output. -/
theorem notification {header xs p next} (r : Reached l s) (held : s.slots a = some h)
    (shape : Shaped l w) (read : lookupGo w h = .ok (some row))
    (done_ : row.result.done = true) (phase : row.phase = .receipt ↔ row.result.released = true)
    (prefixOk : Flow.run header .free xs = some p)
    (note : Flow.step header p (.notice row.result.written.toNat
      row.result.error.isSome row.result.released) = some next) :
    let clear := (xs.map Flow.Event.start).sum = (xs.map Flow.Event.finish).sum
    ∃ o, (lookupGo w h).map (observeWith attempt h) = .ok o ∧
      (s.poll a h w = s.retire a h ↔ clear) ∧
      (s.poll a h w).returned h = (if clear then 1 else 0) ∧
      (commit o = true ↔ row.result.error = none) := by
  have live := (conservation r).live a h held
  rw [lookup_refines shape live.1] at read
  have found := Except.ok.inj read
  obtain ⟨clear,success⟩ := atNotice prefixOk note
  obtain ⟨o,look,retire,wait,commitOk⟩ := completion r held shape
  have ready : CanReturn w h ↔ row.result.released = true := by
    simp [CanReturn,found,phase,done_]
  have retired := retire.trans (ready.trans clear)
  refine ⟨o,look,retired,?_,?_⟩
  · split
    · rename_i yes
      rw [retired.mpr yes]
      simp [Stock.retire,live.2.2.1]
    · rename_i no
      rw [wait (mt (ready.trans clear).mp no)]
      exact live.2.2.1
  · rw [commitOk]
    constructor
    · rintro ⟨old,seen,_,_,_,ok,_⟩
      rw [found] at seen
      cases seen
      exact ok
    · intro ok
      obtain ⟨released,size⟩ := success (by simp [ok])
      exact ⟨row,found,phase.mpr released,done_,released,ok,by omega⟩

/-- A successful drain has returned every admission, including every
    accepted retry. The statement makes no liveness assumption. -/
theorem drained (r : Reached l s) (done : ∀ a, s.slots a = none) :
    ∀ h, s.returned h = s.accepted h ∧ s.returned h ≤ 1 := by
  intro h
  have inv := conservation r
  have eq := inv.absent h (by simp [done])
  exact ⟨eq,eq.symm ▸ inv.once h⟩

/-- Every actual removal selects the matching record's old ticket. An
    issued reservation is debited once and leaves other cells alone. -/
theorem payment (r : Reached l s) (held : s.slots a = some h) (shape : Shaped l w)
    (removed : s.poll a h w ≠ s) :
    ∃ old, matching w h = some old ∧ old.phase = .receipt ∧
      old.result.done = true ∧ old.result.released = true ∧
      ∀ b, Ledger.Held old.charge b →
        ∃ f c cut next, h.provider = some f ∧ (w.providers f).connections[h.endpoint.slot]? = some c ∧
          Published program h c old cut ∧ Ledger.returnTicket debit b cut.ticket = some next ∧
          Ledger.Balanced next ∧ Ledger.returnTicket debit next cut.ticket = none ∧
          (∀ j, j ≠ cut.ticket.slot.toNat → next.cells j = b.cells j) ∧
          ∀ k, next.used (b.cells cut.ticket.slot.toNat).control k =
            b.used (b.cells cut.ticket.slot.toNat).control k - (b.cells cut.ticket.slot.toNat).amount k := by
  obtain ⟨_,_,_,wait,_⟩ := completion r held shape
  obtain ⟨old,matchH,ph,d,rel⟩ := Classical.byContradiction (mt wait removed)
  refine ⟨old,matchH,ph,d,rel,exact_debit w h old matchH ?_⟩
  rw [certified,ph,d,rel]
  rfl

/-- A service log lists the address and entry heap at each visit. Early
    stop, repeated passes, and a different order in shutdown are permitted. -/
def visit (s : Stock) (job : Address × Heap) : Stock :=
  match s.slots job.1 with
  | none => s
  | some h => s.poll job.1 h job.2

theorem sweep (r : Reached l s) (jobs : List (Address × Heap))
    (shape : ∀ x ∈ jobs, Shaped l x.2) :
    Reached l (jobs.foldl visit s) ∧
    (jobs.foldl visit s).accepted = s.accepted ∧
    ∀ a h, (jobs.foldl visit s).slots a = some h ↔
      s.slots a = some h ∧ ∀ w, (a,w) ∈ jobs → ¬ CanReturn w h := by
  induction jobs generalizing s with
  | nil => exact ⟨r,rfl,by simp⟩
  | cons job jobs ih =>
    obtain ⟨b,w⟩ := job
    have here : Shaped l w := shape (b,w) (by simp)
    have one : Reached l (visit s (b,w)) := by
      simp only [visit]
      cases e : s.slots b with
      | none => exact r
      | some h => exact .poll r e here
    obtain ⟨ok,kept,tail⟩ := ih one (fun x hx => shape x (by simp [hx]))
    refine ⟨ok,kept.trans ?_,?_⟩
    · simp only [visit,Stock.poll]
      split
      · rfl
      · split <;> rfl
    intro a h
    have atOne : (visit s (b,w)).slots a = some h ↔
        s.slots a = some h ∧ (a = b → ¬ CanReturn w h) := by
      simp only [visit]
      cases e : s.slots b with
      | none =>
        by_cases eq : a = b <;> simp [eq,e]
      | some k =>
        dsimp only
        obtain ⟨_,_,retire,wait,_⟩ := completion r e here
        by_cases ready : CanReturn w k
        · rw [retire.mpr ready]
          by_cases eq : a = b
          · subst a; by_cases same : k = h
            · subst h; simp [Stock.retire,e,ready]
            · simp [Stock.retire,e,same]
          · simp [Stock.retire,eq]
        · rw [wait ready]
          by_cases eq : a = b
          · subst a; by_cases same : k = h
            · subst h; simp [e,ready]
            · simp [e,same]
          · simp [eq]
    rw [List.foldl_cons,tail,atOne]
    simp only [List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨held,first⟩,rest⟩
      refine ⟨held,?_⟩
      rintro v (⟨eq,rfl⟩|member)
      · exact first eq
      · exact rest v member
    · rintro ⟨held,all⟩
      exact ⟨⟨held,fun eq => all w (.inl ⟨eq,rfl⟩)⟩,fun v mem => all v (.inr mem)⟩

/-- This is an exact condition for completing the drain. The visits need
    not be simultaneous. Each outstanding copy needs its own ready visit. -/
theorem settlement (r : Reached l s) (jobs : List (Address × Heap))
    (shape : ∀ x ∈ jobs, Shaped l x.2) :
    (∀ a, (jobs.foldl visit s).slots a = none) ↔
    ∀ a h, s.slots a = some h → ∃ w, (a,w) ∈ jobs ∧ CanReturn w h := by
  obtain ⟨_,_,pending⟩ := sweep r jobs shape
  constructor
  · intro empty a h held
    apply Classical.byContradiction
    intro absent
    have := (pending a h).mpr ⟨held,fun w seen ready => absent ⟨w,seen,ready⟩⟩
    simp [empty] at this
  · intro served a
    cases e : (jobs.foldl visit s).slots a with
    | none => rfl
    | some h =>
      obtain ⟨held,miss⟩ := (pending a h).mp e
      obtain ⟨w,seen,ready⟩ := served a h held
      exact (miss w seen ready).elim

/-- Observe which physical obligation a service visit would discharge.
    The host keeps the handle local. Only the poll report crosses a worker
    connection. -/
def reclaimAt (s : Stock) (a : Address) (w : Heap) : Except Fault (Option Handle) :=
  match s.slots a with
  | none => .ok none
  | some h => (lookupGo w h).map fun row => (observeWith attempt h row).reclaim

theorem reclaim_iff (r : Reached l s) (shape : Shaped l w) :
    reclaimAt s a w = .ok (some h) ↔ s.slots a = some h ∧ CanReturn w h := by
  unfold reclaimAt
  cases e : s.slots a with
  | none => simp
  | some k =>
    dsimp only
    have issued := ((conservation r).live a k e).1
    rw [lookup_refines shape issued,attempt_eq]
    change Except.ok (ε := Fault) (observeWith contract k (matching w k)).reclaim =
      .ok (some h) ↔ some k = some h ∧ CanReturn w h
    obtain ⟨reclaim,ready,_⟩ := outcomes w k
    rw [reclaim]
    by_cases eq : k = h
    · subst h
      simp [← ready]
    · split <;> simp [eq]

/-- At a fixed endpoint compare two obligations of a replacement. Can
    every numbered request be answered the same way? Can each owner visit
    reclaim exactly the same handle? Necessity assumes a possible ready
    heap for each live handle, without requiring simultaneous readiness. -/
theorem replacement {x y : Port.Native.Drive.Window} (left : Reached l s) (right : Reached l t)
    (possible : ∀ a h, s.slots a = some h ∨ t.slots a = some h →
      ∃ w, Shaped l w ∧ CanReturn w h) :
    (x = y ∧ s.slots = t.slots) ↔
      (∀ n, Port.Native.Drive.decidePoll x n = Port.Native.Drive.decidePoll y n) ∧
      (∀ a w, Shaped l w → reclaimAt s a w = reclaimAt t a w) := by
  rw [Port.Native.Drive.exact]
  constructor
  · rintro ⟨reports,same⟩
    exact ⟨reports,fun _ _ _ => by simp only [reclaimAt,same]⟩
  · rintro ⟨reports,equal⟩
    refine ⟨reports,?_⟩
    funext a
    cases e : s.slots a with
    | some h =>
      obtain ⟨w,shape,ready⟩ := possible a h (.inl e)
      have step := (reclaim_iff left shape).mpr ⟨e,ready⟩
      rw [equal a w shape] at step
      exact ((reclaim_iff right shape).mp step).1.symm
    | none =>
      cases f : t.slots a with
      | none => rfl
      | some h =>
        obtain ⟨w,shape,ready⟩ := possible a h (.inr f)
        have step := (reclaim_iff right shape).mpr ⟨f,ready⟩
        rw [← equal a w shape] at step
        exact e.symm.trans ((reclaim_iff left shape).mp step).1

/-- Compare both admission checks independently. Together with the
    poll and reclamation observations they determine even the two
    history counts, which are absent from the generated owner. -/
theorem owner_iff {x y : Port.Native.Drive.Window} (left : Reached l s) (right : Reached l t)
    (possible : ∀ a h, s.slots a = some h ∨ t.slots a = some h →
      ∃ w, Shaped l w ∧ CanReturn w h) :
    (x = y ∧ s = t) ↔
      (∀ n, Port.Native.Drive.decidePoll x n = Port.Native.Drive.decidePoll y n) ∧
      (∀ a w, Shaped l w → reclaimAt s a w = reclaimAt t a w) ∧
      (∀ a, s.sent a = t.sent a) ∧ (∀ h, s.issued h = t.issued h) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨reports,reclaim,addresses,handles⟩
    obtain ⟨window,slots⟩ := (replacement left right possible).mpr ⟨reports,reclaim⟩
    have a := conservation left
    have b := conservation right
    have count : s.accepted = t.accepted := by
      funext h
      have iff : s.accepted h = 0 ↔ t.accepted h = 0 := by
        rw [← (recorded left).fresh,← (recorded right).fresh,handles]
      have := a.once h
      have := b.once h
      omega
    have paid : s.returned = t.returned := by
      funext h
      by_cases live : ∃ i, s.slots i = some h
      · obtain ⟨i,held⟩ := live
        rw [(a.live i h held).2.2.1,(b.live i h (by rwa [← slots])).2.2.1]
      · have absent : ∀ i, s.slots i ≠ some h := fun i e => live ⟨i,e⟩
        rw [a.absent h absent,b.absent h (by rwa [← slots]),count]
    refine ⟨window,?_⟩
    have banks := funext addresses
    have records := funext handles
    cases s; cases t
    simp_all only

#print axioms admission
#print axioms poll_history
#print axioms owner_iff
#print axioms reclaim_iff
#print axioms replacement
#print axioms payment
#print axioms sweep
#print axioms settlement
#print axioms conservation
#print axioms completion
#print axioms notification
#print axioms drained
end Koto.Framed.Table
