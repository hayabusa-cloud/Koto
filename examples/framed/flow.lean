import Std

/-! Replay one owner's physical output observations. A CQE discharges
    a submitted target. A reservation debit discharges a receipt. The
    two counts coincide neither during a loan nor on a multi-part send. -/
namespace Koto.Framed.Flow

structure Key where
  resident : Nat
  endpoint : Nat
  slot : Nat
  generation : Nat
  ticket : Nat
  incarnation : Nat
  deriving DecidableEq, Repr

inductive Event where
  | borrow
  | queued (word : Nat)
  | stored (retry : Bool) (index word : Nat)
  | submit (token offset size : Nat)
  | target (token : Nat) (result : Int)
  | notice (written : Nat) (failed released : Bool)
  | debit
  deriving DecidableEq, Repr

structure Active where
  offset : Nat := 0
  flight : Option (Nat × Nat) := none
  stopped : Bool := false
  deriving DecidableEq, Repr

inductive Phase where
  | free
  | draft
  | queued (word : Nat)
  | active (s : Active)
  | ready (failed : Bool)
  | paid (failed : Bool)
  deriving DecidableEq, Repr

-- Linux zcall.EAGAIN is 11. For a nonempty SEND, Framed.written
-- retries only -EAGAIN. Zero and every other error stop the endpoint.
def sendFailed (result : Int) : Bool := result ≤ 0 && result != -11

/-- Four payload bytes. The framed provider submits its single header
    byte separately. A stop may fix the error before the last target
    returns and may still be followed by positive byte progress. -/
def step (header : Nat) : Phase → Event → Option Phase
  | .free, .borrow => some .draft
  | .draft, .queued w => some (.queued w)
  | .queued w, .stored _ _ v => if w = v then some (.active {}) else none
  | .active s, .submit t off n =>
    let endOfPart := if off < header then header else header + 4
    if !s.stopped && s.flight.isNone && off == s.offset && off < endOfPart && n == endOfPart - off
    then some (.active {s with flight := some (t,n)}) else none
  | .active s, .target t n =>
    match s.flight with
    | none => none
    | some (u,len) =>
      if t = u ∧ n.toNat ≤ len then
        some (.active ⟨s.offset + n.toNat, none, s.stopped || sendFailed n⟩)
      else none
  | .active s, .notice written failed released =>
    if written ≠ s.offset - header then none
    else if released then
      -- A full write succeeds unless a stop already fixed the outcome.
      if s.flight.isNone && failed == (s.stopped || written != 4) then some (.ready failed)
      else none
    else if !s.stopped && failed && s.flight.isSome then some (.active {s with stopped := true})
    else none
  | .ready failed, .debit => some (.paid failed)
  | _, _ => none

def run (header : Nat) (p : Phase) (xs : List Event) :=
  xs.foldlM (step header) p

def Phase.loan : Phase → Nat
  | .active s => if s.flight.isSome then 1 else 0
  | _ => 0

def Phase.live : Phase → Nat
  | .active _ | .queued _ | .ready _ => 1
  | _ => 0

def Phase.issued : Phase → Nat
  | .free | .draft => 0
  | _ => 1

def Event.send : Event → Nat | .queued _ => 1 | _ => 0
def Event.pay : Event → Nat | .debit => 1 | _ => 0
def Event.start : Event → Nat | .submit .. => 1 | _ => 0
def Event.finish : Event → Nat | .target .. => 1 | _ => 0

private theorem account {h p e q} (ok : step h p e = some q) :
    p.loan + e.start = q.loan + e.finish ∧ p.live + e.send = q.live + e.pay ∧
    p.issued + e.send = q.issued := by
  cases p <;> cases e <;> simp only [step] at ok <;> try contradiction
  all_goals repeat' first | split at ok | contradiction
  all_goals
    injection ok with result
    subst q
    simp_all [Phase.loan,Phase.live,Phase.issued,Event.send,Event.pay,Event.start,Event.finish]

/-- Any checked prefix accounts for every accepted record and target.
    A second admission of the same incarnation is impossible. -/
theorem balance {h p q xs} (ok : run h p xs = some q) :
    p.loan + (xs.map Event.start).sum = q.loan + (xs.map Event.finish).sum ∧
    p.live + (xs.map Event.send).sum = q.live + (xs.map Event.pay).sum ∧
    p.issued + (xs.map Event.send).sum = q.issued := by
  unfold run at ok
  induction xs generalizing p with
  | nil => simp at ok; subst q; simp
  | cons e xs ih =>
    simp only [List.foldlM_cons] at ok
    cases a : step h p e with
    | none => simp [a] at ok
    | some m =>
      obtain ⟨_,_,_⟩ := account a
      specialize ih (p := m) (by simpa [a] using ok)
      simp only [List.map_cons,List.sum_cons]
      omega

theorem paid {h xs failed} (ok : run h .free xs = some (.paid failed)) :
    (xs.map Event.send).sum = 1 ∧ (xs.map Event.pay).sum = 1 ∧
    (xs.map Event.start).sum = (xs.map Event.finish).sum := by
  have := balance ok
  simp only [Phase.loan,Phase.live,Phase.issued] at this
  omega

abbrev Trace := List (Key × Event)

def actions (xs : Trace) (k : Key) := (xs.filter fun e => e.1 == k).map Prod.snd

-- Independently project the lifetimes onto both physical pools. A slot
-- can be reused after payment only with a strictly newer generation.
def reuse {α : Type} [BEq α] (slot : Key → α) (gen : Key → Nat) (i : α) (xs : Trace) : Bool :=
  let events := xs.filter fun e => slot e.1 == i
  let change := fun (state : Nat × Option Key) ((k,e) : Key × Event) =>
    match e with
    | .borrow => if state.2.isNone && gen k > state.1 then some (gen k,some k) else none
    | .debit => if state.2 == some k then some (state.1,none) else none
    | _ => if state.2 == some k then some state else none
  (events.foldlM change (0,none)).any fun s => s.2.isNone

abbrev Lane := Nat × Nat
-- The owner keeps the original and retry at the same index in separate banks.
abbrev Address := Bool × Nat

def Event.address : Event → Option Address
  | .stored retry i _ => some (retry,i)
  | _ => none

def Key.lane (k : Key) : Lane := (k.resident,k.endpoint)
def Key.record (k : Key) := (k.lane,k.slot)

def Event.stops : Event → Bool
  | .target _ n => sendFailed n
  | .notice _ failed _ => failed
  | _ => false

def Event.drains : Event → Bool
  | .target .. | .notice _ true true | .debit => true
  | _ => false

-- Once one record fails, the whole connection can only drain.
def stopOrder : Trace → Bool
  | [] => true
  | (_,e) :: es => if e.stops then es.all (·.2.drains) else stopOrder es

-- The queue records the order of releases. When a stop leaves the head
-- on loan, Framed.stop releases the queued tail before that final target.
def fifo (xs : Trace) (lane : Lane) : Bool :=
  let events := xs.filter fun e => e.1.lane == lane
  let advance := fun (q : List Key) ((k,e) : Key × Event) =>
    match e with
    | .queued _ => some (q ++ [k])
    | .submit .. | .target .. =>
      if q.head? == some k then some q else none
    | .notice _ _ released =>
      if q.head? != some k then none
      else if released then some q.tail else some (q.tail ++ [k])
    | _ => some q
  stopOrder events && events.foldlM advance [] == some []

-- A token can be reused after its target. A second record cannot
-- acquire that token while the previous submission is outstanding.
def route (t : Nat) (held : Option Key) (entry : Key × Event) : Option (Option Key) :=
  match entry.2 with
  | .submit u .. => if u != t then some held else if held.isNone then some (some entry.1) else none
  | .target u _ => if u != t then some held else if held == some entry.1 then some none else none
  | _ => some held

def token (e : Event) : Option Nat := match e with
  | .submit t .. | .target t _ => some t
  | _ => none

def routed (xs : Trace) : Bool :=
  (xs.filterMap fun e => token e.2).eraseDups.all fun t =>
    xs.foldlM (route t) none == some none

private theorem atEvent {pre post : Trace} {k : Key} {e : Event} {t : Nat}
    (ok : routed (pre ++ (k,e) :: post)) (atToken : token e = some t) :
    ∃ before after, pre.foldlM (route t) none = some before ∧
      route t before (k,e) = some after := by
  have h := List.all_eq_true.mp ok t (by
    rw [List.mem_eraseDups,List.mem_filterMap]
    exact ⟨(k,e),by simp,atToken⟩)
  have run := eq_of_beq h
  rw [List.foldlM_append] at run
  cases a : pre.foldlM (route t) none with
  | none => simp [a] at run
  | some before =>
    cases b : route t before (k,e) with
    | none => simp [a,List.foldlM_cons,b] at run
    | some after => exact ⟨before,after,rfl,b⟩

theorem submission {pre post : Trace} {k t off n}
    (ok : routed (pre ++ (k,.submit t off n) :: post)) :
    pre.foldlM (route t) none = some none := by
  obtain ⟨held,next,h,valid⟩ := atEvent (t := t) ok rfl
  cases held <;> simp_all [route]

theorem target {pre post : Trace} {k t n}
    (ok : routed (pre ++ (k,.target t n) :: post)) :
    pre.foldlM (route t) none = some (some k) := by
  obtain ⟨held,next,h,valid⟩ := atEvent (t := t) ok rfl
  by_cases eq : held = some k
  · exact eq ▸ h
  · simp [route,eq] at valid

def replay (header : Nat) (failed : Address → Bool) (xs : Trace) : Bool :=
  let keys := (xs.map Prod.fst).eraseDups
  let queued := xs.filterMap fun (k,e) => match e with | .queued _ => some k | _ => none
  let stored := xs.filterMap fun (k,e) => match e with | .stored .. => some k | _ => none
  routed xs && queued == stored && (keys.map Key.lane).eraseDups.all (fifo xs) &&
  keys.all fun k =>
    let es := actions xs k
    k.endpoint != 0 && reuse Key.record Key.generation k.record xs &&
    reuse Key.ticket Key.incarnation k.ticket xs &&
    (es.findSome? Event.address).any fun a => run header .free es == some (.paid (failed a))

def stored (xs : Trace) := xs.filterMap fun (k,e) => match e with
  | .stored retry i w => some (k.lane,retry,i,w)
  | _ => none

/-- The probe uses a single buffer on one resident. All events of its
    first use must precede transfer, even if a second record is available. -/
def check (header : Nat) (expected : List (Nat × Nat)) (failed : Bool) (xs : Trace) : Bool :=
  let keys := (xs.map Prod.fst).eraseDups
  let serial := keys.flatMap fun k => (actions xs k).map fun e => (k,e)
  serial == xs && !xs.isEmpty &&
  (expected.map Prod.fst).eraseDups == expected.map Prod.fst &&
  (keys.head?.any fun k => stored xs == expected.map fun (i,w) => (k.lane,false,i,w)) &&
  replay header (fun _ => failed) xs

private theorem drainAfter {pre post : Trace} {k e}
    (ok : stopOrder (pre ++ (k,e) :: post)) (stop : e.stops) :
    post.all (·.2.drains) := by
  induction pre with
  | nil => simpa [stopOrder,stop] using ok
  | cons entry pre ih =>
    simp only [List.cons_append,stopOrder] at ok
    split at ok
    · simp only [List.all_append,List.all_cons,Bool.and_eq_true] at ok
      exact ok.2.2
    · exact ih ok

/-- A terminal result rules out new work and successful notices for
    every copy on this connection, even across a worker change. -/
theorem noRestart {h failed pre post k e}
    (ok : replay h failed (pre ++ (k,e) :: post)) (stop : e.stops)
    (later : (j,f) ∈ post) (same : j.lane = k.lane) : f.drains := by
  have member : k.lane ∈ (((pre ++ (k,e) :: post).map Prod.fst).eraseDups.map Key.lane).eraseDups := by
    rw [List.mem_eraseDups,List.mem_map]
    exact ⟨k,by simp,rfl⟩
  have order := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 k.lane member
  have stopped := (Bool.and_eq_true_iff.mp order).1
  rw [List.filter_append,List.filter_cons_of_pos (by simp)] at stopped
  exact List.all_eq_true.mp (drainAfter stopped stop) (j,f)
    (List.mem_filter.mpr ⟨later,by simp [same]⟩)

theorem disposition {h failed xs} (ok : replay h failed xs)
    (seen : (k,e) ∈ xs) :
    ∃ a, (actions xs k).findSome? Event.address = some a ∧
      run h .free (actions xs k) = some (.paid (failed a)) := by
  have member : k ∈ (xs.map Prod.fst).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem seen
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k member
  have result := (Bool.and_eq_true_iff.mp one).2
  cases addr : (actions xs k).findSome? Event.address with
  | none => simp [addr] at result
  | some a => exact ⟨a,rfl,by simpa [addr] using result⟩

theorem settlement {h failed xs} (ok : replay h failed xs)
    (seen : (k,e) ∈ xs) :
    let es := actions xs k
    (es.map Event.send).sum = 1 ∧ (es.map Event.pay).sum = 1 ∧
    (es.map Event.start).sum = (es.map Event.finish).sum := by
  obtain ⟨_,_,result⟩ := disposition ok seen
  exact paid result

/-- After returning the input or control reservation, the same connection
    generation may still owe receipt debits. -/
def settledTail (lane : Lane) (xs : Trace) : Bool :=
  xs.all fun (k,e) => k.lane != lane || e == .debit

def Released (h : Nat) (xs : Trace) (k : Key) : Prop :=
  ∃ b, run h .free (actions xs k) = some (.ready b) ∨
       run h .free (actions xs k) = some (.paid b)

private theorem lastDebit {h b pre post}
    (complete : run h .free (pre ++ post) = some (.paid b)) :
    (∀ e ∈ post, e = Event.debit) ↔
      ∃ v, run h .free pre = some (.ready v) ∨ run h .free pre = some (.paid v) := by
  rw [run,List.foldlM_append] at complete
  cases cut : run h .free pre with
  | none => simp [run] at cut; simp [cut] at complete
  | some p =>
    have r : run h p post = some (.paid b) := by
      unfold run at cut
      simpa [cut,run] using complete
    cases post with
    | nil => simp [run] at r; simp [r]
    | cons e es =>
      cases p with
      | ready v =>
        cases e <;> simp [run,step] at r
        cases es <;> simp_all [step]
      | paid v => simp [run,step] at r
      | _ =>
        refine ⟨fun only => ?_, by simp⟩
        have eq := only e (by simp)
        subst e
        simp [run,step] at r

private theorem memActions {xs k e} : e ∈ actions xs k ↔ (k,e) ∈ xs := by
  simp [actions,List.mem_map,List.mem_filter]

/-- On a completed replay the suffix test is exact. Every observed record
    of this generation has been released, whether or not it was debited. -/
theorem settledTail_iff {h failed pre post lane}
    (ok : replay h failed (pre ++ post)) :
    settledTail lane post ↔
      ∀ k e, (k,e) ∈ pre ++ post → k.lane = lane → Released h pre k := by
  have one : ∀ k e, (k,e) ∈ pre ++ post →
      ((∀ f ∈ actions post k, f = Event.debit) ↔ Released h pre k) := by
    intro k e seen
    obtain ⟨_,_,paid⟩ := disposition ok seen
    rw [show actions (pre ++ post) k = actions pre k ++ actions post k by
      simp [actions]] at paid
    exact lastDebit paid
  rw [settledTail,List.all_eq_true]
  constructor
  · intro all k e seen same
    apply (one k e seen).mp
    intro f mem
    simpa [same] using all (k,f) (memActions.mp mem)
  · intro released ⟨k,e⟩ mem
    by_cases same : k.lane = lane
    · have seen : (k,e) ∈ pre ++ post := List.mem_append_right _ mem
      have eq := (one k e seen).mpr (released k e seen same) e (memActions.mpr mem)
      simp [eq]
    · simp [same]

/-- An interrupted request with an outstanding physical target cannot
    release its ticket. A late positive CQE still contributes bytes. -/
theorem late :
    let sent : List Event := [.borrow,.queued 6,.stored false 0 6,.submit 7 0 4,.notice 0 true false]
    run 0 .free (sent ++ [.debit]) = none ∧
    run 0 .free (sent ++ [.target 7 2,.notice 2 true true,.debit]) = some (.paid true) ∧
    run 0 .free (sent ++ [.target 7 4,.notice 4 false true,.debit]) = none := by decide

#print axioms balance
#print axioms submission
#print axioms target
#print axioms noRestart
#print axioms disposition
#print axioms settlement
#print axioms settledTail_iff
#print axioms late
end Koto.Framed.Flow
