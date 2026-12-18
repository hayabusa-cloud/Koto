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
  | stored (index word : Nat)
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

/-- Four payload bytes. The framed provider submits its single header
    byte separately. A stop may fix the error before the last target
    returns and may still be followed by positive byte progress. -/
def step (header : Nat) : Phase → Event → Option Phase
  | .free, .borrow => some .draft
  | .draft, .queued w => some (.queued w)
  | .queued w, .stored _ v => if w = v then some (.active {}) else none
  | .active s, .submit t off n =>
    let endOfPart := if off < header then header else header + 4
    if !s.stopped && s.flight.isNone && off == s.offset && off < endOfPart && n == endOfPart - off
    then some (.active {s with flight := some (t,n)}) else none
  | .active s, .target t n =>
    match s.flight with
    | none => none
    | some (u,len) =>
      if t = u ∧ n.toNat ≤ len then
        some (.active {s with offset := s.offset + n.toNat, flight := none})
      else none
  | .active s, .notice written failed released =>
    if written ≠ s.offset - header then none
    else if released then
      if s.flight.isNone && (failed || (!s.stopped && written == 4)) then some (.ready failed)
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
def reuse (slot : Key → Nat) (gen : Key → Nat) (i : Nat) (xs : Trace) : Bool :=
  let events := xs.filter fun e => slot e.1 == i
  let change := fun (state : Nat × Option Key) ((k,e) : Key × Event) =>
    match e with
    | .borrow => if state.2.isNone && gen k > state.1 then some (gen k,some k) else none
    | .debit => if state.2 == some k then some (state.1,none) else none
    | _ => if state.2 == some k then some state else none
  (events.foldlM change (0,none)).any fun s => s.2.isNone

def stored (xs : Trace) := xs.filterMap fun (_,e) => match e with
  | .stored i w => some (i,w)
  | _ => none

/-- The probe uses a single buffer on one resident. All events of its
    first use must precede transfer, even if a second record is available. -/
def check (header : Nat) (expected : List (Nat × Nat)) (failed : Bool) (xs : Trace) : Bool :=
  let keys := (xs.map Prod.fst).eraseDups
  let serial := keys.flatMap fun k => (actions xs k).map fun e => (k,e)
  serial == xs && stored xs == expected && !xs.isEmpty &&
  (expected.map Prod.fst).eraseDups == expected.map Prod.fst &&
  keys.all fun k =>
    k.endpoint != 0 && keys.all (fun j => j.resident == k.resident && j.endpoint == k.endpoint) &&
    reuse Key.slot Key.generation k.slot xs && reuse Key.ticket Key.incarnation k.ticket xs &&
    run header .free (actions xs k) == some (.paid failed)

theorem settlement {h expected failed xs} (ok : check h expected failed xs)
    (seen : (k,e) ∈ xs) :
    let es := actions xs k
    (es.map Event.send).sum = 1 ∧ (es.map Event.pay).sum = 1 ∧
    (es.map Event.start).sum = (es.map Event.finish).sum := by
  have member : k ∈ (xs.map Prod.fst).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_map_of_mem seen
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k member
  exact paid (h := h) (failed := failed) (eq_of_beq (Bool.and_eq_true_iff.mp one).2)

/-- An interrupted request with an outstanding physical target cannot
    release its ticket. A late positive CQE still contributes bytes. -/
theorem late :
    let sent : List Event := [.borrow,.queued 6,.stored 0 6,.submit 7 0 4,.notice 0 true false]
    run 0 .free (sent ++ [.debit]) = none ∧
    run 0 .free (sent ++ [.target 7 2,.notice 2 true true,.debit]) = some (.paid true) ∧
    run 0 .free (sent ++ [.target 7 4,.notice 4 false true,.debit]) = none := by decide

#print axioms balance
#print axioms settlement
#print axioms late
end Koto.Framed.Flow
