import Proof.Audit

/-! One receipted ballot on a surviving byte stream. A completed byte may
    carry a control signal. Only the caller that owns the port may poll it. -/
namespace Koto.LobbyReceipt

inductive Signal where | blocked | more deriving DecidableEq

def Signal.control : Signal → Sequence.Control
  | .blocked => .wouldBlock
  | .more => .errMore

inductive ByteReply (α : Type) where
  | wait (why : Signal)
  | moved (value : α) (signal : Option Signal)

structure Inputs (α : Type) where
  payload : ByteReply α
  receipt : ByteReply Unit

inductive Cut (α : Type) where
  | payload | receipt (value : α) | publish (value : α)
  deriving DecidableEq

inductive Cursor (α : Type) where
  | live (cut : Cut α) | done (value : α)
  deriving DecidableEq

inductive Event (α : Type) where
  | payload (value : α) | receipt | commit (value : α)
  deriving DecidableEq

inductive Answer (α : Type) where
  | wait (why : Signal) | committed (value : α) | finished
  deriving DecidableEq

structure Round (α : Type) where
  next : Cursor α
  events : List (Event α)
  answer : Answer α

def takeReceipt (a : α) : ByteReply Unit → Round α
  | .wait s => ⟨.live (.receipt a), [], .wait s⟩
  | .moved () (some s) => ⟨.live (.publish a), [.receipt], .wait s⟩
  | .moved () none => ⟨.done a, [.receipt, .commit a], .committed a⟩

def poll (s : Cursor α) (i : Inputs α) : Round α :=
  match s with
  | .live .payload =>
    match i.payload with
    | .wait why => ⟨s, [], .wait why⟩
    | .moved a (some why) => ⟨.live (.receipt a), [.payload a], .wait why⟩
    | .moved a none =>
      let r := takeReceipt a i.receipt
      {r with events := .payload a :: r.events}
  | .live (.receipt a) => takeReceipt a i.receipt
  | .live (.publish a) => ⟨.done a, [.commit a], .committed a⟩
  | .done _ => ⟨s, [], .finished⟩

def history : Cursor α → List (Event α)
  | .live .payload => []
  | .live (.receipt a) => [.payload a]
  | .live (.publish a) => [.payload a, .receipt]
  | .done a => [.payload a, .receipt, .commit a]

private theorem receipt_history (a : α) (b : ByteReply Unit) :
    Event.payload a :: (takeReceipt a b).events = history (takeReceipt a b).next := by
  cases b with
  | wait => rfl
  | moved _ sig => cases sig <;> rfl

theorem poll_history (s : Cursor α) (i : Inputs α) :
    history s ++ (poll s i).events = history (poll s i).next := by
  cases s with
  | done => rfl
  | live c =>
    cases c with
    | publish => rfl
    | receipt a => exact receipt_history a i.receipt
    | payload =>
      rcases i with ⟨data, ack⟩
      cases data with
      | wait => rfl
      | moved a sig =>
        cases sig with
        | none => exact receipt_history a ack
        | some => rfl

def run (s : Cursor α) : List (Inputs α) → Cursor α × List (Event α)
  | [] => (s, [])
  | i :: rest =>
    let first := poll s i
    let tail := run first.next rest
    (tail.1, first.events ++ tail.2)

/-- Any finite schedule from a fresh port produces exactly the prefix named
    by its final cursor. At completion the same ballot occurs once on the
    wire and once in the source commitment, with one receipt between them. -/
theorem trace_exact (s : Cursor α) (inputs : List (Inputs α)) :
    history s ++ (run s inputs).2 = history (run s inputs).1 := by
  induction inputs generalizing s with
  | nil => simp [run]
  | cons i rest ih =>
    simpa only [run, ← List.append_assoc, poll_history] using ih (poll s i).next

def progress (events : List (Event α)) : Nat :=
  events.countP fun | .payload _ => true | _ => false

theorem completed {inputs : List (Inputs α)} {a : α}
    (h : (run (.live .payload) inputs).1 = .done a) :
    (run (.live .payload) inputs).2 = [.payload a, .receipt, .commit a] ∧
      progress (run (.live .payload) inputs).2 = 1 := by
  have events := trace_exact (.live .payload) inputs
  rw [h] at events
  change (run (.live .payload) inputs).2 = [.payload a, .receipt, .commit a] at events
  exact ⟨events, by rw [events]; rfl⟩

/-- Handing off the cursor after any prefix preserves all later events,
    including a commitment whose payload crossed before the handoff. -/
theorem handoff (s : Cursor α) (before after : List (Inputs α)) :
    run s (before ++ after) =
      let first := run s before
      let last := run first.1 after
      (last.1, first.2 ++ last.2) := by
  induction before generalizing s with
  | nil => rfl
  | cons i rest ih => simp [run, ih, List.append_assoc]

def Round.reply (r : Round Bool) : Option Branch.Reply :=
  match r.answer with
  | .wait why => some ⟨⟨progress r.events, why.control⟩, false⟩
  | .committed a => some ⟨⟨progress r.events, .ok⟩, a⟩
  | .finished => none

def source (yes no : Branch.Program) (before after : Sequence.State) : Cursor Bool → Branch.Config
  | .live _ => ⟨.receive yes no, before⟩
  | .done a => ⟨if a then yes else no, after⟩

/-- A pending poll can report one payload byte and still leave the same
    receive instruction, resources and session state. A commit selects the
    branch for the retained value even when its poll moves zero bytes. -/
theorem receive_step (yes no : Branch.Program) (valid : (Sequence.Action.recv .bool).Valid s t)
    (c : Cut Bool) (i : Inputs Bool) :
    ∃ r, (poll (.live c) i).reply = some r ∧
      Branch.Step (source yes no s t (.live c)) r (source yes no s t (poll (.live c) i).next) := by
  have wait (n : Nat) (why : Signal) : Branch.Step ⟨.receive yes no, s⟩
      ⟨⟨n, why.control⟩, false⟩ ⟨.receive yes no, s⟩ :=
    .wait (by intro v h; cases h) (by cases why <;> decide)
  rcases i with ⟨data, ack⟩
  rcases data with why | ⟨a, (_ | why)⟩ <;>
    rcases ack with sig | ⟨⟨⟩, (_ | sig)⟩ <;> cases c
  all_goals first | exact ⟨_, rfl, .receive valid⟩ | exact ⟨_, rfl, wait _ _⟩

def replies (s : Cursor Bool) : List (Inputs Bool) → List Branch.Reply
  | [] => []
  | i :: rest =>
    let r := poll s i
    r.reply.toList ++ replies r.next rest

theorem receive_run (yes no : Branch.Program) (valid : (Sequence.Action.recv .bool).Valid s t)
    (c : Cursor Bool) (inputs : List (Inputs Bool)) :
    Branch.Run (source yes no s t c) (replies c inputs)
      (source yes no s t (run c inputs).1) := by
  induction inputs generalizing c with
  | nil => exact .nil
  | cons i rest ih =>
    cases c with
    | done a => exact ih (.done a)
    | live k =>
      obtain ⟨r, found, step⟩ := receive_step yes no valid k i
      simpa only [replies, found, Option.toList_some, List.singleton_append, run] using
        Branch.Run.cons step (ih (poll (.live k) i).next)

def quiet : Inputs α := ⟨.wait .blocked, .wait .blocked⟩
def receiptOnly : Inputs α := ⟨.wait .blocked, .moved () none⟩

/-- When the stream head is opaque, two single-poll experiments distinguish
    all live cuts by their public answers. Neither experiment supplies data. -/
theorem distinguish (x y : Cut α) :
    (∀ i, (poll (.live x) i).answer = (poll (.live y) i).answer) ↔ x = y := by
  constructor
  · intro h
    have dry := h quiet
    have ack := h receiptOnly
    cases x <;> cases y <;> simp [quiet, receiptOnly, poll, takeReceipt] at dry ack ⊢ <;> assumption
  · rintro rfl
    exact fun _ => rfl

theorem reachable (c : Cut α) :
    ∃ inputs, (run (.live .payload) inputs).1 = Cursor.live c := by
  cases c with
  | payload => exact ⟨[], rfl⟩
  | receipt a => exact ⟨[⟨.moved a (some .more), .wait .blocked⟩], rfl⟩
  | publish a => exact ⟨[⟨.moved a none, .moved () (some .more)⟩], rfl⟩

/-- If lanes can be polled independently, even a joint checkpoint must
    distinguish every pair of admitted vectors that differ at one lane. -/
theorem checkpoint_injective {ι R : Type} {A : ι → Type}
    (encode : ((j : ι) → Cut (A j)) → R)
    (answer : (j : ι) → R → Inputs (A j) → Answer (A j))
    (correct : ∀ s j i, answer j (encode s) i = (poll (.live (s j)) i).answer)
    {s t} (h : encode s = encode t) : s = t := by
  funext j
  apply (distinguish _ _).mp
  intro i
  rw [← correct s, ← correct t, h]

/-- On a send the source supplies its original input again. On a receive
    the cut must retain the unknown Boolean. Both lists consist of distinct,
    reachable cuts, and each is sufficient to run the next poll. -/
theorem cut_counts :
    ∃ (tx : List (Cut Unit)) (rx : List (Cut Bool)),
      tx.length = 3 ∧ rx.length = 5 ∧ tx.Nodup ∧ rx.Nodup ∧
      (∀ c, c ∈ tx) ∧ (∀ c, c ∈ rx) := by
  refine ⟨[.payload, .receipt (), .publish ()],
    [.payload, .receipt false, .receipt true, .publish false, .publish true],
    rfl, rfl, by decide, by decide, ?_, ?_⟩
  · intro c
    cases c with
    | payload => decide
    | receipt u => cases u; decide
    | publish u => cases u; decide
  · rintro (_ | (_ | _) | (_ | _)) <;> decide

#koto_audit trace_exact
#koto_audit completed
#koto_audit handoff
#koto_audit receive_step
#koto_audit receive_run
#koto_audit distinguish
#koto_audit reachable
#koto_audit checkpoint_injective
#koto_audit cut_counts

end Koto.LobbyReceipt
