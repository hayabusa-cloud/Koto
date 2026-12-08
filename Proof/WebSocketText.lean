import Std

/-! UTF-8 completion at the data-fragment boundary of an open WebSocket text
    message. The grammar describes whole scalars independently of the decoder. -/
namespace Koto.Protocol.WebSocket.Text

abbrev Byte := Fin 256

structure Span where
  low : Byte
  high : Byte
  deriving DecidableEq, Repr

def Span.contains (r : Span) (b : Byte) : Bool := r.low ≤ b && b ≤ r.high

def trail : Span := ⟨0x80, 0xbf⟩

/-- Leading and trailing byte intervals of the alternatives in RFC 3629 §4. -/
def grammar : List (Span × List Span) :=
  [(⟨0, 0x7f⟩, []), (⟨0xc2, 0xdf⟩, [trail]),
   (⟨0xe0, 0xe0⟩, [⟨0xa0, 0xbf⟩, trail]), (⟨0xe1, 0xec⟩, [trail, trail]),
   (⟨0xed, 0xed⟩, [⟨0x80, 0x9f⟩, trail]), (⟨0xee, 0xef⟩, [trail, trail]),
   (⟨0xf0, 0xf0⟩, [⟨0x90, 0xbf⟩, trail, trail]),
   (⟨0xf1, 0xf3⟩, [trail, trail, trail]), (⟨0xf4, 0xf4⟩, [⟨0x80, 0x8f⟩, trail, trail])]

inductive Matches : List Span → List Byte → Prop where
  | nil : Matches [] []
  | cons : r.contains b = true → Matches rs bs → Matches (r :: rs) (b :: bs)

inductive Message : List Byte → Prop where
  | nil : Message []
  | scalar : (head, tail) ∈ grammar → head.contains b = true →
      Matches tail bytes → Message rest → Message (b :: (bytes ++ rest))

def Suffix (slots : List Span) (word : List Byte) : Prop :=
  ∃ bytes rest, word = bytes ++ rest ∧ Matches slots bytes ∧ Message rest

inductive State where
  | ready | one | two | three | afterE0 | afterED | afterF0 | afterF4
  deriving DecidableEq, Repr

def State.slots : State → List Span
  | .ready => []
  | .one => [trail]
  | .two => [trail, trail]
  | .three => [trail, trail, trail]
  | .afterE0 => [⟨0xa0, 0xbf⟩, trail]
  | .afterED => [⟨0x80, 0x9f⟩, trail]
  | .afterF0 => [⟨0x90, 0xbf⟩, trail, trail]
  | .afterF4 => [⟨0x80, 0x8f⟩, trail, trail]

def lead (b : Byte) : Option State :=
  if b < 0x80 then some .ready
  else if b < 0xc2 then none
  else if b ≤ 0xdf then some .one
  else if b = 0xe0 then some .afterE0
  else if b = 0xed then some .afterED
  else if b ≤ 0xef then some .two
  else if b = 0xf0 then some .afterF0
  else if b < 0xf4 then some .three
  else if b = 0xf4 then some .afterF4
  else none

private def follow (r : Span) (q : State) (b : Byte) : Option State :=
  if r.contains b then some q else none

def step (q : State) (b : Byte) : Option State :=
  match q with
  | .ready => lead b
  | .one => follow trail .ready b
  | .two => follow trail .one b
  | .three => follow trail .two b
  | .afterE0 => follow ⟨0xa0, 0xbf⟩ .one b
  | .afterED => follow ⟨0x80, 0x9f⟩ .one b
  | .afterF0 => follow ⟨0x90, 0xbf⟩ .two b
  | .afterF4 => follow ⟨0x80, 0x8f⟩ .two b

def run (q : State) : List Byte → Option State
  | [] => some q
  | b :: bs => (step q b).bind (fun next => run next bs)

@[simp] private theorem suffix_nil : Suffix [] w ↔ Message w := by
  constructor
  · rintro ⟨_, rest, rfl, h, hr⟩
    cases h
    exact hr
  · exact fun h => ⟨[], _, rfl, .nil, h⟩

private theorem suffix_cons : Suffix (r :: rs) (b :: bs) ↔
    r.contains b = true ∧ Suffix rs bs := by
  constructor
  · rintro ⟨_, rest, eq, h, hr⟩
    cases h with
    | cons hit tail =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨hit, _, rest, rfl, tail, hr⟩
  · rintro ⟨hit, bytes, rest, rfl, tail, hr⟩
    exact ⟨_ :: bytes, rest, rfl, .cons hit tail, hr⟩

private def tails (b : Byte) : List (List Span) :=
  (grammar.filter (fun row => row.1.contains b)).map Prod.snd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem lead_table : ∀ b : Byte, tails b = (lead b).toList.map State.slots := by decide

private theorem message_cons : Message (b :: bs) ↔ ∃ q, lead b = some q ∧ Suffix q.slots bs := by
  have choices (slots : List Span) :
      (∃ head, (head, slots) ∈ grammar ∧ head.contains b = true) ↔
      ∃ q, lead b = some q ∧ q.slots = slots := by
    have inTable : slots ∈ tails b ↔ ∃ head, (head, slots) ∈ grammar ∧ head.contains b = true := by
      simp [tails, List.mem_map, List.mem_filter, Prod.exists]
    rw [← inTable, lead_table]
    cases lead b <;> simp [eq_comm]
  constructor
  · intro h
    cases h with
    | scalar row hit m rest =>
      obtain ⟨q, found, rfl⟩ := (choices _).mp ⟨_, row, hit⟩
      exact ⟨q, found, _, _, rfl, m, rest⟩
  · rintro ⟨q, found, bytes, rest, rfl, m, text⟩
    obtain ⟨r, row, hit⟩ := (choices _).mpr ⟨q, found, rfl⟩
    exact .scalar row hit m text

private theorem follow_iff (p : State → Prop) :
    (∃ t, follow r q b = some t ∧ p t) ↔ r.contains b = true ∧ p q := by
  cases h : r.contains b <;> simp [follow, h]

theorem derivative (q : State) (b : Byte) (bs : List Byte) :
    Suffix q.slots (b :: bs) ↔ ∃ t, step q b = some t ∧ Suffix t.slots bs := by
  cases q with
  | ready => exact suffix_nil.trans message_cons
  | _ => simp only [step, follow_iff, State.slots, suffix_cons]

private theorem matches_length (h : Matches rs bs) : rs.length = bs.length := by
  induction h <;> simp_all

theorem required_bytes {q : State} (h : Suffix q.slots word) : q.slots.length ≤ word.length := by
  obtain ⟨bytes, rest, rfl, m, _⟩ := h
  simp [matches_length m]

/-- Exact grammatical completion on a byte stream of arbitrary length. -/
theorem grammar_iff (q : State) (word : List Byte) :
    Suffix q.slots word ↔ run q word = some .ready := by
  induction word generalizing q with
  | nil =>
    constructor
    · intro h
      have bound := required_bytes h
      cases q <;> first | rfl | contradiction | simp [State.slots] at bound
    · intro h
      have eq := Option.some.inj h
      subst q
      exact suffix_nil.mpr .nil
  | cons b bs ih =>
    rw [derivative, run, Option.bind_eq_some_iff]
    exact exists_congr fun t => and_congr_right fun _ => ih t

theorem run_append (q : State) (xs ys : List Byte) :
    run q (xs ++ ys) = (run q xs).bind (fun t => run t ys) := by
  induction xs generalizing q with
  | nil => rfl
  | cons b bs ih => simp [run, ih, Option.bind_assoc]

/-- At a frame boundary the input pieces are decoded data octets or already
    admitted Ping/Pong frames. Their separate control observations are erased. -/
inductive Piece where
  | data (bytes : List Byte)
  | ping | pong

def payload : List Piece → List Byte
  | [] => []
  | .data bytes :: rest => bytes ++ payload rest
  | .ping :: rest | .pong :: rest => payload rest

def receive (q : State) (room : Nat) : List Piece → Option (State × Nat)
  | [] => some (q, room)
  | .ping :: rest | .pong :: rest => receive q room rest
  | .data bytes :: rest =>
    if bytes.length ≤ room then (run q bytes).bind (fun t => receive t (room - bytes.length) rest)
    else none

theorem receive_exact (q : State) (room : Nat) (frames : List Piece) :
    receive q room frames = if (payload frames).length ≤ room then
      (run q (payload frames)).map (fun t => (t, room - (payload frames).length)) else none := by
  induction frames generalizing q room with
  | nil => simp [receive, payload, run]
  | cons p rest ih =>
    cases p with
    | ping | pong => exact ih q room
    | data bytes =>
      simp only [receive, payload, List.length_append, run_append]
      by_cases front : bytes.length ≤ room
      · rw [ite_eq_left front]
        by_cases fits : bytes.length + (payload rest).length ≤ room
        · have tail : (payload rest).length ≤ room - bytes.length := by omega
          cases h : run q bytes <;> simp [ih, fits, tail, Nat.sub_sub]
        · have tail : ¬(payload rest).length ≤ room - bytes.length := by omega
          cases h : run q bytes <;> simp [ih, fits, tail]
      · have total : ¬bytes.length + (payload rest).length ≤ room := by omega
        simp [front, total]

def Completes (q : State) (room : Nat) (word : List Byte) : Prop :=
  word.length ≤ room ∧ Suffix q.slots word

theorem fragmented (q : State) (room : Nat) (frames : List Piece) :
    (∃ left, receive q room frames = some (.ready, left)) ↔ Completes q room (payload frames) := by
  rw [receive_exact]
  unfold Completes
  rw [grammar_iff]
  split <;> rename_i test
  · cases run q (payload frames) <;> simp [test]
  · simp [test]

/-- The Go decoder's three unsigned byte fields, interpreted as naturals.
    Both range fields are overwritten on the first byte of a new scalar. -/
structure Registers where
  left : Nat
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

def State.registers (q : State) : Registers :=
  let first := q.slots.head?.getD trail
  ⟨q.slots.length, first.low.val, first.high.val⟩

def Registers.normalize (s : Registers) : Registers :=
  if s.left = 0 then State.ready.registers else s

def Feed (next : Registers → Byte → Option Registers) (s : Registers) :
    List Byte → Option Registers
  | [] => some s
  | b :: bs => (next s b).bind (fun t => Feed next t bs)

def Refines (next : Registers → Byte → Option Registers) : Prop :=
  ∀ q s b, s.normalize = q.registers →
    (next s b).map Registers.normalize = (step q b).map State.registers

theorem feed_refines (h : Refines next) (q : State) (s : Registers)
    (atCut : s.normalize = q.registers) (bs : List Byte) :
    (Feed next s bs).map Registers.normalize = (run q bs).map State.registers := by
  induction bs generalizing q s with
  | nil => exact congrArg some atCut
  | cons b bs ih =>
    have edge := h q s b atCut
    cases raw : next s b <;> cases model : step q b <;> simp_all [Feed, run]
    exact ih _ _ edge

private theorem normalize_ready (s : Registers) : s.normalize = State.ready.registers ↔ s.left = 0 := by
  unfold Registers.normalize
  split <;> rename_i h
  · simp [h]
  · constructor
    · intro eq
      exact (h (congrArg Registers.left eq)).elim
    · exact fun eq => (h eq).elim

theorem feed_completes (h : Refines next) (q : State) (s : Registers)
    (atCut : s.normalize = q.registers) (word : List Byte) :
    (∃ done, Feed next s word = some done ∧ done.left = 0) ↔ Suffix q.slots word := by
  rw [grammar_iff]
  have edge := feed_refines h q s atCut word
  have unique (t : State) : t.registers = State.ready.registers ↔ t = .ready := by cases t <;> decide
  have reaches := congrArg (· = some State.ready.registers) edge
  simpa [Option.map_eq_some_iff, normalize_ready, unique] using Iff.of_eq reaches

/-- Count one inspection each time the decoder enters its per-octet body.
    A rejecting octet is counted and ends the scan. -/
def inspections (next : S → Byte → Option S) (s : S) : List Byte → Nat
  | [] => 0
  | b :: bs => 1 + ((next s b).map (fun t => inspections next t bs)).getD 0

theorem inspection_cost (h : Refines next) (q : State) (s : Registers)
    (atCut : s.normalize = q.registers) (word : List Byte) :
    inspections next s word = inspections step q word := by
  induction word generalizing q s with
  | nil => rfl
  | cons b bs ih =>
    have edge := h q s b atCut
    cases raw : next s b <;> cases model : step q b <;> simp_all [inspections]
    exact ih _ _ edge

theorem successful_cost (d : run q word = some t) : inspections step q word = word.length := by
  induction word generalizing q with
  | nil => rfl
  | cons b bs ih =>
    cases edge : step q b <;> simp_all [run, inspections, Nat.add_comm]

end Koto.Protocol.WebSocket.Text
