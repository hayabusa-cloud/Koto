-- Each observation comes from the reservation pool. The output record
-- trace independently supplies the expected ticket, connection and order.
open Koto.Port.Native.Policy (Budget budget charge)
open Koto.Framed.Flow (Lane)

inductive Purpose where
  | input | control | assembly | output
  deriving DecidableEq

structure Ticket where
  lane : Lane
  slot : Nat
  generation : Nat
  deriving DecidableEq

structure Change where
  cursor : Nat
  booked : Bool
  purpose : Purpose
  ticket : Ticket
  used : Budget

private structure Ledger where
  cursor : Nat := 0
  live : List (Ticket × Purpose) := []
  generation : Nat → Nat := fun _ => 0
  prepared : Nat → Nat := fun _ => 0
  peak : Nat := 0

-- Framed.prepare books input, then control. Both must belong to the
-- connection borrowing storage. Settlement may return them before the
-- caller returns a receipt, so check these prerequisites only on booking.
private def Ledger.canBook (s : Ledger) (lane : Lane) (purpose : Purpose) : Bool :=
  let here := s.live.filter (·.1.lane.1 == lane.1)
  let held := here.map Prod.snd
  let fresh := s.prepared lane.1 < lane.2
  let ready := held.contains .input && held.contains .control
  here.all (·.1.lane == lane) && match purpose with
    | .input => fresh && held.isEmpty
    | .control => fresh && held == [.input]
    | .assembly => ready && !held.contains .assembly
    | .output => ready && held.count .output < Role0.provision.2.2.1

private def Ledger.apply (s : Ledger) (c : Change) : Option Ledger := do
  let framed := header == 1
  let residents := Role0.provision.1.length
  let limit := budget framed residents Role0.provision.2.2.2
  let t := c.ticket
  guard (s.cursor ≤ c.cursor && t.lane.1 < residents && t.lane.2 != 0)
  -- The provider assigns the first slots to the control pool.
  guard (t.slot < limit.control + limit.ordinary && (t.slot < limit.control) == (c.purpose == .control))
  let entry := (t,c.purpose)
  let live ← if c.booked then do
    guard (s.generation t.slot < t.generation && !s.live.any (·.1.slot == t.slot))
    guard (s.canBook t.lane c.purpose)
    pure (entry :: s.live)
  else do
    guard (s.live.contains entry)
    pure (s.live.erase entry)
  let kinds := live.map Prod.snd
  let inputs := kinds.count .input
  let controls := kinds.count .control
  let messages := kinds.count .assembly
  let copies := kinds.count .output
  guard (inputs ≤ residents && controls ≤ residents && messages ≤ limit.waiters && copies ≤ limit.receipts)
  guard (c.used == charge framed inputs controls messages copies)
  return { cursor := c.cursor, live, peak := max s.peak copies
           prepared := fun i => if c.booked && c.purpose == .control && i == t.lane.1
             then t.lane.2 else s.prepared i
           generation := fun i => if i == t.slot then t.generation else s.generation i }

-- The pool books the ticket just before the borrow and returns it just
-- after the debit. A return and the next booking can share a cursor.
def charged (peak : Nat) (xs : Trace) (changes : List Change) : Bool :=
  let actual := (changes.filter (·.purpose == .output)).map fun c => (c.cursor,c.booked,c.ticket)
  let expected := xs.zipIdx.filterMap fun ((k,e),i) =>
    let ticket : Ticket := ⟨k.lane,k.ticket,k.incarnation⟩
    match e with
    | .borrow => some (i,true,ticket)
    | .debit => some (i+1,false,ticket)
    | _ => none
  actual == expected && (changes.foldlM Ledger.apply {}).any fun s =>
    s.cursor ≤ xs.length && s.live.isEmpty && s.peak == peak
