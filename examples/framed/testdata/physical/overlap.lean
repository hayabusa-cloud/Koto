-- Appended to the generated table proof with the observed histories.
namespace Overlap
open Koto.Framed.Flow

-- Read the ranks from the certified exchanges and the addresses from
-- the compiled calls. The test supplies one loss report for each player.
def expected (peers : Lane × Lane) : List (Lane × Bool × Nat × Nat) :=
  let words := (plan.zip messages).filterMap fun (b,v) => match b,v with
    | .exchange 0 peer (.send ..) _,some w => some (peer,w)
    | _,_ => none
  let sends := Role0.nativeCalls.filterMap fun
    | .send p i => some (p,i)
    | _ => none
  match words,sends with
  | [(1,a),(2,b)],[(1,i),(2,j)] =>
    [(peers.1,false,i,a),(peers.1,true,i,a),(peers.2,false,j,b),(peers.2,true,j,b)]
  | _,_ => []

def checkTable (peers : Lane × Lane) (stopped : Address → Bool) (xs : Trace) : Bool :=
  peers.1.1 != peers.2.1 && !xs.isEmpty && stored xs == expected peers &&
  (xs.map Prod.fst).all (fun k => k.slot < Role0.provision.2.2.1) &&
  (stored xs).length == Role0.provision.2.2.2 && replay header stopped xs

theorem delivered : checkTable drainPeers (fun _ => false) drain := by decide +kernel
theorem stopped : checkTable cancelPeers (fun _ => true) cancel := by decide +kernel
theorem partialStop : checkTable mixedPeers (fun a => a.2 == 1) mixed := by decide +kernel

-- Only the original copy at index zero finished before shutdown.
theorem originalOnly :
    checkTable retryStopPeers (fun a => a != (false,0)) retryStop ∧
    checkTable retryStopPeers (fun a => a != (true,0)) retryStop = false ∧
    checkTable retryStopPeers (fun a => a.2 == 1) retryStop = false := by decide +kernel

-- Cancel the first original before submission but retain its successful
-- retry. Each record still balances in isolation.
def original := drain.findSome? fun (k,e) =>
  if e.address == some (false,0) then some k else none

def revived : Trace := drain.filterMap fun (k,e) =>
  if some k != original then some (k,e)
  else match e with
    | .submit .. | .target .. => none
    | .notice .. => some (k,.notice 0 true true)
    | _ => some (k,e)

theorem retryAfterStop :
    ((revived.map Prod.fst).eraseDups.all fun k =>
      Koto.Framed.Flow.run header .free (actions revived k) == some (.paid (some k == original))) ∧
    checkTable drainPeers (fun a => a == (false,0)) revived = false := by decide +kernel

-- A stopped head still on loan must outlive the queued retry. Move
-- the retry releases past the final targets without changing any record.
def delayed : Trace :=
  let tails := cancel.filterMap fun (k,e) => match e with
    | .stored true .. => some k
    | _ => none
  let (last,rest) := cancel.partition fun (k,e) => tails.contains k && e.drains
  rest ++ last

theorem releaseOrder :
    ((cancel.map Prod.fst).all fun k => actions delayed k == actions cancel k) ∧
    checkTable cancelPeers (fun _ => true) delayed = false := by decide +kernel

theorem reservations :
    Routing.check 4 drain drainClaims drainRoutes drainCut ∧
    Routing.check 4 cancel cancelClaims cancelRoutes cancelCut ∧
    Routing.check 4 mixed mixedClaims mixedRoutes mixedCut ∧
    Routing.check 4 retryStop retryStopClaims retryStopRoutes retryStopCut := by decide +kernel

-- Give the successor a different token while preserving the route count.
def changed : Routing.Cut := {cancelCut with
  later := cancelCut.later.modify 0 fun r => {r with token := r.token + 1}}

theorem handoff :
    cancelCut.prior.any (·.op == .send) ∧
    changed.later.length = cancelCut.prior.length ∧
    Routing.atHandoff cancelRoutes changed = false := by decide +kernel

-- Losing the receive completions changes neither the output trace nor
-- the reservation ledger. The connection still has outstanding work.
def missingReceives := cancelRoutes.filter fun m => match m.action with
  | .finish _ .recv => false
  | _ => true

theorem routeCoverage :
    Routing.agrees cancel cancelClaims missingReceives ∧
    Routing.valid missingReceives = false := by decide +kernel

-- Move one control return, retaining every charge, ticket and generation.
-- The stop is visible before the target, and the final release follows it.
def premature (cut : Nat) : List Change :=
  let i := cancelClaims.findIdx (fun c => !c.booked && c.purpose == .control)
  cancelClaims.modify i (fun c => {c with cursor := cut})

theorem connectionLifetime :
    let cut := cancel.findIdx (fun (_,e) => e.finish == 1)
    balanced 4 cancel (premature cut) ∧
    charged 4 cancel (premature cut) = false ∧
    balanced 4 cancel (premature (cut+1)) ∧
    charged 4 cancel (premature (cut+1)) = false := by decide +kernel

-- Each key still sees the right number, size and order of completions.
-- Only the shared token projection detects the overlapping loans.
def aliasTokens : Trace := drain.map fun (k,e) => (k,match e with
  | .submit _ off n => .submit 0 off n
  | .target _ n => .target 0 n
  | _ => e)

theorem localChecksInsufficient :
    ((aliasTokens.map Prod.fst).eraseDups.all fun k =>
      Koto.Framed.Flow.run header .free (actions aliasTokens k) == some (.paid false)) ∧
    routed aliasTokens = false := by decide +kernel

def sharedTicket : Trace := drain.map fun (k,e) => ({k with ticket := 0},e)

-- Each control ticket must account for two requests, even if the
-- provider's own counters balance after booking only one.
def undercharged := drainClaims.map fun s =>
  {s with used := {s.used with controlRequests := s.used.control}}

-- Move both ends of a reservation. Every counter and pool slot still
-- matches, but the second player loses its own reservation.
def reassigned (purpose : Purpose) (lane : Lane) := drainClaims.map fun c =>
  if c.purpose == purpose && c.ticket.lane == drainPeers.2 then
    {c with ticket := {c.ticket with lane}}
  else c

theorem ownership :
    charged 4 drain (reassigned .input drainPeers.1) = false ∧
    charged 4 drain (reassigned .control drainPeers.1) = false ∧
    charged 4 drain (reassigned .control (drainPeers.2.1,drainPeers.2.2 + 1)) = false ∧
    charged 4 drain (reassigned .assembly drainPeers.1) = (header == 0) := by decide +kernel

-- Shift the observations by one event, preserving all amounts and order.
def early := drainClaims.map fun c => {c with cursor := c.cursor - 1}

def endsOnly := (drainClaims.filter (·.used.receipts == 4)).take 1 ++ drainClaims.getLast?.toList

def wrongBank : Trace := drain.map fun (k,e) => (k,match e with
  | .stored _ i v => .stored false i v
  | _ => e)

theorem reject :
    checkTable drainPeers.swap (fun _ => false) drain = false ∧
    checkTable drainPeers (fun _ => false) wrongBank = false ∧
    checkTable drainPeers (fun _ => false) sharedTicket = false ∧
    checkTable drainPeers (fun _ => false) aliasTokens = false ∧
    charged 4 drain undercharged = false ∧
    charged 4 drain early = false ∧
    charged 4 drain endsOnly = false ∧
    charged 4 sharedTicket drainClaims = false ∧
    checkTable cancelPeers (fun _ => false) cancel = false ∧
    checkTable mixedPeers (fun a => a.2 == 0) mixed = false := by decide +kernel

open Koto.Framed.Ticket (SafeCuts every_cut)

private theorem tableCuts {peers failed xs} (ok : checkTable peers failed xs) :
    SafeCuts header xs :=
  every_cut (Bool.and_eq_true_iff.mp ok).2

theorem ticketCuts :
    SafeCuts header drain ∧ SafeCuts header cancel ∧
      SafeCuts header mixed ∧ SafeCuts header retryStop :=
  ⟨tableCuts delivered,tableCuts stopped,tableCuts partialStop,tableCuts originalOnly.1⟩

#print axioms ticketCuts
#print axioms delivered
#print axioms stopped
#print axioms partialStop
#print axioms originalOnly
#print axioms retryAfterStop
#print axioms releaseOrder
#print axioms reservations
#print axioms handoff
#print axioms routeCoverage
#print axioms connectionLifetime
#print axioms ownership
#print axioms localChecksInsufficient
#print axioms reject
end Overlap
