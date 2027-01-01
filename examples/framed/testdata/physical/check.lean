-- Appended after the generated player companion and the observed traces.
-- The word is computed by the checked source. The deployment chooses the
-- wire header but has no independent choice of rank or output address.
namespace Movement
open Koto.Framed.Flow

def expected : List (Nat × Nat) :=
  match Role0.endpoint.code, Role0.nativeCalls with
  | .acquire r :: .send _ _ (some s) v :: .delegate u :: _,
    .create i :: .sendFrom p j k :: .give q m n :: _ =>
    if r == s && s == u && i == k && k == n && p == q then [(j,v.eval []),(m,v.eval [])]
    else []
  | _, _ => []

theorem delivered : check header expected false transfer := by decide +kernel
theorem cancelled : check header (expected.take 1) true stop := by decide +kernel

theorem reservations :
    Routing.check 1 transfer transferClaims transferRoutes transferCut ∧
    Routing.check 1 stop stopClaims stopRoutes stopCut ∧
    Routing.check 1 lateStop lateStopClaims lateStopRoutes lateStopCut := by decide +kernel

-- Removing the earlier stop would make the four-byte completion a success.
def unannounced := lateStop.filter fun (_,e) => match e with
  | .notice _ _ false => false
  | _ => true

theorem lateProgress :
    check header (expected.take 1) true lateStop ∧
    (lateStop.map Prod.snd).filterMap (fun
      | .notice n failed released => some (n,failed,released)
      | _ => none) = [(0,true,false),(4,true,true)] ∧
    check header (expected.take 1) false lateStop = false ∧
    check header (expected.take 1) true unannounced = false := by decide +kernel

-- Insert a completion and reissue the same slice before each real target.
def reissue (result : Int) : Trace := transfer.flatMap fun (k,e) => match e with
  | .submit t .. => [(k,e),(k,.target t result),(k,e)]
  | _ => [(k,e)]

-- Without an earlier stop, a terminal payload result accounts for
-- both the failure and the release. The header may already be written.
def failedPayload (result : Int) : Trace := unannounced.map fun (k,e) => (k,match e with
  | .target t 4 => .target t result
  | .notice .. => .notice 0 true true
  | _ => e)

-- Linux reports -11 for EAGAIN and -32 for EPIPE.
theorem retryBoundary :
    check header expected false (reissue (-11)) ∧
    check header expected false (reissue 0) = false ∧
    check header expected false (reissue (-32)) = false ∧
    check header (expected.take 1) true (failedPayload 0) ∧
    check header (expected.take 1) true (failedPayload (-32)) := by decide +kernel

-- These mutations leave the observed logical answer unchanged.
def missing := transfer.filter fun (_,e) => match e with
  | .target .. => false
  | _ => true

def wrongToken : Trace := transfer.map fun (k,e) => (k,match e with
  | .target t n => Event.target (t+1) n
  | _ => e)

def stale := transfer.map fun (k,e) => ({k with generation := 1},e)

theorem reject :
    check header expected false missing = false ∧
    check header expected false wrongToken = false ∧
    check header expected false stale = false ∧
    check header expected false (transfer ++ transfer) = false ∧
    charged 2 transfer transferClaims = false ∧
    check header (expected.take 1) false stop = false := by decide +kernel

open Koto.Framed.Ticket (SafeCuts player)

theorem ticketCuts :
    SafeCuts header transfer ∧ SafeCuts header stop ∧ SafeCuts header lateStop :=
  ⟨player delivered,player cancelled,player lateProgress.1⟩

#print axioms ticketCuts
#print axioms delivered
#print axioms cancelled
#print axioms reservations
#print axioms lateProgress
#print axioms retryBoundary
#print axioms reject
end Movement
