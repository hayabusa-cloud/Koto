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

theorem lateProgress :
    check header (expected.take 1) true lateStop ∧
    (lateStop.map Prod.snd).filterMap (fun
      | .notice n failed released => some (n,failed,released)
      | _ => none) = [(0,true,false),(4,true,true)] ∧
    check header (expected.take 1) false lateStop = false := by decide +kernel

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
    check header (expected.take 1) false stop = false := by decide +kernel

#print axioms delivered
#print axioms cancelled
#print axioms lateProgress
#print axioms reject
end Movement
