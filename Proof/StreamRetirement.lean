import Proof.Lifetime

/-! Each copied extended CQE belongs to one request. The observable calls
    include route publication, removal and entry to the context-retirement
    primitive. A separate control request has its own key in the ledger. -/
namespace Koto.StreamRetirement

open Lifetime

inductive Kind where
  | stream | control

inductive Call where
  | publish | removeRoute | retireContext
  deriving DecidableEq, Repr

/-- Linux IORING_CQE_F_MORE occupies bit 1. -/
def more (flags : BitVec 32) : Bool := flags.getLsbD 1

theorem masked_more (flags : BitVec 32) : (flags &&& 2 != 0) = more flags := by
  change (flags &&& BitVec.twoPow 32 1 != 0) = flags.getLsbD 1
  rw [BitVec.and_twoPow]
  cases flags.getLsbD 1 <;> rfl

def calls : Kind → Bool → Bool → List Call
  | .stream, found, continues =>
    (if found then [.publish] else []) ++
      (if continues then [] else [.removeRoute, .retireContext])
  | .control, _, continues => if continues then [] else [.retireContext]

/-- Operands passed to the publication, route removal and retirement
    primitives. The CQE's token identifies the context passed to retirement. -/
inductive Invocation where
  | publish (route : Key)
  | removeRoute (token : Nat)
  | retireContext (token : Nat)
  deriving DecidableEq, Repr

def Invocation.action : Invocation → Call
  | .publish _ => .publish
  | .removeRoute _ => .removeRoute
  | .retireContext _ => .retireContext

def invocations (key : Key) : Kind → Bool → Bool → List Invocation
  | .stream, found, continues =>
    (if found then [.publish key] else []) ++
      (if continues then [] else [.removeRoute key.token, .retireContext key.token])
  | .control, _, continues => if continues then [] else [.retireContext key.token]

theorem actions_of_invocations (q : Key) (k : Kind) (found continues : Bool) :
    (invocations q k found continues).map Invocation.action = calls k found continues := by
  cases k <;> cases found <;> cases continues <;> rfl

/-- Matching the terminal CQE discharges this request's loan in the model.
    Remaining borrowers and the implementation of retirement are separate. -/
def account (q : Key) (s : State) : List Call → State
  | [] => s
  | .retireContext :: rest => account q (s.complete q false) rest
  | _ :: rest => account q s rest

theorem retirement_count (k : Kind) (found continues : Bool) :
    (calls k found continues).count .retireContext = (if continues then 0 else 1) := by
  cases k <;> cases found <;> cases continues <;> decide

theorem account_calls (q : Key) (s : State) (k : Kind) (found continues : Bool) :
    account q s (calls k found continues) = s.complete q continues := by
  cases k <;> cases found <;> cases continues <;> rfl

theorem step (loans : Loans) (live : q ∈ s.live) (k : Kind) (found : Bool) (flags : BitVec 32) :
    Step loans s (.cqe q (more flags)) (account q s (calls k found (more flags))) := by
  rw [account_calls]
  exact .cqe live

theorem control_keeps_target (loans : Loans) {control target : Key} (live : control ∈ s.live)
    (different : control ≠ target) (pending : target ∈ s.live) (flags : BitVec 32) :
    target ∈ (account control s (calls .control false (more flags))).live :=
  other_completion_keeps_target different (step loans live .control false flags) pending

theorem intermediate_blocks_release (loans : Loans) (live : q ∈ s.live) (loan : r ∈ loans q)
    (k : Kind) (found : Bool) (flags : BitVec 32) (continues : more flags = true) :
    ¬ Step loans (account q s (calls k found (more flags))) (.release r) next := by
  rw [account_calls, continues]
  exact live_loan_blocks_release live loan

end Koto.StreamRetirement
