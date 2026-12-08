import Proof.Issuer
import Proof.AdmissionEvidence

/-! Check a reported physical admission against the issuer's *delivered*
permissions. Delivery carries no observer receipt. Gate reports and releases
keep the existing admission protocol and the same lifetime event word. -/
namespace Koto.Issuer
open Lifetime (Key)
open Sequence (Resource)
open LoanAuthority (Net Kind Op)

inductive Action where
  | deliver (site : Nat) (key : Key)
  | refused (key : Key)
  | install
  | step (op : Op)

def Action.protocol : Action → List Op
  | .deliver .. | .refused .. | .install => []
  | .step op => [op]

structure Host where
  net : Net := {}
  inbox : List (Nat × Key) := []
  revised : Bool := false

def Host.delivered (s : Host) (q : Key) : Grants := fun i => s.inbox.contains (i,q)

abbrev Dispatch := Key → Option Code

structure Sources where
  original : Dispatch
  replacement : Option Dispatch := none

def Sources.active (src : Sources) (s : Host) : Dispatch :=
  if s.revised then src.replacement.getD src.original else src.original

def checks (dispatch : Dispatch) (kind : Kind) (s : Host) : Op → Bool
  | .physical (.admit q) =>
    match dispatch q with
    | none => false
    | some c => c.eval (s.delivered q) == (if (kind q).isSome then .borrow else .separate)
  | .site .. | .withdraw .. | .learn .. => true
  | .physical (.result _) | .physical (.cancel _) | .physical (.cqe _ _) | .physical (.release _) => true

def applyAction (f : Resource) (k : Kind) (rs : List LoanAuthority.Route) (src : Sources)
    (s : Host) : Action → Option Host
  | .deliver i q =>
    if q ∈ (s.net.gates i).pins then some {s with inbox := (i,q) :: s.inbox} else none
  | .refused q =>
    if (src.active s q).any (fun c => c.eval (s.delivered q) == .refuse) then some s else none
  | .install =>
    if !s.revised && src.replacement.isSome then some {s with revised := true} else none
  | .step op =>
    if checks (src.active s) k s op then
      (LoanAuthority.advance f k rs s.net op).map fun net => {s with net}
    else none

def execute (f : Resource) (k : Kind) (rs : List LoanAuthority.Route) (src : Sources) :
    Host → List Action → Option Host
  | s, [] => some s
  | s, head :: tail => (applyAction f k rs src s head).bind fun t => execute f k rs src t tail

theorem admitted {f k rs src s t q}
    (runs : applyAction f k rs src s (.step (.physical (.admit q))) = some t) :
    ∃ c, src.active s q = some c ∧ c.eval (s.delivered q) = (if (k q).isSome then .borrow else .separate) := by
  simp only [applyAction] at runs
  split at runs
  · rename_i yes
    cases h : src.active s q <;> simp_all [checks]
  · contradiction

theorem refused_exact {f k rs src s q} :
    applyAction f k rs src s (.refused q) = some s ↔
      ∃ c, src.active s q = some c ∧ c.eval (s.delivered q) = .refuse := by
  cases h : src.active s q with
  | none => simp [applyAction,h]
  | some c => cases r : c.eval (s.delivered q) <;> simp [applyAction,h,r]

theorem projection {f k rs dispatch s t} {actions : List Action}
    (runs : execute f k rs dispatch s actions = some t) :
    LoanAuthority.run f k rs s.net (actions.flatMap Action.protocol) = some t.net := by
  induction actions generalizing s with
  | nil => cases runs; rfl
  | cons a tail ih =>
    obtain ⟨m,step,rest⟩ := Option.bind_eq_some_iff.mp runs
    have projected := ih rest
    cases a with
    | deliver i q | refused q | install =>
      simp only [applyAction] at step
      split at step <;> cases step
      exact projected
    | step op =>
      simp only [applyAction] at step
      split at step
      · obtain ⟨net,h,rfl⟩ := Option.map_eq_some_iff.mp step
        simpa [Action.protocol,LoanAuthority.run,h] using projected
      · contradiction

theorem physical_run {f k rs dispatch t} {actions : List Action}
    (runs : execute f k rs dispatch {} actions = some t) :
    Lifetime.Run (LoanAuthority.focusLoans f k) {}
      ((actions.flatMap Action.protocol).flatMap Op.physicalEvents) t.net.ledger :=
  (LoanAuthority.run_sound (LoanAuthority.initial ..) (projection runs)).2

end Koto.Issuer
