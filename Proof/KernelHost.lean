import Proof.KernelReduction
import Proof.StagedExecution

/-! An interpretation of the same host while the endpoint is still
    evaluating. The program counter and the session are absent from the
    host. Both polled actions and asynchronous events use Installed.observe. -/
namespace Koto.Kernel
open Sequence (State Action Resource)
open Installed (Host observe view Partition fits Slots)
variable {slots : Slots} {loans : Lifetime.Loans} {initial : List Resource}
  {s t : State} {h j : Host} {a : Action}

/-- Ownership includes each still-live physical loan. -/
structure Physical (slots : Slots) (loans : Lifetime.Loans) (initial : List Resource)
    (s : State) (h : Host) : Prop where
  wf : s.WF
  schema : fits slots s.owned
  held : h.held = s.owned
  owned : ∀ q ∈ h.ledger.live, ∀ r ∈ loans q, r ∈ s.owned
  partition : Partition initial h
  safe : Lifetime.Safe loans h.ledger
  valid : Lifetime.WellFormed h.ledger

theorem Physical.start (wf : s.WF) (fits : Installed.fits slots s.owned) :
    Physical slots loans s.owned s ⟨s.owned,{}⟩ :=
  ⟨wf,fits,rfl,by simp,Partition.start _,Lifetime.initial_safe _,Lifetime.initial_wellFormed⟩

private theorem after {p q : Branch.Program} {l u : Lifetime.State}
    (ok : Physical slots loans initial s ⟨s.owned,l⟩) (wf : t.WF)
    (move : BranchExecution.Step loans ⟨⟨p,s⟩,l⟩ e ⟨⟨q,t⟩,u⟩) :
    Physical slots loans initial t ⟨t.owned,u⟩ :=
  ⟨wf,Installed.schema_step move ok.schema,rfl,move.preserves_owned ok.owned,
    Partition.after ok.partition ok.wf move,move.lifetime_run.preserves_safe ok.safe,
    move.lifetime_run.preserves_wellFormed ok.valid⟩

theorem Physical.host (ok : Physical slots loans initial s h)
    (obs : observe loans h (.host e) = some j) : Physical slots loans initial s j := by
  rcases h with ⟨rs,l⟩
  have eq : rs = s.owned := ok.held
  subst rs
  simp only [observe] at obs
  split at obs
  · rename_i allow
    cases step : Lifetime.advance loans l e with
    | none => simp [step] at obs
    | some u =>
      have can : Execution.HostAllowed loans s e := by cases e <;> exact allow
      have move : BranchExecution.Step loans ⟨⟨.pure .unit,s⟩,l⟩ (.host e)
          ⟨⟨.pure .unit,s⟩,u⟩ := .host can (Lifetime.advance_iff.mp step)
      simp [step] at obs
      subst j
      exact after ok ok.wf move
  · contradiction

theorem Physical.commit (ok : Physical slots loans initial s h) (act : a.Valid s t)
    (obs : observe loans h (.poll a ⟨⟨n,.ok⟩,b⟩) = some j) :
    Physical slots loans initial t j := by
  rcases h with ⟨rs,l⟩
  have eq : rs = s.owned := ok.held
  subst rs
  cases flow : Execution.retire loans a l with
  | none => simp [observe,flow] at obs
  | some u =>
    have move : BranchExecution.Step loans ⟨⟨.seq a (.pure .unit),s⟩,l⟩
        (.poll a ⟨⟨n,.ok⟩,b⟩) ⟨⟨.pure .unit,t⟩,u⟩ :=
      .commit act (Execution.retire_iff.mp flow)
    cases Option.some.inj ((Installed.projects move).symm.trans obs)
    exact after ok (act.preserves_wf ok.wf) move

theorem Physical.permitted (ok : Physical slots loans initial s h) (act : a.Valid s t)
    (r : Branch.Reply) :
    (observe loans h (.poll a r)).isSome ↔ Installed.Permitted loans h.ledger a r := by
  rcases h with ⟨rs,l⟩
  have eq : rs = s.owned := ok.held
  subst rs
  exact Installed.permission (s := ⟨⟨.pure .unit,s⟩,l⟩) ok.partition act

end Koto.Kernel
