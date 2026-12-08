import Proof.BranchExecution
import Proof.EndpointTarget
import Proof.Surface

/-! In-place replacement between two finite layouts. An address represents a
    unique source continuation even when multiple paths converge there. The
    caller keeps its source state, correlated host ledger and complete replies. -/
namespace Koto.EndpointReplacement

open Branch (Code Program Represents MachineRun Reply)

theorem unique_residual (a : Represents code pc p) (b : Represents code pc q) : p = q := by
  induction a generalizing q with
  | pure fetch =>
    cases b <;> simp_all
  | seq fetch _ ih =>
    cases b <;> simp_all
    exact ih (by assumption)
  | receive fetch _ _ left right =>
    cases b <;> simp_all
    exact ⟨left (by assumption),right (by assumption)⟩

theorem same_offer (a : Represents old pc p) (b : Represents new dst p) :
    ((EndpointTarget.table old)[pc]?).map EndpointTarget.Row.offer =
      ((EndpointTarget.table new)[dst]?).map EndpointTarget.Row.offer := by
  cases a <;> cases b <;> simp_all [EndpointTarget.fetch, EndpointTarget.row]

/-- Per-prefix correspondence. The future successor addresses may differ. -/
theorem transport (a : Represents old pc p) (b : Represents new dst p)
    (run : MachineRun old ⟨pc,s⟩ replies ⟨last,after⟩) :
    ∃ dest rest, MachineRun new ⟨dst,s⟩ replies ⟨dest,after⟩ ∧
      Represents old last rest ∧ Represents new dest rest := by
  obtain ⟨rest,source,oldRest⟩ := run.source_run a
  obtain ⟨dest,target,newRest⟩ := source.machine_run b
  exact ⟨dest,rest,target,oldRest,newRest⟩

/-- An old prefix followed by a revised suffix is an execution of the original
    surface program, including its bindings and every noncommitting reply. -/
theorem switched_source (specialized : Surface.specialize source env = some original)
    (entry : Represents old entryPC original) (atOld : Represents old pc pending)
    (atNew : Represents new dst pending)
    (pre : MachineRun old ⟨entryPC,initial⟩ history ⟨pc,state⟩)
    (post : MachineRun new ⟨dst,state⟩ future last) :
    ∃ q env' rest, Surface.Run ⟨source,env,initial⟩ (history ++ future) ⟨q,env',last.state⟩ ∧
      Surface.Specializes q env' rest ∧ Represents new last.position rest := by
  obtain ⟨middle, first, located⟩ := pre.source_run entry
  have same : middle = pending := unique_residual located atOld
  subst middle
  obtain ⟨rest, suffix, remaining⟩ := post.source_run atNew
  obtain ⟨q, env', whole, related⟩ :=
    Surface.Specializes.source_run (first.append suffix) (Surface.specialize_sound specialized)
  exact ⟨q, env', rest, whole, related, remaining⟩

def Returns (code : Code) (pc : Nat) (s : Sequence.State) (replies : List Reply)
    (v : Sequence.Value) (after : Sequence.State) : Prop :=
  ∃ last, MachineRun code ⟨pc,s⟩ replies ⟨last,after⟩ ∧ code[last]? = some (.ret v)

private theorem move_return (a : Represents old pc p) (b : Represents new dst p)
    (h : Returns old pc s replies v after) : Returns new dst s replies v after := by
  obtain ⟨last,run,ret⟩ := h
  obtain ⟨dest,newRun,done⟩ := (run.return_run a ret).machine_run b
  cases done with
  | pure fetched => exact ⟨dest,newRun,fetched⟩

theorem returns_iff (a : Represents old pc p) (b : Represents new dst p) :
    Returns old pc s replies v after ↔ Returns new dst s replies v after :=
  ⟨move_return a b,move_return b a⟩

theorem coupled (a : Represents old pc p) (b : Represents new dst p)
    (run : BranchExecution.Run loans ⟨⟨p,s⟩,ledger⟩ events last) :
    ∃ i j,
      MachineRun old ⟨pc,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨i,last.source.state⟩ ∧
      MachineRun new ⟨dst,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨j,last.source.state⟩ ∧
      Represents old i last.source.program ∧ Represents new j last.source.program ∧
      Lifetime.Run loans ledger (events.flatMap BranchExecution.Event.lifetimes) last.lifetime := by
  obtain ⟨i,oldRun,oldRest⟩ := run.source_run.machine_run a
  obtain ⟨j,newRun,newRest⟩ := run.source_run.machine_run b
  exact ⟨i,j,oldRun,newRun,oldRest,newRest,run.lifetime_run⟩

end Koto.EndpointReplacement
