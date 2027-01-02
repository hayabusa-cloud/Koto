import Proof.EndpointGo
import History
import Retirement
import Proof.RoleWorker

/-! Bind the source reader to the precise declarations used by a saved
    role recording. The renderer for a particular Go binding is separate. -/
namespace Koto.Role.Checked
open Recurring RoleTrace

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

-- Infer the resource names from the reader installed by the certificate.
-- A proof about the right slots but the wrong names would miss a swap.
private theorem bind_reader {names limit physical frame}
    (_reader : ∀ args, main args = Recording.replay witness code false recording spec
      names loans events limit physical args frame)
    (decoded : Text.read witness = some (names,spec)) :
    ∃ ns, Text.read witness = some (ns,spec) ∧
      ∃ l p f, ∀ args, main args = Recording.replay witness code false recording spec
        ns loans events l p args f :=
  ⟨names,decoded,limit,physical,frame,_reader⟩

theorem source_file : witness = (include_str "round.koto").toUTF8 := by rfl

theorem reader :
    ∃ ns, Text.read witness = some (ns,spec) ∧
      ∃ l p f, ∀ args, main args = Recording.replay witness code false recording spec
        ns loans events l p args f := by
  apply bind_reader
  · intro; rfl
  · decide +kernel

/-- Test a ceiling directly against the input bytes. An unreadable role
    admits no budget. -/
def admits (k : Nat) : Prop :=
  ∃ ns p, Text.read (include_str "round.koto").toUTF8 = some (ns,p) ∧ Recursive.budget p ≤ k

open Observation Recursive in
theorem source_budget {B : Type} (debts : Lifetime.Loans) (view : Sequence.Value → B) (k : Nat) :
    let ks := keys entries
    let x := entry spec ks
    let P := program spec ks
    (Distributed (fixed spec ks debts) x projection (Storage code) k ↔ admits k) ∧
    ((∃ (I : Source → Worker → Nat → Prop) (n : Nat),
        Ranked (machine spec ks debts) (Dispatch slots debts) I k ∧
        I x ((code,0),Execution.initial spec) n) ↔ admits k) ∧
    (Realizable (Inspection.observe (Kernel.Internal.machine P gate debts)
      (Kernel.Internal.probe P view)) x Source k ↔ admits k) := by
  obtain ⟨names,parsed,_⟩ := reader
  have decodes : admits k ↔ budget spec ≤ k := by
    unfold admits
    rw [← source_file,parsed]
    constructor
    · rintro ⟨_,_,eq,le⟩
      cases eq
      exact le
    · exact fun le => ⟨_,_,rfl,le⟩
  exact ⟨(budget_iff checked schema debts k).trans decodes.symm,
    (live_budget_iff checked schema debts k).trans decodes.symm,
    (worker_budget_iff (loans := debts) checked schema view k).trans decodes.symm⟩

theorem every_history (qs : List Poll) :
    ∃ ops next dst,
      (Text.read (include_str "round.koto").toUTF8).bind
        (fun (_,p) => run (source p) (.again p.start) qs) = some (ops,next) ∧
      run (Switch.poll (Switch.lower code)) 0 qs = some (ops,dst) ∧
      fits code entries dst next = true ∧ ops.length = qs.length := by
  obtain ⟨_,parsed,_⟩ := reader
  rw [← source_file]
  exact Switch.implements parsed checked qs

theorem every_order (es : List BranchExecution.Event) (same : Sites.Same events es) :
    Switch.Calls (Switch.lower code) 0 es pc (Execution.polls es).length ∧
    Installed.replay loans (Execution.initial spec) es = some finalHost ∧
    Recursive.Executes spec entries loans es finalHost := by
  obtain ⟨ctl,own⟩ := Sites.replay same code slots 0 loans (Execution.initial spec)
  exact ⟨Switch.exact_calls (ctl.symm.trans dispatch),own.symm.trans settlement,
    (Sites.every_order checked schema dispatch settlement es same).2.1⟩

/-- Keep the audit log named, but replay the owner's part of this execution
    using only an ordered marker for each committed release. -/
theorem unnamed :
    (Retirement.restore spec.owned ((Sites.receipts events).map Retirement.erase)).bind
      (Independent.run (Kernel.Sites.settle loans) (Execution.initial spec)) = some finalHost :=
  ((Retirement.exact checked schema).mp kernel_execution).2

#koto_audit unnamed
#koto_audit reader
#koto_audit source_budget
#koto_audit every_history
#koto_audit every_order

end Koto.Role.Checked
