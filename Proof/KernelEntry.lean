import Proof.KernelExecute
import Proof.KernelPolicy
import Proof.KernelBounds

/-! Evaluate a resource-bearing input before entering the open program.
    Its readout is unrestricted. Its authority passes separately to the
    host. The caller retains the disjoint frame throughout. -/
namespace Koto.Kernel
open StagedExecution (Contract Supplies Evaluates)
open Sequence (Resource)
open Installed (Slots Host)
variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop} {c : Contract}
  {readout : RunnerBoundary.Term → V} {start : Clock W} {Z : Port V}

def Argument (c : Contract) (readout : RunnerBoundary.Term → V) : SortOf V :=
  fun x => ∃ v, RunnerBoundary.Value v ∧ Supplies c v ∧ readout v = x

theorem input (sup : Supplies c e) (eval : Evaluates e v) :
    Supplies c v ∧ RunnerBoundary.Value v := by
  induction eval with
  | value val => exact ⟨sup,val⟩
  | step step _ ih =>
    exact ih ⟨sup.1.preservation step,(step.keeps sup.1.2.exact.1).symm.trans sup.2⟩

def enter (body : Term V) (readout : RunnerBoundary.Term → V)
    (v : RunnerBoundary.Term) (start : Clock W) : Node V W :=
  ⟨.active (body.sub (single (readout v))),start,⟨RunnerBoundary.owners v,{}⟩⟩

theorem entry (sup : Supplies c e) (eval : Evaluates e v)
    (world : ambient start.world) (fits : Installed.fits slots c.input.owned)
    (body : Typed I [Argument c readout] Z.effects c.input p Z.result Z.finish) :
    Safe I ambient slots loans c.input.owned Z (enter p readout v start) := by
  obtain ⟨supply,value⟩ := input sup eval
  have wf : c.input.WF := (List.nodup_append.mp sup.1.1).1
  unfold enter
  rw [supply.2]
  exact ⟨world,c.input,Physical.start wf fits,body.beta ⟨v,value,supply,rfl⟩⟩

def Custody (c : Contract) (loans : Lifetime.Loans) (h : Host) :=
  (h.held ++ h.ledger.retired ++ c.frame).Nodup ∧
  (∀ r, r ∈ c.input.owned ↔ r ∈ h.held ++ h.ledger.retired) ∧
  (∀ k ∈ h.ledger.live, ∀ r ∈ loans k, r ∈ h.held)

theorem custody (sup : Supplies c e) (safe : Safe I ambient slots loans c.input.owned Z m) :
    Custody c loans m.host := by
  obtain ⟨_,s,phys,_⟩ := safe
  have held : m.host.held.Nodup := phys.held.symm ▸ phys.wf
  have inventory : ∀ r, r ∈ c.input.owned ↔ r ∈ m.host.held ++ m.host.ledger.retired :=
    fun r => (phys.partition.1 r).trans List.mem_append.symm
  refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨held,phys.valid.2.2.2,?_⟩,(List.nodup_append.mp sup.1.1).2.1,?_⟩,inventory,?_⟩
  · rintro x hx _ hy rfl
    exact phys.partition.2 x hx hy
  · rintro x hx _ hy rfl
    exact (List.nodup_append.mp sup.1.1).2.2 _ ((inventory x).mpr hx) _ hy rfl
  · rw [phys.held]
    exact phys.owned

/-- Quantify over an actual result of the executable interpreter.
    The program, its input and the static interface are checked once. -/
theorem executable_soundness (checked : Checked I P) (gate : g.Valid I ambient)
    (sup : Supplies c e) (eval : Evaluates e v)
    (world : ambient start.world) (fits : Installed.fits slots c.input.owned)
    (body : Typed I [Argument c readout] Z.effects c.input p Z.result Z.finish)
    (ran : execute P g loans (enter p readout v start) ls = some m) :
    Safe I ambient slots loans c.input.owned Z m ∧ Frontier P g loans Z m ∧
    Custody c loans m.host ∧
    Installed.replay loans ⟨c.input.owned,{}⟩ (ls.flatMap Label.events) = some m.host ∧
    m.time.generation = start.generation + (ls.map Label.spent).sum ∧
    m.time.credit + (ls.map Label.spent).sum = start.credit := by
  have ok := entry (Z := Z) (loans := loans) sup eval world fits body
  have trace := (execute_iff checked gate ok).mp ran
  have safe := trace.preserves checked gate ok
  obtain ⟨gen,budget,replay⟩ := trace.account
  have owners := (input sup eval).1.2
  exact ⟨safe,safe.frontier,custody sup safe,by simpa only [enter,owners] using replay,gen,budget⟩

/-- After a cut in that same execution the installed table may replace
    its layout repeatedly. Recover an executable source schedule with
    the same host, result code and permissions, including the frame. -/
theorem installed_execution {Op : Type} {Answer : Op → Type} {X : Type}
    {plan : StagedExecution.Body Op Answer X} {κ : Codec V}
    (checked : Checked I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (sup : Supplies c e) (eval : Evaluates e v)
    (world : ambient start.world) (fits : Installed.fits slots c.input.owned)
    (body : Typed I [Argument c readout] d c.input p (κ.port d c.output).result c.output.state)
    (pre : execute P g loans (enter p readout v start) before =
      some ⟨.active (expand κ b),t,h⟩)
    (image : Branch.matchCode graph pc b = true)
    (runtime : StagedExecution.Run plan slots loans (.running graph pc h) events
      (.running fresh dst j)) :
    ∃ rest ls, execute P g loans (enter p readout v start) (before ++ ls) =
        some ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = events ∧ Custody c loans j ∧
      StagedExecution.Live slots loans c fresh dst j rest ∧
      ∃ original, Installed.dispatch (EndpointTarget.table graph) pc
        (events.flatMap BranchExecution.Event.replies) =
        some (original,(events.flatMap BranchExecution.Event.replies).length) ∧
        Branch.Represents graph original rest.source.program := by
  have ok := entry (Z := κ.port d c.output) (loans := loans) sup eval world fits body
  have first := (execute_iff checked gate ok).mp pre
  obtain ⟨rest,ls,post,io,_,live,_,cost⟩ :=
    refinement (c := c) (d := d) (g := g) agree (first.preserves checked gate ok) image runtime
  have trace := first.append post
  exact ⟨rest,ls,(execute_iff checked gate ok).mpr trace,io,
    custody sup (trace.preserves checked gate ok),live,cost⟩

end Koto.Kernel
