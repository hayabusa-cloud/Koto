import Proof.EndpointReceipt
import Proof.EndpointGo
import Proof.KernelSchedule
import Proof.GraphAdmission
import Proof.RoleKernel

/-! A checked endpoint determines its own interpreter entry. The finite
    and recurring programs share exactly the same observation: the polls
    and owner events in order, with the full resulting host state. -/
namespace Koto.EndpointExecution
open Sequence (Value)
open Role.Recursive (gate keys)
open EndpointTarget (table)

structure Entry where
  names : List String
  boolean : Bool
  program : Kernel.Program Value
  start : Kernel.Node Value Unit

def codec : Kernel.Codec Value := ⟨id,fun _ _ h => h,(· == .bool true)⟩

-- The flat term invokes no function, opaque operation or handler.
private def flat : Kernel.Program Value where
  code _ := .ret (.lit .unit)
  handler _ := ⟨.ret (.var 0),fun _ => none⟩
  pureValue _ := .unit
  reply a b := if a = .recv .bool then .bool b else .unit

theorem agreement : codec.agrees flat := by intro b; cases b <;> rfl

def finiteEntry (s : FiniteText.Source) (out : Sequence.Result) : Entry :=
  ⟨s.names,out.type == .bool,flat,
    ⟨.active (Kernel.expand codec (GraphAdmission.closed s.program)),⟨(),0,0⟩,⟨s.initial.owned,{}⟩⟩⟩

def recurringEntry (d : Role.Text.Document) (es : Role.Entries) : Entry :=
  ⟨d.names,false,Role.Recursive.program d.spec (keys es),Role.Recursive.entry d.spec (keys es)⟩

/-- A code layout can be chosen independently. Its entry must represent
    the elaboration of this input, including the supplied control hints. -/
inductive Checked (bytes : ByteArray) (g : Branch.Code) : Entry → Prop where
  | finite : FiniteText.derive bytes host holes = some (s,out) →
      Branch.matchCode g 0 (GraphAdmission.closed s.program) = true → Checked bytes g (finiteEntry s out)
  | recurring : Role.Text.derive bytes host rs g es = some d → Checked bytes g (recurringEntry d es)

theorem Checked.branch (input : FiniteText.derive bytes host holes = some (s,out))
    (specialized : Surface.specialize s.program [] = some p)
    (graph : Branch.matchCode g 0 p = true) : Checked bytes g (finiteEntry s out) := by
  apply Checked.finite input
  simpa [GraphAdmission.closed,specialized] using graph

private theorem linear (p : Sequence.Program) :
    Surface.specialize (FiniteText.linear p) [] = some (Branch.embed p) := by
  induction p with
  | pure => rfl
  | seq a _ ih =>
    cases a <;> simp [FiniteText.linear,Surface.specialize,Surface.Expr.eval,ih,Branch.embed]

theorem Checked.sequence (input : FiniteText.derive bytes host [] =
      some (⟨names,initial,FiniteText.linear p⟩,out))
    (emitted : Sequence.lower p = f) :
    Checked bytes (EndpointGo.directCode f) (finiteEntry ⟨names,initial,FiniteText.linear p⟩ out) := by
  apply Checked.branch input (linear p)
  subst f
  simpa [Sequence.raise_lower] using EndpointGo.direct_match (Sequence.lower p)

def Entry.slots (e : Entry) := Installed.slotsOf e.start.host.held

theorem execution (checked : Checked bytes g e) (loans : Lifetime.Loans)
    (events : List BranchExecution.Event) (after : Installed.Host) :
    Kernel.Future e.program gate loans e.start events after ↔
      (Installed.drive (table g) e.slots 0 events).isSome ∧
      Installed.replay loans e.start.host events = some after := by
  cases checked with
  | @finite host holes s out input graph =>
    obtain ⟨read,wf,t⟩ := FiniteText.typed input
    have admit := Surface.check_iff.mpr ⟨wf,t⟩
    have valid := Surface.checked_specializes admit (GraphAdmission.specialized admit)
    have ready : Installed.Ready (finiteEntry s out).slots g 0
        (Installed.start (GraphAdmission.closed s.program) s.initial) out :=
      ⟨valid,FiniteText.layout read,Branch.matchCode_sound graph⟩
    exact Kernel.future_iff agreement ready Kernel.AtCut.ready
  | @recurring host rs es d input =>
    obtain ⟨_,valid,layout⟩ := Role.Text.checked input
    rw [Option.isSome_iff_exists]
    exact Role.Recursive.exact_iff valid layout

/-- Successful and refused histories agree for the actual target file.
    No prior run, owner replay, layout proof or interpreter is supplied. -/
theorem delivered (checked : Checked bytes g e)
    (saved : EndpointReceipt.accepts bytes g image ext file = true)
    (loans : Lifetime.Loans) (events : List BranchExecution.Event) (after : Installed.Host) :
    Kernel.Future e.program gate loans e.start events after ↔
      (EndpointHost.execute ext g.length file e.slots 0 events).isSome ∧
      Installed.replay loans e.start.host events = some after := by
  rw [EndpointHost.run_eq (EndpointReceipt.rendered saved).2]
  exact execution checked loans events after

/-- The bound Go method uses the names and return convention derived at
    the same entry. A retry costs a call, an owner-only event costs none. -/
theorem method (checked : Checked bytes g e)
    (saved : EndpointGo.accepts binding e.names decls e.boolean direct g file = true)
    (history : Kernel.Future e.program gate loans e.start events after) :
    ∃ b arms j, EndpointGo.read binding e.names decls = some b ∧
      EndpointGo.render b e.boolean direct arms = some file ∧
      Installed.drive (table g) e.slots 0 events = some j ∧
      Role.Switch.Calls arms 0 events j (Role.Execution.polls events).length ∧
      Installed.replay loans e.start.host events = some after := by
  obtain ⟨ran,owner⟩ := (execution checked loans events after).mp history
  obtain ⟨j,h⟩ := Option.isSome_iff_exists.mp ran
  obtain ⟨b,arms,read,printed,calls⟩ := EndpointGo.calls saved h
  exact ⟨b,arms,j,read,printed,h,calls,owner⟩

end Koto.EndpointExecution
