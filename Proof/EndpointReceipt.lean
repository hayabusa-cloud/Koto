import Proof.FiniteText
import Proof.RoleText

/-! Replay a delivery without writing any files. The image must contain
    the exact source witness and the proved instructions. Recovering just
    the rows would miss a change to the driver's retry path. -/
namespace Koto.EndpointReceipt
open EndpointTarget

def accepts (source : ByteArray) (g : Branch.Code) (image : Lean.Json)
    (ext : String) (file : ByteArray) : Bool :=
  EndpointImage.matchesImage source g image &&
    match EndpointRender.render ext g with
    | .ok output => decide (output.data = file.data)
    | .error _ => false

theorem rendered (h : accepts bytes g image ext file = true) :
    EndpointImage.matchesImage bytes g image = true ∧ EndpointRender.render ext g = .ok file := by
  obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨same,?_⟩
  cases r : EndpointRender.render ext g with
  | error => simp [r] at ok
  | ok output =>
    cases output
    cases file
    simp [r] at ok
    cases ok
    rfl

/-- The installed driver has the specified read addresses and results,
    including at invalid addresses and on noncommitting calls. -/
theorem installed (h : accepts bytes g image ext file = true) :
    EndpointMemory.recover ext g.length file = some (table g) ∧
    ∃ d, EndpointDriver.install ext g.length file = some d ∧
      EndpointABI.Implements (EndpointDriver.storage ext) (table g) d :=
  ⟨(EndpointMemory.recover_render (rendered h).2).2,EndpointDriver.installed (rendered h).2⟩

theorem finite (h : accepts bytes g image ext file = true)
    (input : FiniteText.derive bytes host holes = some (s,out))
    (spec : Surface.specialize s.program [] = some b)
    (graph : Branch.matchCode g 0 b = true)
    (loans : Lifetime.Loans) (events : List BranchExecution.Event) :
    ((EndpointHost.execute ext g.length file (Installed.slotsOf s.initial.owned) 0 events).isSome ∧
      (Installed.replay loans ⟨s.initial.owned,{}⟩ events).isSome) ↔
    (BranchExecution.execute loans (Installed.start b s.initial) events).isSome :=
  FiniteText.admission input spec graph (rendered h).2 loans events

theorem recurring (h : accepts bytes g image ext file = true)
    (input : Role.Text.derive bytes host rs g es = some d)
    (ran : EndpointHost.execute ext g.length file (Installed.slotsOf d.spec.owned) 0 events = some pc)
    (owner : Installed.replay loans (Role.Execution.initial d.spec) events = some after) :
    Role.Execution.Result d.spec g es (Installed.slotsOf d.spec.owned) loans events pc after :=
  Role.Text.residual input (rendered h).2 ran owner

/-- The ordinary invocation still renders a target. In check mode all
    three inputs are read from disk and no output path is opened. -/
def replay (source : ByteArray) (code : Branch.Code)
    (emit : ByteArray → Branch.Code → List String → IO UInt32) (args : List String) : IO UInt32 := do
  match args with
  | ["--check",path,image,target] =>
    EndpointImage.checkSource source path
    let ir ← IO.ofExcept (EndpointImage.parse (← IO.FS.readFile image))
    let ext := (System.FilePath.mk target).extension.getD ""
    let file ← IO.FS.readBinFile target
    unless EndpointImage.matchesImage source code ir do
      throw <| IO.userError "IR image differs from the proved source or control graph"
    unless accepts source code ir ext file do
      throw <| IO.userError "target differs from the proved endpoint driver"
    IO.println "verified source, image and target"
    return 0
  | "--check" :: _ => throw <| IO.userError "usage: --check SOURCE IMAGE TARGET"
  | _ => emit source code args

end Koto.EndpointReceipt
