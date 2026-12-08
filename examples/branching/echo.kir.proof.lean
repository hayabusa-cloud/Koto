import Proof
open Koto.Sequence (State Result)
open Koto.Branch
namespace Koto.BranchCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def source : Koto.Surface.Program := (.receive .bool (String.ofList ['r','e','p','l','y']) (.branch (.var (String.ofList ['r','e','p','l','y'])) (.send (.var (String.ofList ['r','e','p','l','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.var (String.ofList ['r','e','p','l','y'])))))) (.send (.var (String.ofList ['r','e','p','l','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.var (String.ofList ['r','e','p','l','y']))))))))
def residual : Koto.SharedReceive.Residual := (.receive (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true))))) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))
def program : Program := Koto.SharedReceive.expand residual
def initial : State := ⟨[⟨.buffer, 0⟩], some (.recv .bool (.send .bool .end))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Code := [.receive 1 5, .action (.send (.bool true)) 2, .action .close 3, .action (.release ⟨.buffer, 0⟩) 4, .ret (.bool true), .action (.send (.bool false)) 6, .action .close 7, .action (.release ⟨.buffer, 0⟩) 8, .ret (.bool false)]
def reserved : List String := [(String.ofList ['p','a','y','l','o','a','d'])]
theorem source_accepted : Koto.Surface.check source reserved initial = some expected := by decide
theorem specialized : Koto.Surface.specialize source [] = some program :=
  Koto.SharedReceive.source (p := source) (r := residual) (by decide)
theorem accepted : check program initial = some expected :=
  Koto.Surface.checked_specializes source_accepted specialized
theorem represented : matchCode target 0 program = true :=
  (Koto.SharedReceive.matches_exact target 0 residual).symm.trans (by decide)
theorem refines {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    ∃ rest, Run ⟨program, initial⟩ replies ⟨rest, last.state⟩ ∧ Represents target last.position rest :=
  run.source_run (matchCode_sound represented)
theorem preserves {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    last.state.WF ∧ ∃ rest, Represents target last.position rest ∧ Typed rest last.state expected :=
  checked_machine_preserves accepted represented run
theorem returns {replies last v} (run : MachineRun target ⟨0, initial⟩ replies last)
    (returned : target[last.position]? = some (.ret v)) :
    v.type = expected.type ∧ last.state = expected.state :=
  checked_return accepted represented run returned
theorem returned_value {replies last v} (run : MachineRun target ⟨0, initial⟩ replies last)
    (returned : target[last.position]? = some (.ret v)) :
    Run ⟨program, initial⟩ replies ⟨.pure v, last.state⟩ :=
  run.return_run (matchCode_sound represented) returned
theorem source_refines {replies last} (run : MachineRun target ⟨0, initial⟩ replies last) :
    ∃ rest env tree, Koto.Surface.Run ⟨source, [], initial⟩ replies ⟨rest, env, last.state⟩ ∧
      Koto.Surface.Specializes rest env tree ∧ Represents target last.position tree :=
  Koto.Surface.machine_source_run specialized (matchCode_sound represented) run
theorem source_returns {replies last v} (run : MachineRun target ⟨0, initial⟩ replies last)
    (returned : target[last.position]? = some (.ret v)) :
    ∃ rest env, Koto.Surface.Run ⟨source, [], initial⟩ replies ⟨rest, env, last.state⟩ ∧
      Koto.Surface.Returns rest env v :=
  Koto.Surface.machine_source_return specialized (matchCode_sound represented) run returned
theorem poll_bound {replies last limit remaining}
    (run : MachineRun target ⟨0, initial⟩ replies last)
    (budget : Koto.Sequence.pollBudget limit limit (replies.map Reply.observation) = some remaining) :
    replies.length ≤ program.depth * (limit + 1) :=
  run.poll_bound (matchCode_sound represented) budget
#print axioms source_accepted
#print axioms specialized
#print axioms accepted
#print axioms represented
#print axioms refines
#print axioms preserves
#print axioms returns
#print axioms returned_value
#print axioms source_refines
#print axioms source_returns
#print axioms poll_bound
end Koto.BranchCertificate
open Koto.BranchCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem image_coverage : ∀ pc < target.length, pc ∈ Koto.EndpointImage.addresses target 0 program := Koto.SharedReceive.coverage (p := residual) |>.mp (by decide)
#print axioms image_coverage
def main (args : List String) : IO UInt32 := Koto.EndpointImage.replay ⟨#[114,101,115,111,117,114,99,101,32,98,117,102,102,101,114,32,112,97,121,108,111,97,100,59,10,115,101,115,115,105,111,110,32,63,66,111,111,108,46,33,66,111,111,108,46,101,110,100,59,10,114,101,99,118,32,66,111,111,108,32,97,115,32,114,101,112,108,121,59,10,105,102,32,114,101,112,108,121,32,123,10,32,32,115,101,110,100,32,114,101,112,108,121,59,10,32,32,99,108,111,115,101,59,10,32,32,114,101,108,101,97,115,101,32,112,97,121,108,111,97,100,59,10,32,32,114,101,116,117,114,110,32,114,101,112,108,121,59,10,125,32,101,108,115,101,32,123,10,32,32,115,101,110,100,32,114,101,112,108,121,59,10,32,32,99,108,111,115,101,59,10,32,32,114,101,108,101,97,115,101,32,112,97,121,108,111,97,100,59,10,32,32,114,101,116,117,114,110,32,114,101,112,108,121,59,10,125,10]⟩ target args
