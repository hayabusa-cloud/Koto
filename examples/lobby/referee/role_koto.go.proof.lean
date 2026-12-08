import Proof
open Koto.Sequence (State Result)
open Koto.Branch
namespace Koto.BranchCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def source : Koto.Surface.Program := (.receive .bool (String.ofList ['l','e','f','t']) (.receive .bool (String.ofList ['r','i','g','h','t']) (.define (String.ofList ['r','e','a','d','y']) (.choose (.var (String.ofList ['l','e','f','t'])) (.var (String.ofList ['r','i','g','h','t'])) (.literal (.bool false))) (.send (.var (String.ofList ['r','e','a','d','y'])) (.send (.var (String.ofList ['r','e','a','d','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.var (String.ofList ['r','e','a','d','y']))))))))))
def residual : Koto.SharedReceive.Residual := (.receive (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))) (.receive (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))))
def program : Program := Koto.SharedReceive.expand residual
def initial : State := ⟨[⟨.buffer, 0⟩], some (.recv .bool (.recv .bool (.send .bool (.send .bool .end))))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Code := [.receive 1 12, .receive 2 7, .action (.send (.bool true)) 3, .action (.send (.bool true)) 4, .action .close 5, .action (.release ⟨.buffer, 0⟩) 6, .ret (.bool true), .action (.send (.bool false)) 8, .action (.send (.bool false)) 9, .action .close 10, .action (.release ⟨.buffer, 0⟩) 11, .ret (.bool false), .receive 13 18, .action (.send (.bool false)) 14, .action (.send (.bool false)) 15, .action .close 16, .action (.release ⟨.buffer, 0⟩) 17, .ret (.bool false), .action (.send (.bool false)) 19, .action (.send (.bool false)) 20, .action .close 21, .action (.release ⟨.buffer, 0⟩) 22, .ret (.bool false)]
def reserved : List String := [(String.ofList ['b','a','l','l','o','t'])]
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
