import Proof
open Koto.Sequence (State Result)
open Koto.Branch
namespace Koto.BranchCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def source : Koto.Surface.Program := ((Koto.OwnedSurface.elaborate [((String.ofList ['b','a','l','l','o','t']), .buffer)] (.seq (.move (String.ofList ['p','e','n','d','i','n','g']) (String.ofList ['b','a','l','l','o','t'])) (.seq (.recv .bool (some (String.ofList ['l','e','f','t']))) (.seq (.recv .bool (some (String.ofList ['r','i','g','h','t']))) (.seq (.send (.choose (.var (String.ofList ['l','e','f','t'])) (.var (String.ofList ['r','i','g','h','t'])) (.literal (.bool false)))) (.seq (.recv .bool (some (String.ofList ['r','e','s','u','l','t']))) (.seq (.send (.var (String.ofList ['r','e','s','u','l','t']))) (.seq (.send (.var (String.ofList ['r','e','s','u','l','t']))) (.seq .close (.seq (.release (String.ofList ['p','e','n','d','i','n','g'])) (.ret (.var (String.ofList ['r','e','s','u','l','t']))))))))))))).get (by decide))
def residual : Koto.SharedReceive.Residual := (.receive (.receive (.seq (.send (.bool true)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false)))))))) (.seq (.send (.bool false)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))))) (.receive (.seq (.send (.bool false)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false)))))))) (.seq (.send (.bool false)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))))))
def program : Program := Koto.SharedReceive.expand residual
def initial : State := ⟨[⟨.buffer, 0⟩], some (.recv .bool (.recv .bool (.send .bool (.recv .bool (.send .bool (.send .bool .end))))))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Code := [.receive 1 26, .receive 2 14, .action (.send (.bool true)) 3, .receive 4 9, .action (.send (.bool true)) 5, .action (.send (.bool true)) 6, .action .close 7, .action (.release ⟨.buffer, 0⟩) 8, .ret (.bool true), .action (.send (.bool false)) 10, .action (.send (.bool false)) 11, .action .close 12, .action (.release ⟨.buffer, 0⟩) 13, .ret (.bool false), .action (.send (.bool false)) 15, .receive 16 21, .action (.send (.bool true)) 17, .action (.send (.bool true)) 18, .action .close 19, .action (.release ⟨.buffer, 0⟩) 20, .ret (.bool true), .action (.send (.bool false)) 22, .action (.send (.bool false)) 23, .action .close 24, .action (.release ⟨.buffer, 0⟩) 25, .ret (.bool false), .receive 27 39, .action (.send (.bool false)) 28, .receive 29 34, .action (.send (.bool true)) 30, .action (.send (.bool true)) 31, .action .close 32, .action (.release ⟨.buffer, 0⟩) 33, .ret (.bool true), .action (.send (.bool false)) 35, .action (.send (.bool false)) 36, .action .close 37, .action (.release ⟨.buffer, 0⟩) 38, .ret (.bool false), .action (.send (.bool false)) 40, .receive 41 46, .action (.send (.bool true)) 42, .action (.send (.bool true)) 43, .action .close 44, .action (.release ⟨.buffer, 0⟩) 45, .ret (.bool true), .action (.send (.bool false)) 47, .action (.send (.bool false)) 48, .action .close 49, .action (.release ⟨.buffer, 0⟩) 50, .ret (.bool false)]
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
