import Proof
open Koto.Sequence (State Result)
open Koto.Branch
namespace Koto.BranchCertificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def source : Koto.Surface.Program := (Koto.FiniteText.checked (Koto.OwnedSurface.elaborate [((String.ofList ['b','a','l','l','o','t']), .buffer)] (.seq (.move (String.ofList ['p','e','n','d','i','n','g']) (String.ofList ['b','a','l','l','o','t'])) (.seq (.recv .bool (some (String.ofList ['l','e','f','t']))) (.seq (.recv .bool (some (String.ofList ['r','i','g','h','t']))) (.seq (.send (.choose (.var (String.ofList ['l','e','f','t'])) (.var (String.ofList ['r','i','g','h','t'])) (.literal (.bool false)))) (.seq (.recv .bool (some (String.ofList ['r','e','s','u','l','t']))) (.seq (.send (.var (String.ofList ['r','e','s','u','l','t']))) (.seq (.send (.var (String.ofList ['r','e','s','u','l','t']))) (.seq .close (.seq (.release (String.ofList ['p','e','n','d','i','n','g'])) (.ret (.var (String.ofList ['r','e','s','u','l','t']))))))))))))) (by decide))
def residual : Koto.SharedReceive.Residual := (.receive (.receive (.seq (.send (.bool true)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false)))))))) (.seq (.send (.bool false)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))))) (.receive (.seq (.send (.bool false)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false)))))))) (.seq (.send (.bool false)) (.receive (.seq (.send (.bool true)) (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))) (.seq (.send (.bool false)) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))))))
def program : Program := Koto.SharedReceive.expand residual
def initial : State := ⟨[⟨.buffer, 0⟩], some (.recv .bool (.recv .bool (.send .bool (.recv .bool (.send .bool (.send .bool .end))))))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Code := [.receive 1 3, .receive 2 4, .action (.send (.bool true)) 5, .receive 4 4, .action (.send (.bool false)) 5, .receive 6 11, .action (.send (.bool true)) 7, .action (.send (.bool true)) 8, .action .close 9, .action (.release ⟨.buffer, 0⟩) 10, .ret (.bool true), .action (.send (.bool false)) 12, .action (.send (.bool false)) 13, .action .close 14, .action (.release ⟨.buffer, 0⟩) 15, .ret (.bool false)]
def reserved : List String := [(String.ofList ['b','a','l','l','o','t'])]
def witness : ByteArray := ⟨#[114,101,115,111,117,114,99,101,32,98,117,102,102,101,114,32,98,97,108,108,111,116,59,10,115,101,115,115,105,111,110,32,63,66,111,111,108,46,63,66,111,111,108,46,33,66,111,111,108,46,63,66,111,111,108,46,33,66,111,111,108,46,33,66,111,111,108,46,101,110,100,59,10,108,101,116,32,112,101,110,100,105,110,103,32,61,32,98,97,108,108,111,116,59,10,114,101,99,118,32,66,111,111,108,32,97,115,32,108,101,102,116,59,10,114,101,99,118,32,66,111,111,108,32,97,115,32,114,105,103,104,116,59,10,115,101,110,100,32,108,101,102,116,32,38,38,32,114,105,103,104,116,59,10,114,101,99,118,32,66,111,111,108,32,97,115,32,114,101,115,117,108,116,59,10,115,101,110,100,32,114,101,115,117,108,116,59,10,115,101,110,100,32,114,101,115,117,108,116,59,10,99,108,111,115,101,59,10,114,101,108,101,97,115,101,32,112,101,110,100,105,110,103,59,10,114,101,116,117,114,110,32,114,101,115,117,108,116,59,10]⟩
#guard Koto.FiniteText.derive witness none [] = some (⟨reserved, initial, source⟩, expected)
theorem source_accepted : Koto.Surface.check source reserved initial = some expected := by decide
theorem specialized : Koto.Surface.specialize source [] = some program :=
  Koto.SharedReceive.source (p := source) (r := residual) (by decide)
theorem accepted : check program initial = some expected :=
  Koto.Surface.checked_specializes source_accepted specialized
theorem represented : matchCode target 0 program = true :=
  (Koto.SharedReceive.matches_exact target 0 residual).symm.trans (by decide)
def slots := Koto.Installed.slotsOf initial.owned
theorem schema : Koto.Installed.fits slots initial.owned := Koto.Installed.numbered rfl
#print axioms schema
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
theorem source_result_iff {replies after v} :
    (∃ rest env, Koto.Surface.Run ⟨source, [], initial⟩ replies ⟨rest, env, after⟩ ∧
      Koto.Surface.Returns rest env v) ↔
    ∃ pc, machineExecute target ⟨0, initial⟩ replies = some ⟨pc, after⟩ ∧
      target[pc]? = some (.ret v) :=
  Koto.Surface.return_iff specialized (matchCode_sound represented)
theorem source_cut : Koto.Surface.Cut slots expected ⟨source, [], initial⟩ {} ⟨target, 0⟩ :=
  Koto.Surface.entry source_accepted specialized represented schema
theorem source_exact {events loans snapshot} (plan : Koto.LiveRevision.Plan target events) :
    (∃ rest ledger, Koto.Surface.History loans ⟨source, [], initial⟩ {} events rest ledger ∧
      Koto.Surface.owner rest ledger = snapshot) ↔
    (plan.play slots 0).isSome ∧
      Koto.Installed.replay loans ⟨initial.owned, {}⟩ events = some snapshot :=
  source_cut.exact plan
theorem schedule_exact : Koto.Kernel.ScheduleExact source initial expected program target :=
  Koto.Kernel.schedule_exact source_accepted specialized represented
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
#print axioms source_result_iff
#print axioms source_cut
#print axioms source_exact
#print axioms schedule_exact
#print axioms poll_bound
theorem image_coverage : ∀ pc < target.length, pc ∈ Koto.EndpointImage.addresses target 0 program := Koto.SharedReceive.coverage (p := residual) |>.mp (by decide)
theorem image_positions {other : Code} (rep : Represents other 0 program)
    (covered : Koto.EndpointImage.covers other program = true) :
    (∀ w, Koto.BehavioralRelocation.follow other 0 w =
      Koto.BehavioralRelocation.follow target 0 w) ↔ other = target :=
  Koto.LayoutMap.positions_iff rep (matchCode_sound represented) covered
    (Koto.EndpointImage.covers_iff.mpr image_coverage)
#print axioms image_coverage
#print axioms image_positions
theorem image_distinct : (target.map Koto.SharedReceive.discardEqual).Nodup :=
  Koto.GraphMinimum.distinct_sound (by decide +kernel)
theorem image_minimum {other : Code} {entry : Nat} {q : Program} (rep : Represents other entry q)
    (same : ∀ bits, Koto.EndpointBehavior.observe program bits = Koto.EndpointBehavior.observe q bits) :
    target.length ≤ other.length :=
  Koto.GraphMinimum.minimum (matchCode_sound represented) image_coverage image_distinct rep same
theorem image_round_trip {other : Code} {q : Program} {pc dst : Nat} (rep : Represents other 0 q)
    (move : (Koto.BehavioralRelocation.table target other program q)[pc]? = some (some dst)) :
    (Koto.BehavioralRelocation.table other target q program)[dst]? = some (some pc) :=
  Koto.GraphMinimum.round_trip (matchCode_sound represented) rep image_distinct move
#print axioms image_minimum
#print axioms image_round_trip
theorem image_quotient : Koto.LayoutMap.Quotient target program :=
  Koto.LayoutMap.quotient (matchCode_sound represented) (Koto.EndpointImage.covers_iff.mpr image_coverage)
    (List.Pairwise.imp (fun ne eq => ne (congrArg _ eq)) (List.pairwise_map.mp image_distinct))
#print axioms image_quotient
end Koto.BranchCertificate

namespace Koto.HostCertificate
def binding : ByteArray := ⟨#[123,10,32,32,34,112,97,99,107,97,103,101,34,58,32,34,116,97,98,108,101,34,44,10,32,32,34,109,97,99,104,105,110,101,34,58,32,34,82,111,108,101,34,44,10,32,32,34,104,111,115,116,34,58,32,34,72,111,115,116,34,44,10,32,32,34,109,101,116,104,111,100,115,34,58,32,123,10,32,32,32,32,34,115,101,110,100,46,98,111,111,108,34,58,32,34,83,101,110,100,66,111,111,108,34,44,10,32,32,32,32,34,114,101,99,118,46,98,111,111,108,34,58,32,34,82,101,99,101,105,118,101,66,111,111,108,34,44,10,32,32,32,32,34,99,108,111,115,101,34,58,32,34,67,108,111,115,101,34,44,10,32,32,32,32,34,114,101,108,101,97,115,101,46,98,97,108,108,111,116,34,58,32,34,82,101,108,101,97,115,101,66,97,108,108,111,116,34,10,32,32,125,10,125,10]⟩
def declarations : ByteArray := ⟨#[]⟩
def file : ByteArray := (String.foldl (fun (b : ByteArray) c => b.push c.toUInt8) ByteArray.empty "// Code generated by koto; DO NOT EDIT.\x0a\x0apackage table\x0a\x0a// Role owns one execution. Do not copy after use or poll concurrently.\x0atype Role struct{ position uint32 }\x0a\x0a// Step attempts one action. Results are valid only when done is true.\x0afunc (s *Role) Step(host *Host) (progress uint64, result bool, done bool, err error) {\x0a\x09switch s.position {\x0a\x09case 0:\x0a\x09\x09value, progress, err := host.ReceiveBool()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09if value {\x0a\x09\x09\x09s.position = 1\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09} else {\x0a\x09\x09\x09s.position = 3\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09}\x0a\x09case 1:\x0a\x09\x09value, progress, err := host.ReceiveBool()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09if value {\x0a\x09\x09\x09s.position = 2\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09} else {\x0a\x09\x09\x09s.position = 4\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09}\x0a\x09case 2:\x0a\x09\x09progress, err := host.SendBool(true)\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 5\x0a\x09\x09return progress, false, false, nil\x0a\x09case 3:\x0a\x09\x09value, progress, err := host.ReceiveBool()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09if value {\x0a\x09\x09\x09s.position = 4\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09} else {\x0a\x09\x09\x09s.position = 4\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09}\x0a\x09case 4:\x0a\x09\x09progress, err := host.SendBool(false)\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 5\x0a\x09\x09return progress, false, false, nil\x0a\x09case 5:\x0a\x09\x09value, progress, err := host.ReceiveBool()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09if value {\x0a\x09\x09\x09s.position = 6\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09} else {\x0a\x09\x09\x09s.position = 11\x0a\x09\x09\x09return progress, false, false, nil\x0a\x09\x09}\x0a\x09case 6:\x0a\x09\x09progress, err := host.SendBool(true)\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 7\x0a\x09\x09return progress, false, false, nil\x0a\x09case 7:\x0a\x09\x09progress, err := host.SendBool(true)\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 8\x0a\x09\x09return progress, false, false, nil\x0a\x09case 8:\x0a\x09\x09progress, err := host.Close()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 9\x0a\x09\x09return progress, false, false, nil\x0a\x09case 9:\x0a\x09\x09progress, err := host.ReleaseBallot()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 10\x0a\x09\x09return progress, true, true, nil\x0a\x09case 10:\x0a\x09\x09return 0, true, true, nil\x0a\x09case 11:\x0a\x09\x09progress, err := host.SendBool(false)\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 12\x0a\x09\x09return progress, false, false, nil\x0a\x09case 12:\x0a\x09\x09progress, err := host.SendBool(false)\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 13\x0a\x09\x09return progress, false, false, nil\x0a\x09case 13:\x0a\x09\x09progress, err := host.Close()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 14\x0a\x09\x09return progress, false, false, nil\x0a\x09case 14:\x0a\x09\x09progress, err := host.ReleaseBallot()\x0a\x09\x09if err != nil {\x0a\x09\x09\x09return progress, false, false, err\x0a\x09\x09}\x0a\x09\x09s.position = 15\x0a\x09\x09return progress, false, true, nil\x0a\x09case 15:\x0a\x09\x09return 0, false, true, nil\x0a\x09}\x0a\x09return 0, false, true, nil\x0a}\x0a")
#guard EndpointGo.accepts binding Koto.BranchCertificate.reserved declarations (Koto.BranchCertificate.expected.type == .bool) false Koto.BranchCertificate.target file
end Koto.HostCertificate
def main := Koto.EndpointGo.replay Koto.BranchCertificate.witness Koto.HostCertificate.binding Koto.HostCertificate.file Koto.BranchCertificate.target
