import Proof.Audit
open Koto.Sequence (State Result)
open Koto.Branch
namespace Koto.Old
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def source : Koto.Surface.Program := (.receive .bool (String.ofList ['r','e','p','l','y']) (.branch (.var (String.ofList ['r','e','p','l','y'])) (.send (.var (String.ofList ['r','e','p','l','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.var (String.ofList ['r','e','p','l','y'])))))) (.send (.var (String.ofList ['r','e','p','l','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.var (String.ofList ['r','e','p','l','y']))))))))
def residual : Koto.SharedReceive.Residual := (.receive (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true))))) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool false))))))
def program : Program := Koto.SharedReceive.expand residual
def initial : State := ⟨[⟨.buffer, 0⟩], some (.recv .bool (.send .bool .end))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Code := [.receive 1 5, .action (.send (.bool true)) 2, .action .close 3, .action (.release ⟨.buffer, 0⟩) 4, .ret (.bool true), .action (.send (.bool false)) 6, .action .close 7, .action (.release ⟨.buffer, 0⟩) 8, .ret (.bool false)]
def reserved : List String := [(String.ofList ['p','a','y','l','o','a','d'])]
def witness : ByteArray := ⟨#[114,101,115,111,117,114,99,101,32,98,117,102,102,101,114,32,112,97,121,108,111,97,100,59,10,115,101,115,115,105,111,110,32,63,66,111,111,108,46,33,66,111,111,108,46,101,110,100,59,10,114,101,99,118,32,66,111,111,108,32,97,115,32,114,101,112,108,121,59,10,105,102,32,114,101,112,108,121,32,123,10,32,32,115,101,110,100,32,114,101,112,108,121,59,10,32,32,99,108,111,115,101,59,10,32,32,114,101,108,101,97,115,101,32,112,97,121,108,111,97,100,59,10,32,32,114,101,116,117,114,110,32,114,101,112,108,121,59,10,125,32,101,108,115,101,32,123,10,32,32,115,101,110,100,32,114,101,112,108,121,59,10,32,32,99,108,111,115,101,59,10,32,32,114,101,108,101,97,115,101,32,112,97,121,108,111,97,100,59,10,32,32,114,101,116,117,114,110,32,114,101,112,108,121,59,10,125,10]⟩
#guard Koto.FiniteText.derive witness none [] = some (⟨reserved, initial, source⟩, expected)
theorem source_accepted : Koto.Surface.check source reserved initial = some expected := by decide
theorem specialized : Koto.Surface.specialize source [] = some program :=
  Koto.SharedReceive.source (p := source) (r := residual) (by decide)
theorem accepted : check program initial = some expected :=
  Koto.Surface.checked_specializes source_accepted specialized
theorem represented : matchCode target 0 program = true :=
  (Koto.SharedReceive.matches_exact target 0 residual).symm.trans (by decide)
end Koto.Old
namespace Koto.New
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def source : Koto.Surface.Program := (.receive .bool (String.ofList ['r','e','p','l','y']) (.branch (.var (String.ofList ['r','e','p','l','y'])) (.send (.var (String.ofList ['r','e','p','l','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.var (String.ofList ['r','e','p','l','y'])))))) (.send (.var (String.ofList ['r','e','p','l','y'])) (.action .close (.action (.release ⟨.buffer, 0⟩) (.pure (.literal (.bool true))))))))
def residual : Koto.SharedReceive.Residual := (.receive (.seq (.send (.bool true)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true))))) (.seq (.send (.bool false)) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true))))))
def program : Program := Koto.SharedReceive.expand residual
def initial : State := ⟨[⟨.buffer, 0⟩], some (.recv .bool (.send .bool .end))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Code := [.receive 8 4, .ret (.bool true), .action (.release ⟨.buffer, 0⟩) 1, .action .close 2, .action (.send (.bool false)) 3, .ret (.bool true), .action (.release ⟨.buffer, 0⟩) 5, .action .close 6, .action (.send (.bool true)) 7]
def reserved : List String := [(String.ofList ['p','a','y','l','o','a','d'])]
def witness : ByteArray := ⟨#[114,101,115,111,117,114,99,101,32,98,117,102,102,101,114,32,112,97,121,108,111,97,100,59,10,115,101,115,115,105,111,110,32,63,66,111,111,108,46,33,66,111,111,108,46,101,110,100,59,10,114,101,99,118,32,66,111,111,108,32,97,115,32,114,101,112,108,121,59,10,105,102,32,114,101,112,108,121,32,123,10,32,32,115,101,110,100,32,114,101,112,108,121,59,10,32,32,99,108,111,115,101,59,10,32,32,114,101,108,101,97,115,101,32,112,97,121,108,111,97,100,59,10,32,32,114,101,116,117,114,110,32,114,101,112,108,121,59,10,125,32,101,108,115,101,32,123,10,32,32,115,101,110,100,32,114,101,112,108,121,59,10,32,32,99,108,111,115,101,59,10,32,32,114,101,108,101,97,115,101,32,112,97,121,108,111,97,100,59,10,32,32,114,101,116,117,114,110,32,116,114,117,101,59,10,125,10]⟩
#guard Koto.FiniteText.derive witness none [] = some (⟨reserved, initial, source⟩, expected)
theorem source_accepted : Koto.Surface.check source reserved initial = some expected := by decide
theorem specialized : Koto.Surface.specialize source [] = some program :=
  Koto.SharedReceive.source (p := source) (r := residual) (by decide)
theorem accepted : check program initial = some expected :=
  Koto.Surface.checked_specializes source_accepted specialized
theorem represented : matchCode target 0 program = true :=
  (Koto.SharedReceive.matches_exact target 0 residual).symm.trans (by decide)
end Koto.New
open Koto Koto.EndpointReplacement
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def continuation : Program := (Koto.SharedReceive.expand (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))
def revisedContinuation : Program := (Koto.SharedReceive.expand (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true)))))
def oldPC := 2
def newPC := 7
def committed : List BranchExecution.Event := [.poll (.recv .bool) ⟨⟨0, .ok⟩, true⟩, .poll (.send (.bool true)) ⟨⟨0, .ok⟩, false⟩]
theorem same_interface :
    Old.reserved = New.reserved ∧ Old.initial = New.initial ∧ Old.expected = New.expected := by decide
theorem old_covers : EndpointImage.covers Old.target Old.program = true := by decide
theorem new_covers : EndpointImage.covers New.target New.program = true := by decide
theorem at_old : Represents Old.target oldPC continuation := matchCode_sound (by decide)
theorem at_new : Represents New.target newPC revisedContinuation := matchCode_sound (by decide)
theorem same_behavior : EndpointBehavior.normal continuation = EndpointBehavior.normal revisedContinuation := by decide

def replies := committed.flatMap BranchExecution.Event.replies
def start (p : Program) (s : State) : BranchExecution.State := ⟨⟨p,s⟩,{}⟩
def noLoans : Lifetime.Loans := fun _ => []
def arrival := (BranchExecution.execute noLoans (start Old.program Old.initial) committed).get (by decide)
theorem common_arrival :
    arrival.source.program = continuation ∧
    BranchExecution.Run noLoans (start Old.program Old.initial) committed arrival ∧
    BranchExecution.Run noLoans (start New.program New.initial) committed
      ⟨⟨revisedContinuation,arrival.source.state⟩,arrival.lifetime⟩ ∧
    MachineRun Old.target ⟨0,Old.initial⟩ replies ⟨oldPC,arrival.source.state⟩ ∧
    MachineRun New.target ⟨0,New.initial⟩ replies ⟨newPC,arrival.source.state⟩ :=
  ⟨by decide, BranchExecution.execute_iff.mp (by decide), BranchExecution.execute_iff.mp (by decide),
   machineExecute_iff.mp (by decide), machineExecute_iff.mp (by decide)⟩

theorem live_typed {past s} (run : MachineRun Old.target ⟨0,Old.initial⟩ past ⟨oldPC,s⟩) :
    s.WF ∧ Typed revisedContinuation s New.expected := by
  obtain ⟨wf, rest, located, typed⟩ := checked_machine_preserves Old.accepted Old.represented run
  have same : rest = continuation := unique_residual located at_old
  exact ⟨wf, EndpointBehavior.typed_of_equal same_behavior (same ▸ (same_interface.2.2 ▸ typed))⟩
theorem original_source {past s future last}
    (pre : MachineRun Old.target ⟨0,Old.initial⟩ past ⟨oldPC,s⟩)
    (post : MachineRun New.target ⟨newPC,s⟩ future last) :
    ∃ q env u v, Surface.Run ⟨Old.source,[],Old.initial⟩ (past ++ future) ⟨q,env,last.state⟩ ∧
      Surface.Specializes q env u ∧ Represents New.target last.position v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  EndpointBehavior.original_source Old.specialized (matchCode_sound Old.represented) at_old at_new same_behavior pre post
theorem unchanged_offer :
    ((EndpointTarget.table Old.target)[oldPC]?).map EndpointTarget.Row.offer =
    ((EndpointTarget.table New.target)[newPC]?).map EndpointTarget.Row.offer :=
  EndpointBehavior.same_offer at_old at_new same_behavior
theorem future_returns {s rs v after} :
    Returns Old.target oldPC s rs v after ↔ Returns New.target newPC s rs v after :=
  EndpointBehavior.returns_iff at_old at_new same_behavior
theorem future_prefix {s rs last after} (h : MachineRun Old.target ⟨oldPC,s⟩ rs ⟨last,after⟩) :
    ∃ dst u v, MachineRun New.target ⟨newPC,s⟩ rs ⟨dst,after⟩ ∧
      Represents Old.target last u ∧ Represents New.target dst v ∧ EndpointBehavior.normal u = EndpointBehavior.normal v :=
  EndpointBehavior.machine_prefix at_old at_new same_behavior h
theorem future_custody {loans s ledger events last}
    (run : BranchExecution.Run loans ⟨⟨continuation,s⟩,ledger⟩ events last) :
    ∃ i j v, MachineRun Old.target ⟨oldPC,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨i,last.source.state⟩ ∧
      MachineRun New.target ⟨newPC,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨j,last.source.state⟩ ∧
      Represents Old.target i last.source.program ∧ Represents New.target j v ∧ EndpointBehavior.normal last.source.program = EndpointBehavior.normal v ∧
      Lifetime.Run loans ledger (events.flatMap BranchExecution.Event.lifetimes) last.lifetime :=
  EndpointBehavior.custody at_old at_new same_behavior run
#koto_audit Old.source_accepted
#koto_audit Old.specialized
#koto_audit Old.represented
#koto_audit New.source_accepted
#koto_audit New.specialized
#koto_audit New.represented
#koto_audit same_interface
#koto_audit old_covers
#koto_audit new_covers
#koto_audit common_arrival
#koto_audit same_behavior
#koto_audit live_typed
#koto_audit original_source
#koto_audit unchanged_offer
#koto_audit future_returns
#koto_audit future_prefix
#koto_audit future_custody
def oldWitness := Koto.Old.witness
def newWitness := Koto.New.witness
def main (args : List String) : IO UInt32 := do
  let [oldFile,newFile] := args | throw <| IO.userError "supply the old and new .kir files"
  let result ← Koto.EndpointImage.replay oldWitness Koto.Old.target [oldFile]
  if result != 0 then return result
  Koto.EndpointImage.replay newWitness Koto.New.target [newFile]
