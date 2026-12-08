import Proof
open Koto.Sequence
namespace Koto.Certificate
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def program : Program := (.seq (.send (.bool true)) (.seq (.recv .unit) (.seq .close (.seq (.release ⟨.buffer, 0⟩) (.pure (.bool true))))))
def initial : State := ⟨[⟨.buffer, 0⟩], some (.send .bool (.recv .unit .end))⟩
def expected : Result := ⟨.bool, ⟨[], none⟩⟩
def target : Flat := ⟨[(.send (.bool true)), (.recv .unit), .close, (.release ⟨.buffer, 0⟩)], (.bool true)⟩
theorem accepted : check program initial = some expected := by decide
theorem emitted : lower program = target := by decide
theorem preserves {os last} (run : MachineRun ⟨target, 0, initial⟩ os last) :
  last.state.WF ∧ Typed last.view.program last.state expected := by
  apply checked_machine_preserves accepted
  simpa only [start, emitted] using run
theorem poll_bound {os last limit credit}
    (run : MachineRun ⟨target, 0, initial⟩ os last)
    (budget : pollBudget limit limit os = some credit) :
    os.length ≤ program.actions * (limit + 1) := by
  have source : MachineRun (start program initial) os last := by
    simpa only [start, emitted] using run
  simpa only [start_view] using source.poll_bound budget
#print axioms accepted
#print axioms emitted
#print axioms preserves
#print axioms poll_bound
end Koto.Certificate
