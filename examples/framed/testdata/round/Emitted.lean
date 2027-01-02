import Proof.EndpointGo
import Room
import Lean.Elab.Tactic.Basic

/-! The live match and its Go certificate use the same binding and renderer. -/
namespace Round
open Koto Koto.Role Koto.Role.Switch
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

private def host (pkg machine receiver : String) (methods : List (String × String)) :
    EndpointGo.Binding :=
  ⟨pkg,machine,receiver,Lean.Json.mkObj (methods.map fun (k,v) => (k,.str v)),files[0].resources,""⟩

/-- Quote the parsed fields so the kernel can reduce the printer without
    executing the JSON parser. The role supplies the resource names. -/
def binding : EndpointGo.Binding := by
  run_tac
    let some b := EndpointGo.read (include_str "binding.json").toUTF8 [] .empty |
      Lean.throwError "invalid server binding"
    let .ok table := b.methods.getObj? | Lean.throwError "expected a method table"
    let methods ← table.toList.mapM fun (key,value) => do
      let .str name := value | Lean.throwError "expected a method name"
      pure (key,name)
    Lean.Elab.Tactic.closeMainGoal `binding (Lean.mkApp4 (Lean.mkConst ``host)
      (Lean.toExpr b.pkg) (Lean.toExpr b.machine) (Lean.toExpr b.host) (Lean.toExpr methods))

/-- Compare literal lines in the kernel, retaining the final empty line. -/
private def output : List String := by
  run_tac
    let file := include_str "examples/framed/round_koto.go"
    Lean.Elab.Tactic.closeMainGoal `output (Lean.toExpr (file.splitOn "\n"))

def actual := (String.intercalate "\n" output).toUTF8

#guard actual == (include_str "examples/framed/round_koto.go").toUTF8
#guard EndpointGo.accepts (include_str "binding.json").toUTF8 files[0].resources .empty
  false false Member0.code actual

-- Check all arms, including destinations the recorded match did not take.
example : (lower Member0.code).all (fun
    | .stop v => v == .unit
    | .call _ d => d.pc < Member0.code.length
    | .receive y n => y.pc < Member0.code.length && n.pc < Member0.code.length) = true := by
  decide +kernel

def Prints (arms : List Arm) : Prop :=
  EndpointGo.render binding false false arms = some actual

theorem emitted : Prints (lower Member0.code) := by
  have printed : EndpointGo.lines binding false false (lower Member0.code) = some output := by
    decide +kernel
  unfold Prints EndpointGo.render
  rw [printed]
  rfl

/-- Every admissible interleaving of the two server histories takes one
    host call per recorded poll, including the two blocked calls. -/
theorem host_calls (es : List BranchExecution.Event) (same : Sites.Same Record0.events es) :
    ∃ arms, Prints arms ∧
      Calls arms 0 es Record0.pc (Execution.polls es).length ∧
      Installed.replay Record0.loans (Execution.initial Member0.spec) es = some Record0.finalHost := by
  obtain ⟨driver,owner⟩ := Sites.replay same Member0.code Member0.slots 0 Record0.loans
    (Execution.initial Member0.spec)
  exact ⟨_,emitted,exact_calls (driver.symm.trans Record0.dispatch),
    owner.symm.trans Record0.settlement⟩

#print axioms Round.emitted
#print axioms Round.host_calls
end Round
