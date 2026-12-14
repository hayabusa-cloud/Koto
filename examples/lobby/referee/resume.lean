import Proof.Audit

/-! Replay both installations from growing source rounds. The receiver
    never needs to know which round produced a given observed phase. -/
namespace Koto.Examples.Resume
open RecursiveFunctions.Usage.Roles
open Growth.Resume

private def single : Growth String := ⟨["camera","score","camera","score","camera","score"],[]⟩
private def doubleView : Growth String := ⟨["camera","camera","score","camera","camera","score"],[]⟩

theorem phases : single.modulus = 2 ∧ doubleView.modulus = 3 ∧ span single doubleView = 6 := by
  decide +kernel

theorem layout : Optimal single doubleView 6 := by
  rw [← phases.2.2]
  exact optimal _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Compare with a prefix of the original rounds, independently of the
-- generated block, installation algorithm and phase representation.
private def row (age : Nat) (chosen : Growth String) (retain : Nat) : String :=
  let before := (single.word 9).take age
  -- The desk answers once without changing the value.
  let after := ((chosen.word 9).drop (age+1)).take 18
  let showWord (w : List String) := String.ofList (w.map fun r => if r = "camera" then 'c' else 's')
  let fold (w : List String) :=
    w.foldl (fun (v : UInt64) r => v*33 + (if r = "camera" then 1 else 2)) 1
  String.intercalate " " [toString age,showWord before,toString (fold before),
    toString (age % span single doubleView),toString ((age+1) % span single doubleView),
    toString ((age+1) % retain),"i" ++ showWord after,toString (fold (before ++ after))]

def replay (input : String) : Except String Unit := do
  let rows := input.splitOn "\n"
  unless rows.length = 385 && rows.getLast? == some "" do
    throw "expected 192 handoffs for each installation"
  for i in [:192] do
    unless rows[i]? == some (row i single 6) do
      throw s!"single camera review differs from the source at {i}"
    unless rows[i+192]? == some (row i doubleView 3) do
      throw s!"double camera review differs from the source at {i}"

#koto_audit phases
#koto_audit layout
end Koto.Examples.Resume

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the phase observation file")
  if let .error msg := Koto.Examples.Resume.replay (← IO.FS.readFile path) then
    throw (IO.userError msg)
  IO.println "Replayed 384 two-step handoffs under two installations."
