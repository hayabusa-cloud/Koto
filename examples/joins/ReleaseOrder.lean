import Proof.FiniteText
import Proof.OwnerTests

/-! A revision sends the same vote but changes the order of the two
    releases on the false branch. Use the source text shipped with the vote. -/
namespace Koto.Examples.ReleaseOrder

open Branch (Program)
open Branch.OwnerTest

def original := include_str "vote.koto"
def revised := include_str "echo.koto"

def endpoint (text : String) : Option (Sequence.State × Sequence.Result × Program) := do
  let (source, out) ← FiniteText.derive text.toUTF8 none []
  return (source.initial, out, ← Surface.specialize source.program [])

def left : Sequence.Resource := ⟨.buffer,0⟩
def right : Sequence.Resource := ⟨.buffer,1⟩

def reply (bit : Bool) (first second : Sequence.Resource) : Program :=
  .seq (.send (.bool bit)) (Branch.Pair.releaseBoth first second
    (.seq .close (.pure (.bool bit))))

def before : Program := .receive (reply true left right) (reply false right left)
def after : Program := .receive (reply true left right) (reply false left right)

def initial : Sequence.State := ⟨[left,right],some (.recv .bool (.send .bool .end))⟩
def result : Sequence.Result := ⟨.bool,⟨[],none⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem files :
    endpoint original = some (initial,result,before) ∧
    endpoint revised = some (initial,result,after) := by
  constructor <;> decide +kernel

-- The tester holds left from the start. Only the first Boolean is a
-- received value. The other successful polls ignore their reply bit.
def test : Experiment := ⟨some left,
  .poll (some (.recv .bool)) false
    (.poll (some (.send (.bool false))) false (.poll none false .stop))⟩

theorem verdicts : Branch.Pair.wire before = Branch.Pair.wire after := by decide
theorem selected : distinguish before after = some test := by decide

-- A change to the true branch needs a different input. Here the first
-- endpoint discards the vote, while the second returns the received bit.
example :
    distinguish (.seq (.recv .bool) (.pure (.bool false)))
      (.receive (.pure (.bool true)) (.pure (.bool false))) =
    some ⟨none,.poll (some (.recv .bool)) true (.returned (.bool false))⟩ := by decide

theorem release_order :
    Replay test.hold ⟨⟨before,initial⟩,active⟩ test.trial ∧
    ¬ Replay test.hold ⟨⟨after,initial⟩,active⟩ test.trial := by
  obtain ⟨wf,tp⟩ := Branch.check_iff.mp (show Branch.check before initial = some result by decide)
  have tq := (Branch.check_iff.mp (show Branch.check after initial = some result by decide)).2
  exact (distinguish_sound tp tq wf selected).2.2

#print axioms files
#print axioms verdicts
#print axioms selected
#print axioms release_order

end Koto.Examples.ReleaseOrder
