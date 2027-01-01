import Proof.EndpointBehavior
import Proof.EndpointImage

namespace RefereeCut
open Koto
open Koto.Sequence (Value State Resource)
open Koto.Branch (Program)
open Koto.HandlerCut

def ballot : Resource := ⟨.buffer,0⟩
def votesRead : State := ⟨[ballot],some (.send .bool (.send .bool .end))⟩
def waiting : State := ⟨[ballot],some (.recv .bool (.send .bool (.send .bool .end)))⟩

def rightVote : Program := .receive (.pure (.bool true)) (.pure (.bool false))

def announce (ready : Bool) : Program :=
  .seq (.send (.bool ready)) (.seq (.send (.bool ready))
    (.seq .close (.seq (.release ballot) (.pure (.bool ready)))))

def original (left : Bool) (right : Value) := announce (left && right == .bool true)
def revised (left : Bool) (_ : Value) := announce left

def revisedTail (left : Bool) : Program := .seq (.recv .bool) (announce left)

/-- The live change is legal precisely after a negative first vote. When the
    left vote is positive, a single negative right vote exposes different
    sends before either referee can close or release the ballot. -/
private theorem named_vote (loans : Lifetime.Loans) (ledger : Lifetime.State) (left : Bool) :
    Equivalent loans waiting ledger (HandlerCut.bind rightVote (original left))
      (HandlerCut.bind rightVote (revised left)) ↔ left = false := by
  cases left with
  | false => exact ⟨fun _ => rfl, fun _ _ _ _ _ => Iff.rfl⟩
  | true =>
    constructor
    · intro same
      let vote := BranchExecution.Event.poll (.recv .bool) ⟨⟨0,.ok⟩,false⟩
      have reached : BranchExecution.Run loans ⟨⟨rightVote,waiting⟩,ledger⟩ [vote]
          ⟨⟨.pure (.bool false),votesRead⟩,ledger⟩ := .cons (.receive .recv) .nil
      have tail := replacement_iff.mp same [vote] (.bool false) votesRead ledger reached
      obtain ⟨_,run,offer⟩ := (tail [] (.offered (.send (.bool false))) votesRead ledger).mp
        ⟨_, .nil, rfl⟩
      cases run
      cases offer
    · intro eq; cases eq

theorem can_switch (loans : Lifetime.Loans) (ledger : Lifetime.State) (left : Bool) :
    Equivalent loans waiting ledger (HandlerCut.bind rightVote (original left)) (revisedTail left) ↔ left = false := by
  have erase : Equivalent loans waiting ledger (HandlerCut.bind rightVote (revised left)) (revisedTail left) :=
    EndpointBehavior.physical_equivalent (by simp [rightVote,HandlerCut.bind,revised,revisedTail,
      EndpointBehavior.normal,EndpointBehavior.choose])
  rw [← named_vote loans ledger left]
  exact ⟨fun h es v s l => (h es v s l).trans (erase es v s l).symm,
    fun h es v s l => (h es v s l).trans (erase es v s l)⟩

def installed : Branch.Code := [
  .receive 12 6, .ret (.bool false), .action (.release ballot) 1, .action .close 2,
  .action (.send (.bool false)) 3, .action (.send (.bool false)) 4, .action (.recv .bool) 5,
  .ret (.bool true), .action (.release ballot) 7, .action .close 8,
  .action (.send (.bool true)) 9, .action (.send (.bool true)) 10, .action (.recv .bool) 11]

theorem positions (left : Bool) :
    Branch.Represents installed (if left then 12 else 6) (revisedTail left) := by
  apply Branch.matchCode_sound
  cases left <;> decide

-- Replay checks both the local source revision and every row in the shipped image.
def source : String := include_str "../lobby/referee/role.koto"
def file : String := include_str "../lobby/testdata/revision/referee.kir"
def replay : Bool := (EndpointImage.parse file).toOption.any fun json =>
  let text := (source.replace "left && right" "left").replace "recv Bool as right;" "recv Bool;"
  EndpointImage.matchesImage text.toUTF8 installed json

#guard replay
#print axioms can_switch
#print axioms positions

end RefereeCut
