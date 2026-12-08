import Candidate
import AllReady
import OneAway

/-! Replay with `sh examples/lobby/schedules.sh`. The inputs come from the
    ordinary endpoint image and link commands for the two original rooms. -/
namespace Koto.ClosedReferee
open Link

def throughLeft : List Event → List Event
  | [] => []
  | e :: es => e :: (match e.port 0 with
      | some (.recv ..) => []
      | _ => throughLeft es)

def reached (s : Network n) (w : List Event) : Network n :=
  fun i => (follow i (s i) w).getD (s i)

def candidate (original : Endpoint) : Endpoint :=
  ⟨BranchCertificate.program, BranchCertificate.initial, original.peers⟩

def remainingPorts (right : Bool) : List Port :=
  [.recv 2 (.bool right), .send 1 (.bool right), .send 2 (.bool right),
   .localAction, .localAction]

namespace Ready
open AllReady
abbrev before := throughLeft history
abbrev afterVote := history.drop before.length
abbrev room := reached startNetwork before
def referee := (follow 0 (candidate start0) before).get (by decide)

example : before ++ afterVote = history := by decide
example : ports 0 before = [.recv 1 (.bool true)] := by decide
example : ports 0 afterVote = remainingPorts true := by decide
example : referee.state = (room 0).state ∧ referee.peers = (room 0).peers := by decide
theorem reachedCut : Link.Run startNetwork before room := (compose_iff ..).mpr (by decide)
theorem remaining : Link.Run room afterVote endNetwork := (compose_iff ..).mpr (by decide)

theorem canReplace : SameBehavior room (replaceRole room 0 referee) :=
  (replacement_iff remaining stopped 0 referee).mpr (by decide)

-- The two players and their two tables are distinct. Both orders are legal.
def firstBallot : Event := .wire 7 3 (.bool true)
def otherBallot : Event := .wire 9 4 (.bool true)
example : ∃ u, Link.Run startNetwork [firstBallot, otherBallot] u :=
  (possible _).mpr (by decide)
example : ∃ u, Link.Run startNetwork [otherBallot, firstBallot] u :=
  (possible _).mpr (by decide)

-- A nonexistent actor has empty local projections at every real endpoint.
example : ¬ ∃ u, Link.Run startNetwork [.localAction 15] u := by
  intro run
  have legal := ((possible _).mp run).1
  exact Bool.noConfusion legal
end Ready

namespace Split
open OneAway
abbrev before := throughLeft history
abbrev afterVote := history.drop before.length
abbrev room := reached startNetwork before
def referee := (follow 0 (candidate start0) before).get (by decide)

example : before ++ afterVote = history := by decide
example : ports 0 before = [.recv 1 (.bool true)] := by decide
example : ports 0 afterVote = remainingPorts false := by decide
example : referee.state = (room 0).state ∧ referee.peers = (room 0).peers := by decide
theorem reachedCut : Link.Run startNetwork before room := (compose_iff ..).mpr (by decide)
theorem remaining : Link.Run room afterVote endNetwork := (compose_iff ..).mpr (by decide)

theorem cannotReplace : ¬ SameBehavior room (replaceRole room 0 referee) := by
  intro same
  have accepted := (replacement_iff remaining stopped 0 referee).mp same
  exact (by decide : replayPorts referee (ports 0 afterVote) ≠ some (endNetwork 0)) accepted

/-- Changes to other roles cannot repair the old wire history while keeping
    this candidate as the initially installed referee. -/
theorem cannotRepairElsewhere (next : Network 15) (installed : next 0 = candidate start0) :
    ¬ SameBehavior startNetwork next := by
  intro eq
  have alone := (independentReplacements next).mp eq 0
  rw [installed] at alone
  have accepted := (replacement 0 _).mp alone
  exact (by decide : replayPorts (candidate start0) (ports 0 history) ≠ some (endNetwork 0)) accepted
end Split

/-- Even the old referee's state, the candidate's state, and the entire
    local past together cannot decide this change for both rooms. -/
theorem local_past_insufficient :
    ¬ ∃ allow : Endpoint → Endpoint → List Port → Prop,
      (SameBehavior Ready.room (replaceRole Ready.room 0 Ready.referee) ↔
        allow (Ready.room 0) Ready.referee (ports 0 Ready.before)) ∧
      (SameBehavior Split.room (replaceRole Split.room 0 Split.referee) ↔
        allow (Split.room 0) Split.referee (ports 0 Split.before)) := by
  rintro ⟨allow, yes, no⟩
  have sameState : Ready.room 0 = Split.room 0 := by decide
  have sameCandidate : Ready.referee = Split.referee := by decide
  have samePast : ports 0 Ready.before = ports 0 Split.before := by decide
  have verdict := yes.mp Ready.canReplace
  rw [sameState, sameCandidate, samePast] at verdict
  exact Split.cannotReplace (no.mpr verdict)

#print axioms Ready.canReplace
#print axioms Split.cannotReplace
#print axioms Split.cannotRepairElsewhere
#print axioms local_past_insufficient
end Koto.ClosedReferee
