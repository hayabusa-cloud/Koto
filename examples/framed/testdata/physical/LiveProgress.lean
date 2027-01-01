-- Appended after Live.lean for a recording with both partial histories.
namespace Live
open Koto.Port Koto.Port.Tournament Koto.Port.Tournament.Regroup

def collecting : Regroup.Change := ⟨opening, initial.old, bidPast⟩
def distributing : Regroup.Change := ⟨paused, proposed.next, awardPast⟩
def result := Phase.award proposed.award.val

-- Independently replay the full chronological observations. Each snapshot
-- must name exactly the exchanges that committed, with multiplicity.
theorem positions :
    (∀ n, advance .bid opening n bidPositions = schedule .bid { collecting with next := n }) ∧
    (∀ n, advance result paused n awardPositions = schedule result { distributing with next := n }) := by
  have check :
      Rendezvous.ready Hop.ends bidPast (active .bid opening) ∧
      bidPast.Perm ((active .bid opening).filter bidPositions.used) ∧
      Rendezvous.ready Hop.ends awardPast (active result paused) ∧
      awardPast.Perm ((active result paused).filter awardPositions.used) := by decide +kernel
  exact ⟨fromPositions check.1 check.2.1,fromPositions check.2.2.1 check.2.2.2⟩

theorem collected :
    schedule .bid collecting = some (bidNow,bidLater) ∧
    opening.north.seats.length = 60 ∧ bidPast.length = 3 ∧ bidNow.length = 121 := by
  rw [show schedule .bid collecting = _ from (positions.1 initial.old).symm]
  decide +kernel

theorem distributed :
    schedule result distributing = some (awardNow,awardLater) ∧
    rebind initial.next paused ∧ paused.north.seats.length = 32 ∧
    awardPast.length = 17 ∧ awardNow.length = 45 ∧ awardLater.length = 62 ∧
    awardPast.length + awardNow.length + awardLater.length = forwarded ∧
    (awardPast.filter fun h => h.child < 64).length = 8 ∧
    awardPast.isPrefixOf (active result paused) = false ∧
    active result paused ≠ active result proposed.next := by
  rw [show schedule result distributing = _ from (positions.2 proposed.next).symm]
  decide +kernel

-- The table check validates the original controllers. The phase checks
-- also account for the partial work already done by those controllers.
theorem histories :
    Rendezvous.Agrees Hop.ends (bidPast ++ bidNow) (active .bid initial.old) ∧
    Rendezvous.Agrees Hop.ends (awardPast ++ awardNow) (active result proposed.next) ∧
    awardLater = waiting result proposed.next ∧
    bidPast.length + bidNow.length + bidLater.length = 2 * opening.relays.length ∧
    awardPast.length + awardNow.length + awardLater.length = 2 * paused.relays.length := by
  obtain ⟨_,bid,_,_,nb⟩ := continued collected.1
  obtain ⟨_,award,_,south,na⟩ := continued distributed.1
  exact ⟨bid,award,south,nb,na⟩

theorem fromOpening :
    Final opening.north.game opening.south.game replies ∧ outcomes.Perm opening.reports := by
  have start := earlier (continued collected.1).1 ((accept_iff initial).mp rerouted.1).1
  exact ⟨(regrouped start replies).mp original,accounted.1.trans (identities start)⟩

#print axioms positions
#print axioms collected
#print axioms distributed
#print axioms histories
#print axioms fromOpening
end Live
