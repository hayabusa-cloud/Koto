import Award
import Traffic

/-! Check a complete linked game in either seating order. The first
twelve events end at the dropped TCP reply. The next twelve end just
before the original owner settles its loan. -/
namespace Koto.Port.Transport.Contest
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def winner := (outcome ports plan messages 0).getD 0
def game : Program := (program routing rows).getD []
def before := wire.take 12
def during := (wire.drop 12).take 12
def cut := (run game (start game) before).getD {pc := []}
def result := (run game cut during).getD {pc := []}
def retiredState := (run game result (wire.drop 24)).getD {pc := []}

private def missing (v : Packet) : Bool :=
  !(cut.consumed.contains v.edge || cut.seen.contains v ||
    (cut.pending ++ cut.arrivals).any fun i => cut.copies[i]? == some v)

private theorem absent (v : Packet) (h : missing v) : ¬ Traffic.covered game cut v := by
  have path : run game (start game) before = some cut := by decide
  simp [missing] at h
  rintro (prior | seen | ⟨i,atI,ok⟩)
  · apply h.1.1
    change (view cut).consumed v.edge
    rw [frontier path]
    obtain ⟨r,row,i,op,hr,hi,past,rfl⟩ := prior
    exact ⟨r,row,i,.receive v,hr,hi,past,v,rfl,rfl⟩
  · exact h.1.2 seen
  · exact atI.elim (fun hi => h.2.1 i hi ok) (fun hi => h.2.2 i hi ok)

/-- The two player receives need distinct packets even when the payloads
coincide. Every interleaving, including one that settles the old loan, pays. -/
theorem copies {es : List Event} {u : State} (path : run game cut es = some u)
    (finish : u.pc = result.pc) : result.copies.length ≤ u.copies.length := by
  let need : List Packet := [⟨2,winner⟩,⟨3,winner⟩]
  have size : result.copies.length = cut.copies.length + need.length := by decide
  rw [size]
  apply Traffic.minimum path need (by decide)
  intro v hv
  rw [finish]
  simp [need] at hv
  rcases hv with rfl | rfl
  · exact ⟨⟨1,game[1]!,1,_,by decide,by decide,by decide,rfl⟩,absent _ (by decide)⟩
  · exact ⟨⟨2,game[2]!,1,_,by decide,by decide,by decide,rfl⟩,absent _ (by decide)⟩

/-- Check the recorded winner, the derived continuation and the actual
return of the first buffer after both clients have their answers. -/
theorem played :
    program routing rows = some game ∧
    (winner = 1 ∨ winner = 2) ∧ messages[0]? = some (some winner) ∧
    outcome ports plan messages 0 = some winner ∧
    outcome ports plan messages 1 = some winner ∧ outcome ports plan messages 2 = some winner ∧
    run game (start game) before = some cut ∧
    Capacity.resume game cut (during.filterMap observe) = some (during,result) ∧
    run game cut during = some result ∧
    before.getLast? = some (.drop 2) ∧ wire.drop 24 = [.settle 2,.call 0] ∧
    run game result (wire.drop 24) = some retiredState ∧
    retiredState.loans = [] ∧ retiredState.pc = [7,3,3] ∧
    cut.loans = [(2,1)] ∧ result.loans = cut.loans ∧ result.pc = [6,3,3] ∧
    result.peak = 2 ∧ result.copies.length = cut.copies.length + 2 := by decide

/-- Every schedule reaching the same positions pays at least as much
traffic. The peak bound applies while retaining the original loan. -/
theorem optimal {es : List Event} {u : State} (path : run game cut es = some u)
    (finish : u.pc = result.pc) :
    result.copies.length ≤ u.copies.length ∧ (u.loans = cut.loans → result.peak ≤ u.peak) := by
  have prefixOk : run game (start game) before = some cut := by decide
  have replay : Capacity.resume game cut (during.filterMap observe) = some (during,result) := by decide
  obtain ⟨_,_,_,_,least⟩ := Capacity.resume_optimal prefixOk replay
  exact ⟨copies path finish, least es u path finish⟩

end Koto.Port.Transport.Contest
#print axioms Koto.Port.Transport.Contest.played
#print axioms Koto.Port.Transport.Contest.optimal
