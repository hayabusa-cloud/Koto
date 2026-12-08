import Ballots

/-! Run with `sh examples/lobby/ballots.sh` from the repository root. -/
namespace Koto.BallotRing
open Link Link.Buffered FIFOCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

abbrev Desk := Fin 8
def edge (i : Desk) : Route := (i, (i.val + 1) % 8)
def one (i : Desk) : Capacity := fun r => if r = edge i then 5 else 4
def profile (extra : Desk → Bool) : Capacity :=
  fun r => if ∃ i, extra i = true ∧ r = edge i then 5 else 4

def turns (i : Nat) := history.filter (fun e => e.actor == i)
def firstFour := (List.range 8).flatMap (fun i => (turns i).take 4)
def fifth (i : Desk) := firstFour ++ ((turns i).drop 4).take 1
def published (i : Desk) := firstFour ++ (List.range 8).flatMap fun k =>
  ((turns ((i.val + 8 - k) % 8)).drop 4).take 5
def remaining := (List.range 8).flatMap (fun i => (turns i).drop 9)

theorem rotation (i : Desk) : Buffered.Run (one i) start (published i ++ remaining) finish := by
  apply checked_complete
  · revert i; decide
  · revert i; decide
  · revert i; decide

/-- Among all 256 four/five-slot profiles, exactly those with an extra
    slot on at least one ring edge can finish. -/
theorem placements (extra : Desk → Bool) :
    CanReturn (profile extra) start ↔ ∃ i, extra i = true := by
  constructor
  · intro run
    by_cases yes : ∃ i, extra i = true
    · exact yes
    · have eq : profile extra = smaller := by
        funext r
        have none : ¬∃ i, extra i = true ∧ r = edge i := fun ⟨i, e, _⟩ => yes ⟨i, e⟩
        simp [profile, none, smaller, minimum]
      exact (tooSmall (eq ▸ run)).elim
  · rintro ⟨i, yes⟩
    refine ⟨_, finish, run_enlarge (rotation i) ?_, returned, rfl⟩
    intro r
    by_cases same : r = edge i
    · have hit : ∃ k, extra k = true ∧ r = edge k := ⟨i, yes, same⟩
      unfold one profile
      rw [ite_eq_left same, ite_eq_left hit]
      exact Nat.le_refl _
    · simp only [one, ite_eq_right same, profile]
      split <;> decide

def full (i : Desk) := after (one i) start (fifth i)
def late (i : Desk) := after (one i) start (published i)

theorem atFifth (i : Desk) : Buffered.Run (one i) start (fifth i) (full i) :=
  checked_run (by revert i; decide)

theorem cannotMove (i j : Desk) (different : i ≠ j) : ¬ Fits (one j) (full i).queues := by
  intro fit
  have bound : ∀ i j : Desk, i ≠ j →
      one j (edge i) < ((full i).queues (edge i)).length := by decide
  exact (Nat.not_lt_of_ge (fit (edge i))) (bound i j different)

/-- Two singleton placements have distinct finite behaviors already from entry. -/
theorem distinguish (i j : Desk) (different : i ≠ j) :
    ¬ SameBehavior (one i) (one j) start start := by
  intro same
  obtain ⟨s, other⟩ := (same.1 (fifth i)).mp ⟨_, atFifth i⟩
  have bad : ∀ i j : Desk, i ≠ j → accepts (one j) start (fifth i) = false := by decide
  have yes := (accepts_iff start _).mpr ⟨_,other⟩
  simp [bad i j different] at yes

theorem atPublication (i : Desk) : Buffered.Run (one i) start (published i) (late i) :=
  checked_run (by revert i; decide)

private theorem suffix {cap} {s m f : Room n} (first : Buffered.Run cap s w m)
    (whole : Buffered.Run cap s (w ++ z) f) : Buffered.Run cap m z f := by
  induction first with
  | nil => exact whole
  | cons step _ ih =>
    cases whole with
    | cons other rest => cases step.unique other; exact ih rest

theorem outstanding : ∀ i k : Desk, ((late i).queues (edge k)).length = 1 := by decide

/-- Every message left at publication is on one of the eight ring routes.
    Each such route holds exactly one ballot. -/
theorem fitsAfterPublication (i : Desk) (cap : Capacity) :
    Fits cap (late i).queues ↔ ∀ j : Desk, 1 ≤ cap (edge j) := by
  constructor
  · exact fun h j => outstanding i j ▸ h (edge j)
  · intro fits r
    by_cases onRing : ∃ j : Desk, r = edge j
    · obtain ⟨j, rfl⟩ := onRing
      simpa [outstanding] using fits j
    · have used : ∀ i : Desk, (published i).all (fun e => match e with
          | .send a b _ => ((List.finRange 8).map edge).contains (a,b)
          | _ => true) = true := by decide
      have noSend : sent r (published i) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro e mem
        have route := List.all_eq_true.mp (used i) e mem
        cases e with
        | localAction => rfl
        | recv a b v => by_cases eq : (a,b) = r <;> simp [Turn.operation, Turn.request, eq]
        | send a b v =>
          have member : (a,b) ∈ (List.finRange 8).map edge := List.contains_iff_mem.mp route
          obtain ⟨j, _, h⟩ := List.mem_map.mp member
          have ne : (a,b) ≠ r := fun eq => onRing ⟨j, eq.symm.trans h.symm⟩
          simp [Turn.operation, Turn.request, ne]
      have contents := queue_after ((run_iff ..).mp (atPublication i)).2.1 r
      have clear : (late i).queues r = [] := by simpa [start, empty, noSend] using contents
      simp [clear]

/-- Once every ballot has been sent, capacity cannot enable another send.
    All remaining observations and terminal states agree. -/
theorem sameAfterPublication (i : Desk) (cap : Capacity) :
    SameBehavior (one i) cap (late i) (late i) := by
  apply same_after_last_send (suffix (atPublication i) (rotation i)) returned
  intro k j v mem
  obtain ⟨e, inside, view⟩ := List.mem_filterMap.mp mem
  have noWrites : remaining.all (fun e => match e with | .send .. => false | _ => true) = true := by decide
  have notSend := List.all_eq_true.mp noWrites e inside
  cases e with
  | send => cases notSend
  | localAction | recv =>
    unfold Turn.view at view
    split at view <;> cases view

/-- Any four/five-slot profile fits the outstanding ballots at this cut. -/
theorem liveMove (i : Desk) (extra : Desk → Bool) :
    Fits (profile extra) (late i).queues ∧
      SameBehavior (one i) (profile extra) (late i) (late i) := by
  refine ⟨(fitsAfterPublication i _).mpr ?_, sameAfterPublication i _⟩
  intro j
  unfold profile
  split <;> decide

def lastSlots : Placement.Plan := (List.finRange 8).map (fun j => ⟨edge j, 1⟩)

/-- At publication one slot on each ring route is the unique least capacity
    that holds the outstanding ballots and preserves every remaining trace. -/
theorem minimumAtPublication (i : Desk) (cap : Capacity) :
    Fits cap (late i).queues ∧ SameBehavior (one i) cap (late i) (late i) ↔
      Placement.Below (Placement.assigned lastSlots) cap := by
  have fits : Placement.Meets cap lastSlots ↔ ∀ j : Desk, 1 ≤ cap (edge j) := by
    simp [Placement.Meets, lastSlots]
  rw [Placement.assigned_le, fits, fitsAfterPublication]
  exact ⟨And.left, fun h => ⟨h, sameAfterPublication i cap⟩⟩

theorem slotsAtPublication :
    ((List.finRange 8).map (fun i => Placement.assigned lastSlots (edge i))).sum = 8 := by decide

#print axioms minimumAtPublication
#print axioms slotsAtPublication
#print axioms fitsAfterPublication
#print axioms sameAfterPublication
#print axioms placements
#print axioms distinguish
#print axioms cannotMove
#print axioms liveMove
end Koto.BallotRing
