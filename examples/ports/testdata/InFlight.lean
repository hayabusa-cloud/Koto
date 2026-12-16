import Pending

/-! A replacement can start before either old number has retired. -/
namespace InFlight
open Koto.Port.Cut.Handoff
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

/-- Each receipt leaves one reply with its move unknown. All four rows
    are necessary inputs to the shared decoder problem. -/
theorem survivors :
    traffic.indices pairing = [0,1,2,3] ∧
    ∀ r, r ∈ Transfer.oldRows sites batch ↔ ∃ x i, (∃ stock, Receipts.Run traffic.events stock ∧ stock x) ∧
      Receipts.message traffic.events x = some i ∧ traffic.messages[i]? = some r :=
  ⟨by decide +kernel, possible⟩

theorem capacity : solution.map Prod.fst = some 4 := by decide +kernel

/-- A fresh sender sees the same move in rows 1 and 4. Only the old
    reply has number 0. The receiver never needs the sending rule. -/
theorem overlap : views.stored 1 = views.stored 4 ∧
    views.known 1 = views.known 4 ∧ views.target 1 ≠ views.target 4 ∧
    batch.pending 1 = none ∧ batch.pending 4 = some 0 := by decide +kernel

/-- Move the second outstanding name to the end of the 32-bit range.
    Reusing 0 looks safe on the first turn but fails on the fourth. -/
def wide : Mixed (Fin 8) :=
  { transfer with pending := fun x => (batch.pending x).map (· * 4294967295) }

theorem sparse : (wide.solve (List.finRange 8)).map (fun (k,f) =>
    (k,f 4,f 6,(wide.fresh (List.finRange 8)).all fun x => f x < 8)) =
      some (4294967296,0,4294967295,true) := by decide +kernel

theorem delivery : ∃ f, solution = some (4,f) ∧
    (∀ m g, transfer.Fits m g → 4 ≤ m) ∧
    (∀ x, Transfer.deliverMixed sites batch f x (fun s => (s.machine x).bank) =
      some (views.target x)) ∧
    ∀ x c, batch.pending x = some c →
      (views.receiver (List.finRange _) f).lookup (views.known x,c) = some (views.target x) := by
  have total := capacity
  cases eq : solution with
  | none => simp [eq] at total
  | some pair =>
    obtain ⟨k,f⟩ := pair
    simp [eq] at total
    subst k
    exact ⟨f,rfl,(optimalMessage eq).2.1,delivered eq,delayed eq⟩

/-- The cut supplies enough evidence to change reports without draining
    either reply. Every continuation then agrees with replay. -/
theorem changeAtCut :
    ∃ v, change.restore monitor (monitor.run traffic.events) = some v ∧
      ∀ later : Receipts.History,
        later.foldl change.layout.step v = change.layout.run (traffic.events ++ later) := by
  have ok : (change.restore monitor (monitor.run traffic.events)).isSome = true := by decide +kernel
  obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp ok
  have h := Receipts.Layout.admissible exactLayout
  exact ⟨v,found,Receipts.Extension.continues exactExtension h.1.1 h.2 found⟩

open Receipts in
/-- The first pair may report several retirements together. A successful
    menu change then agrees with replay of each individual receipt. -/
theorem changeAfterReports {past : History} {n : Nat} {v : Table}
    (before : past.all monitor.admits = true)
    (found : change.restore monitor (monitor.stepN (monitor.run past) (.retire [0,1]) (n+1)) = some v)
    (later : History) :
    later.foldl change.layout.step v =
      change.layout.run (past ++ List.replicate (n+1) (.retire [0,1]) ++ later) := by
  have verified := (Layout.admissible exactLayout).1.1
  have known : monitor.admits (.retire [0,1]) = true := by decide
  have valid : (past ++ List.replicate (n+1) (TrafficEvent.retire [0,1])).all monitor.admits = true := by
    simp [before,known]
  have ok : (monitor.stepN (monitor.run past) (.retire [0,1]) (n+1)).ok = true := by
    simp only [Extension.restore] at found
    split at found
    · next p => exact (Bool.and_eq_true_iff.mp p).1
    · contradiction
  have batch := Layout.updateN verified before (Layout.represents verified before) known (n+1)
  have replay := Layout.represents verified valid
  have good := batch.1.symm.trans ok
  have eq : monitor.stepN (monitor.run past) (.retire [0,1]) (n+1) =
      monitor.run (past ++ List.replicate (n+1) (.retire [0,1])) := by
    refine Eq.trans ?_ (Layout.rebuild valid).symm
    rw [replay.1,← batch.1]
    refine congrArg (Table.mk _) (List.map_congr_left fun j mem => ?_)
    exact (Layout.read_build _ _ mem).symm.trans ((batch.2 good j mem).trans (replay.2 good j mem).symm)
  rw [eq] at found
  exact Extension.continues exactExtension verified valid found later

open Receipts in
/-- All 64 reports concern class 0. The new worker can take over while
    the reply from class 2 is still in flight. -/
theorem countedHandoff :
    let issued : History := List.replicate 64 (.send 0) ++ [.send 2]
    ∃ v, change.restore monitor (monitor.stepN (monitor.run issued) (.retire [0,1]) 64) = some v ∧
      ∀ later : History, later.foldl change.layout.step v =
        change.layout.run (issued ++ List.replicate 64 (.retire [0,1]) ++ later) := by
  intro issued
  have hit : (change.restore monitor (monitor.stepN (monitor.run issued) (.retire [0,1]) 64)).isSome = true := by
    decide +kernel
  obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp hit
  exact ⟨v,found,changeAfterReports (n := 63) (by decide +kernel) found⟩

private def left : Receipts.History := [.send 0,.send 1]
private def right : Receipts.History := left ++ [.send 0,.retire [0,1]]
private def probe : Receipts.History := [.retire [0],.retire [0]]

/-- The original table cannot always answer a later, more precise question.
    Only the second history can leave two copies of class zero. -/
theorem obstruction :
    monitor.run left = monitor.run right ∧
    (change.restore monitor (monitor.run left)).isSome = false ∧
    (change.layout.run (left ++ probe)).ok = false ∧
    (change.layout.run (right ++ probe)).ok = true := by
  refine ⟨?_,by decide +kernel⟩
  let row := (Receipts.Cell.nil.issue 0).issue 1
  let extra : Receipts.Cell := ⟨2,(row.issue 0).bits⟩
  have eq : row = extra := by
    refine Receipts.Cell.ext rfl fun i => ?_
    change row.bits i = (row.bits i || (i == 0))
    by_cases e : i = 0
    · subst i
      rfl
    · simp [e]
  change (⟨true,[row,Receipts.Cell.nil,row]⟩ : Receipts.Table) =
    ⟨true,[extra,Receipts.Cell.nil,extra]⟩
  rw [eq]

/-- No total answer based only on the old monitor can pass this probe
    on every admitted prefix. -/
theorem noTotalAnswer :
    ¬ ∃ answer : Receipts.Table → Bool, ∀ h : Receipts.History,
      h.all monitor.admits = true → (monitor.run h).ok = true →
      answer (monitor.run h) = (change.layout.run (h ++ probe)).ok := by
  rintro ⟨answer,correct⟩
  obtain ⟨eq,_,a,b⟩ := obstruction
  have l := correct left (by decide +kernel) (by decide +kernel)
  have r := correct right (by decide +kernel) (by decide +kernel)
  rw [eq,r,a,b] at l
  contradiction

#print axioms changeAtCut
#print axioms changeAfterReports
#print axioms countedHandoff
#print axioms obstruction
#print axioms noTotalAnswer

#print axioms survivors
#print axioms capacity
#print axioms overlap
#print axioms sparse
#print axioms delivery
end InFlight
