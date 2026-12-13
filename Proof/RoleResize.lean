import Proof.RoleFIFO

/-! Change the capacities between committed bits. The old and new orders
    need only meet at the current local positions and FIFO contents. -/
namespace Koto.Role.FIFO
open Link Link.Buffered

variable {n : Nat} {c d : Capacity} {q u : Queues} {w : List Turn}

private theorem permitted {e : Turn} (step : drive c q e = some u) : Permit c q e := by
  cases e with
  | localAction | recv => trivial
  | send a b v =>
    have edge := (drive_iff.mp step) (a,b)
    simp [Turn.operation,Turn.request,serve] at edge
    exact edge.1

private theorem reroute {e : Turn} (step : drive c q e = some u) (fit : Permit d q e) :
    drive d q e = some u := by
  cases e with
  | localAction | recv => exact step
  | send a b v =>
    have old : (q (a,b)).length < c (a,b) := permitted step
    change (q (a,b)).length < d (a,b) at fit
    simpa [drive,Turn.request,serve,old,fit] using step

private theorem enlarge (wire : drain c q w = some u) (more : ∀ r, c r ≤ d r) :
    drain d q w = some u := by
  induction w generalizing q with
  | nil => exact wire
  | cons e rest ih =>
    obtain ⟨mid,first,tail⟩ := Option.bind_eq_some_iff.mp wire
    refine Option.bind_eq_some_iff.mpr ⟨mid,reroute first ?_,ih tail⟩
    cases e with
    | localAction | recv => trivial
    | send a b v => exact Nat.lt_of_lt_of_le (permitted first) (more (a,b))

private theorem constrain (wire : drain c q w = some u)
    (fits : (drain d (forget q) (w.map erase)).isSome = true) :
    drain d q w = some u := by
  induction w generalizing q with
  | nil => exact wire
  | cons e rest ih =>
    obtain ⟨mid,first,tail⟩ := Option.bind_eq_some_iff.mp wire
    obtain ⟨_,valid⟩ := Option.isSome_iff_exists.mp fits
    obtain ⟨_,head,_⟩ := Option.bind_eq_some_iff.mp valid
    have permit : Permit d q e := by
      have allowed := permitted head
      cases e with
      | send => simpa [Permit,forget,erase] using allowed
      | recv | localAction => trivial
    have moved := reroute first permit
    refine Option.bind_eq_some_iff.mpr ⟨mid,moved,ih tail ?_⟩
    simpa [drain,forget_drive moved] using fits

/-- A cut can be reproduced under the new layout by rescheduling its
    operations. The proof never asks the host to perform this replay. -/
private theorem recover {ref : List Turn} {s f : Room n}
    (plan : Buffered.Run d s ref f) (clear : s.queues = empty)
    (legal : w.all (Turn.legal n) = true) (wire : drain c empty w = some q)
    (order : ∀ i : Fin n, (localWord i w).IsPrefix (localWord i ref))
    (fit : Fits d q) :
    ∃ v t, Buffered.Run d s v t ∧ t.queues = q ∧
      ∀ i : Fin n, localWord i v = localWord i w := by
  let x (i : Nat) := (localWord i w).length
  have localCut (i : Nat) : (localWord i ref).take (x i) = localWord i w := by
    by_cases hi : i < n
    · obtain ⟨z,hz⟩ := order ⟨i,hi⟩
      change localWord i w ++ z = localWord i ref at hz
      rw [← hz]
      simp [x]
    · simp [x,outside legal i hi]
  have valid : CutFits d s.queues ref x := by
    intro r
    obtain ⟨a,b⟩ := r
    have balanceAt := congrArg List.length (balance wire (a,b))
    have bound := fit (a,b)
    simp only [sent_local,received_local,empty,List.nil_append,List.length_append] at balanceAt
    simp only [sentAt,receivedAt,localCut,clear,empty,List.length_nil]
    omega
  obtain ⟨v,t,path,positions⟩ := (cut_iff plan (by simp [Fits,clear,empty]) x).mpr valid
  have same (i : Nat) : localWord i v = localWord i w := (positions i).trans (localCut i)
  refine ⟨v,t,path,?_,fun i => same i⟩
  funext r
  obtain ⟨a,b⟩ := r
  rw [queue_after ((run_iff ..).mp path).2.1,queue_after wire,clear,sent_local,received_local,
    same,same,sent_local,received_local]

variable {ms : Fin n → Member}

/-- Preserve all previously committed bits under a capacity change. The
    larger pointwise envelope bounds the complete history for the proof.
    Only the suffix runs at the new widths from the actual undelivered bits. -/
theorem resize (ok : ∀ i, Checked (ms i)) (next : CanReturn d (room (words ms)))
    (k : Nat) (past : Trace c ms empty (fun _ => 0) w)
    (wire : drain c empty w = some q) (fit : Fits d q)
    (order : ∀ i : Fin n,
      (localWord i (w.map erase)).IsPrefix ((copies (ms i).slots k).map marker)) :
    ∃ tail, drain d q tail = some empty ∧ Executes (fun r => max (c r) (d r)) ms k (w ++ tail) := by
  obtain ⟨h,one⟩ := schedule_iff.mp next
  have plan := repeat_schedule one k
  have valid : (w.map erase).all (Turn.legal n) = true := by rw [legal_erase]; exact past.1
  have shadow : drain c empty (w.map erase) = some (forget q) := forget_drain wire
  have fits : Fits d (forget q) := fun r => by simpa [forget] using fit r
  obtain ⟨v,t,path,same,positions⟩ := recover plan.path rfl valid shadow
    (fun i => by rw [plan.2.2 i]; exact order i) fits
  obtain ⟨z,finish,_,localEq⟩ := complete_prefix path plan.path
    (Buffered.stopped_of_returns (fun _ => rfl))
  obtain ⟨later,wireZ,_⟩ := (run_iff ..).mp finish
  rw [same] at wireZ
  let bound : Capacity := fun r => max (c r) (d r)
  have combined : Schedule bound (fun i => copies (ms i).slots k) (w.map erase ++ z) := by
    refine ⟨by simp [valid,later],?_,?_⟩
    · rw [drain_append,enlarge (d := bound) shadow (fun _ => Nat.le_max_left _ _)]
      exact enlarge wireZ (fun _ => Nat.le_max_right _ _)
    · intro i
      have eq := (localEq i).trans (plan.2.2 i)
      have sameWords := positions i
      simp only [localWord,List.filterMap_append] at eq sameWords ⊢
      rw [← sameWords]
      exact eq
  obtain ⟨actual,projection,real⟩ := realize ok combined
  have before : drain bound empty w = some q := enlarge wire (fun _ => Nat.le_max_left _ _)
  have past' : Trace bound ms empty (fun _ => 0) w :=
    ⟨past.1,past.2.1,by simp [before],past.2.2.2⟩
  obtain ⟨tail,rfl⟩ := prefix_reflects past' real.trace ⟨z,projection.symm⟩
  have suffix : drain bound q tail = some empty := by
    simpa [drain_append,before] using real.2.2.1
  have rest : tail.map erase = z := List.append_cancel_left ((List.map_append ..).symm.trans projection)
  exact ⟨tail,constrain suffix (by rw [rest,wireZ]; rfl),real⟩

variable {v : List Turn} {xs : Fin n → List Slot} {k : Nat}

private theorem copies_last (a : List Slot) (k : Nat) :
    copies a (k+1) = copies a k ++ a := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    change a ++ copies a (k+1) = (a ++ copies a k) ++ a
    rw [ih,List.append_assoc]

private theorem local_append (a : Nat) (w v : List Turn) :
    localWord a (w ++ v) = localWord a w ++ localWord a v := by
  simp [localWord]

/-- The remaining local programs run on the new widths, even if no
    execution from empty could have put them there using those widths. -/
private theorem remaining (whole : Schedule c xs (w ++ v))
    (wire : drain d q v = some empty) :
    ∃ s : Room n, s.queues = q ∧ Run d s v (room (fun _ => [])) := by
  obtain ⟨legal,_,roles⟩ := (run_iff ..).mp whole.path
  have ends (i : Fin n) : ∃ a, replayPorts a (localWord i v) =
      some ((room (n := n) (fun _ => [])).roles i) := by
    have part := roles i
    rw [local_append,replayPorts_append] at part
    obtain ⟨a,_,rest⟩ := Option.bind_eq_some_iff.mp part
    exact ⟨a,rest⟩
  refine ⟨⟨fun i => (ends i).choose,q⟩,rfl,(run_iff ..).mpr ⟨?_,wire,fun i => (ends i).choose_spec⟩⟩
  exact (Bool.and_eq_true_iff.mp (List.all_append .. ▸ legal)).2

/-- If every member has at least its entire last turn left to play,
    success under fixed new capacities witnesses a turn from empty. -/
theorem last_turn (whole : Schedule c (fun i => copies (xs i) (k+1)) (w ++ v))
    (early : ∀ i : Fin n, (localWord i w).IsPrefix ((copies (xs i) k).map marker))
    (wire : drain d q v = some empty) : ∃ h, Schedule d xs h := by
  obtain ⟨one,plan⟩ := first_turn whole
  obtain ⟨s,rfl,ref⟩ := remaining whole wire
  let x (a : Nat) := (localWord a v).length - (localWord a one).length
  have suffix (a : Nat) :
      localWord a v = (localWord a v).take (x a) ++ localWord a one := by
    by_cases ha : a < n
    · let i : Fin n := ⟨a,ha⟩
      obtain ⟨u,eq⟩ := early i
      have full : localWord i (w ++ v) = (copies (xs i) (k+1)).map marker := whole.2.2 i
      rw [local_append,copies_last,List.map_append,← plan.2.2 i,← eq,List.append_assoc] at full
      have h : localWord a v = u ++ localWord a one := List.append_cancel_left full
      simp [x,h]
    · simp [x,outside plan.1 a ha]
  have balanced (r : Route) :
      (s.queues r).length + (sentAt v x r).length = (receivedAt v x r).length := by
    obtain ⟨a,b⟩ := r
    have total := congrArg List.length (balance wire (a,b))
    have last := congrArg List.length (balance plan.2.1 (a,b))
    rw [sent_local,received_local,suffix a,suffix b] at total
    simp only [sent_local,received_local,empty,List.length_append,List.length_nil,
      outgoing,incoming,List.filterMap_append] at total last
    simp only [sentAt,receivedAt,outgoing,incoming]
    omega
  have fits : CutFits d s.queues v x := fun r => by simp [balanced r]
  obtain ⟨u,path⟩ := run_slice ref x fits
  have clear : u.queues = empty := by
    funext r
    apply List.eq_nil_of_length_eq_zero
    have eq := congrArg List.length (balance ((run_iff ..).mp path).2.1 r)
    obtain ⟨a,b⟩ := r
    have count := balanced (a,b)
    simp only [List.length_append,sent_local,received_local,slice_local] at eq
    simp only [sentAt,receivedAt] at count
    omega
  obtain ⟨tail,done,_,same⟩ := complete_prefix path ref (stopped_of_returns (fun _ => rfl))
  obtain ⟨legal,finish,_⟩ := (run_iff ..).mp done
  rw [clear] at finish
  refine ⟨tail,legal,finish,fun i => ?_⟩
  have localEq := (same i).trans (suffix i)
  rw [local_append,slice_local] at localEq
  exact (List.append_cancel_left localEq).trans (plan.2.2 i)

/-- A fixed layout admits one whole turn beyond the prefix exactly when it
    admits a turn from empty. The new queues must also hold the current bits. -/
theorem resize_iff (ok : ∀ i, Checked (ms i))
    (past : Trace c ms empty (fun _ => 0) w) (wire : drain c empty w = some q)
    (fit : Fits d q) (early : ∀ i : Fin n,
      (localWord i (w.map erase)).IsPrefix ((copies (ms i).slots k).map marker)) :
    (∃ tail, drain d q tail = some empty ∧
        Executes (fun r => max (c r) (d r)) ms (k+1) (w ++ tail)) ↔
      CanReturn d (room (words ms)) := by
  constructor
  · rintro ⟨tail,physical,legal,_,allWire,perRole⟩
    have whole : Schedule (fun r => max (c r) (d r))
        (fun i => copies ((words ms) i) (k+1)) ((w ++ tail).map erase) :=
      ⟨by rw [legal_erase]; exact legal,forget_drain allWire,fun i => (perRole i).1⟩
    rw [List.map_append] at whole
    exact schedule_iff.mpr (last_turn whole early (forget_drain physical))
  · intro fresh
    refine resize ok fresh (k+1) past wire fit fun i => ?_
    rw [copies_last,List.map_append]
    exact (early i).trans (List.prefix_append ..)

end Koto.Role.FIFO
