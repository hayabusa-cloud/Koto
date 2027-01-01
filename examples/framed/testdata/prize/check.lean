-- Checked after the generated relocation companion. Seat zero bids and
-- receives first. A noncommitting poll keeps both the seat and the PC.
namespace Prize
open Koto.Framed

inductive Mark where
  | poll (event : Event) (seat dst : Nat) (batch : Flow.Trace)
  | drive (seat : Nat) (batch : Flow.Trace)
  | change (moved : Bool) (dst : Nat)

def polls (ms : List Mark) : List Event :=
  ms.filterMap fun m => match m with
    | .poll e .. => some e
    | _ => none

def image (south : Bool) := if south then New.layout else Old.layout

def turn (seat : Nat) (e : Event) := if e.poll.commit then 1 - seat else seat

def replay (south : Bool) (pc seat : Nat) : List Mark → Bool
  | [] => true
  | .poll e player dst _ :: tail =>
    player == seat && target (image south).code e.poll pc == some (e.offer,dst) &&
      replay south dst (turn seat e) tail
  | .drive .. :: tail => replay south pc seat tail
  | .change true dst :: tail =>
    (table (image south) (image (!south)))[pc]? == some (some dst) && replay (!south) dst seat tail
  | .change false dst :: tail =>
    (table (image south) (image (!south)))[pc]? == some none && pc == dst && replay south pc seat tail

-- The host advances to the other seat only on commitment. Its output
-- log grows once per accepted send, even when the receipt is still live.
def payout (e : Event) : List Nat :=
  if e.poll.commit && (e.offer == 4 || e.offer == 5) then [e.offer - 4] else []

def observed (s : Nat × List Nat) (e : Event) (t : Nat × List Nat) : Prop :=
  t.1 = turn s.1 e ∧ t.2 = s.2 ++ payout e

theorem execution {side : Bool} {pc seat : Nat} {ms : List Mark} (log : List Nat)
    (ok : replay side pc seat ms = true) :
    ∃ m j last, Execution observed Required.contract Required.initial.args
      (image side) pc (seat, log) (polls ms) m j (last, log ++ (polls ms).flatMap payout) := by
  induction ms generalizing side pc seat log with
  | nil =>
    simp only [polls, List.filterMap_nil, List.flatMap_nil, List.append_nil]
    exact ⟨_,_,_,.stop⟩
  | cons mark tail ih =>
    cases mark with
    | poll e player dst _ =>
      simp only [replay, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨m,j,last,run⟩ := ih (log ++ payout e) ok.2
      rw [List.append_assoc] at run
      exact ⟨m,j,last,.poll ok.1.2 ⟨rfl,rfl⟩ run⟩
    | drive => exact ih log ok
    | change moved dst =>
      cases moved <;> simp only [replay, Bool.and_eq_true, beq_iff_eq] at ok
      · exact ih log ok.2
      · obtain ⟨m,j,last,run⟩ := ih log ok.2
        have valid : Certified Required.contract Required.initial.args (image (!side)) := by
          cases side
          · exact New.valid
          · exact Old.valid
        exact ⟨m,j,last,.replace valid ok.1 run⟩

-- Compute the expected words from the graph's committed offers. Neither
-- the provider's word nor its destination is an input to this projection.
def awards (es : List Event) (seat : Nat) : List (Nat × Nat) :=
  (es.flatMap payout).zipIdx.filterMap fun (word,i) =>
    if i % 2 == seat then some (i / 2, word) else none

-- Derive both the contract and the owner prefixes from the same calls.
def Mark.frames (i : Nat) : Mark → Flow.Trace
  | .poll _ seat _ xs | .drive seat xs => if seat == i then xs else []
  | .change .. => []

def trace (ms : List Mark) (i : Nat) := ms.flatMap (Mark.frames i)

def queued (xs : Flow.Trace) := xs.filterMap fun (_,e) => match e with
  | .queued w => some w
  | _ => none

-- The expected recipient follows from the polls alone. The seat tags
-- that select physical events for each owner are unavailable here.
def replies (i seat : Nat) : List Event → List Nat
  | [] => []
  | e :: es => (if seat == i then payout e else []) ++ replies i (turn seat e) es

-- This host admits a complete record during SendBool. Driving an owner
-- between polls can advance a submitted frame but cannot admit another.
def progressOnly (entry : Flow.Key × Flow.Event) : Bool :=
  match entry.2 with
  | .submit .. | .target .. | .notice .. | .debit => true
  | _ => false

def Mark.aligned : Mark → Bool
  | .poll e _ _ xs => queued xs == payout e && match xs with
    | [] | [(_, .borrow), (_, .queued _), (_, .stored false _ _)] => true
    | _ => false
  | .drive seat xs => seat < 2 && xs.all progressOnly
  | .change .. => true

theorem prefix_agreement {side : Bool} {pc seat : Nat} {ms : List Mark}
    (run : replay side pc seat ms) (ok : ms.all Mark.aligned) (n i : Nat) :
    queued (trace (ms.take n) i) = replies i seat (polls (ms.take n)) := by
  induction ms generalizing side pc seat n with
  | nil => simp [trace, queued, replies, polls]
  | cons m tail ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.all_cons, Bool.and_eq_true] at ok
      have append (x y : Flow.Trace) : queued (x ++ y) = queued x ++ queued y := by
        simp [queued]
      rw [List.take_succ_cons]
      change queued (m.frames i ++ trace (tail.take n) i) = _
      rw [append]
      cases m with
      | poll e player dst xs =>
        simp only [replay, Bool.and_eq_true, beq_iff_eq] at run
        have admitted := ok.1
        simp only [Mark.aligned, Bool.and_eq_true, beq_iff_eq] at admitted
        change queued (if player == i then xs else []) ++ _ =
          replies i seat (e :: polls (tail.take n))
        rw [run.1.1, ih run.2 ok.2 n, replies]
        split
        · rw [admitted.1]
        · rfl
      | drive player xs =>
        have progress := ok.1
        simp only [Mark.aligned, Bool.and_eq_true, List.all_eq_true] at progress
        have silent : queued xs = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          rintro ⟨k,e⟩ mem
          have allowed := progress.2 (k,e) mem
          cases e <;> simp [progressOnly] at allowed ⊢
        rw [Mark.frames]
        split
        · rw [silent]; exact ih run ok.2 n
        · exact ih run ok.2 n
      | change moved dst =>
        cases moved <;> simp only [replay, Bool.and_eq_true] at run <;> exact ih run.2 ok.2 n

def accepts (ms : List Mark) : Bool :=
  replay false 0 0 ms && ms.all Mark.aligned &&
    Flow.check 1 (awards (polls ms) 0) false (trace ms 0) &&
    Flow.check 1 (awards (polls ms) 1) false (trace ms 1)

structure Corresponds (ms : List Mark) : Prop where
  accepted : accepts ms = true
  history : ∃ y last, History observed Required.contract (.reading Required.initial.args [])
    (0, []) (polls ms) y (last, (polls ms).flatMap payout)
  agreement : ∀ n i, queued (trace (ms.take n) i) = replies i 0 (polls (ms.take n))
  north : Ticket.SafeCuts 1 (trace ms 0)
  south : Ticket.SafeCuts 1 (trace ms 1)

theorem joint {ms : List Mark} (ok : accepts ms = true) : Corresponds ms := by
  have accepted := ok
  simp only [accepts, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨steps,aligned⟩,north⟩,south⟩ := ok
  obtain ⟨m,j,last,run⟩ := execution [] steps
  obtain ⟨y,_,history⟩ := histories run
  exact ⟨accepted, ⟨y,last,history⟩, prefix_agreement steps aligned,
    Ticket.player north, Ticket.player south⟩

#print axioms prefix_agreement
#print axioms joint

-- With a one-byte header, only a flight past offset zero borrows payload.
def loaned (xs : Flow.Trace) : Bool :=
  xs.any fun (k,_) => match Flow.run 1 .free (Flow.actions xs k) with
    | some (.active a) => 0 < a.offset && a.flight.isSome
    | _ => false

def Blocked (xs : Flow.Trace) : Prop :=
  ∃ k a, let es := Flow.actions xs k
    Flow.run 1 .free es = some (.active a) ∧ 0 < a.offset ∧ a.flight.isSome ∧
    ∀ r, ¬Koto.Lifetime.Clear (Ticket.borrowed r)
      (Ticket.state r (es.foldl Ticket.record []) (Ticket.claim (.active a))).lifetime r

theorem blocked {xs : Flow.Trace} (ok : loaned xs) : Blocked xs := by
  obtain ⟨⟨k,_⟩,_,hit⟩ := List.any_eq_true.mp ok
  dsimp only at hit
  split at hit
  · rename_i a run
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    refine ⟨k,a,run,hit.1,hit.2,?_⟩
    intro r clear
    have h := (Ticket.clear_iff _ _ _).mp clear
    simp [Flow.Phase.loan,hit.2] at h
  · contradiction

def changedUnderLoan (ms : List Mark) : Bool :=
  (List.range ms.length).any fun i => match ms[i]? with
    | some (.change true _) => loaned (trace (ms.take i) 0) && loaned (trace (ms.take i) 1)
    | _ => false

def Witness (ms : List Mark) : Prop :=
  Corresponds ms ∧ ∃ i dst, ms[i]? = some (.change true dst) ∧
    Blocked (trace (ms.take i) 0) ∧ Blocked (trace (ms.take i) 1)

theorem simultaneous {ms : List Mark} (valid : Corresponds ms) (ok : changedUnderLoan ms) :
    Witness ms := by
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp ok
  split at hit
  · rename_i dst eq
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨valid,i,dst,eq,blocked left,blocked right⟩
  · contradiction
