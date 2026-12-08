import Proof.BufferCapacity
import Proof.QueueWord

/-! A vector of local program positions denotes a reachable FIFO cut exactly
    when the send and receive counts fit every directed queue. -/
namespace Koto.Link.Buffered

abbrev Positions := Nat → Nat

private def decrement (x : Positions) (r : Nat) : Positions :=
  fun i => if i = r then x i - 1 else x i

def slice (x : Positions) : List Turn → List Turn
  | [] => []
  | e :: rest => if x e.actor = 0 then slice x rest else e :: slice (decrement x e.actor) rest

theorem slice_local (i : Nat) (h : List Turn) (x : Positions) :
    localWord i (slice x h) = (localWord i h).take (x i) := by
  induction h generalizing x with
  | nil => simp [slice, localWord]
  | cons e es ih =>
    by_cases actor : i = e.actor
    · subst i
      cases c : x e.actor with
      | zero => simpa [slice, c, localWord, Turn.view] using ih x
      | succ k =>
        simpa [slice, c, localWord, Turn.view, decrement] using
          congrArg (List.cons e.port) (ih (decrement x e.actor))
    · by_cases c : x e.actor = 0
      · simpa [slice, c, localWord, Turn.view, actor] using ih x
      · simpa [slice, c, localWord, Turn.view, actor, decrement] using ih (decrement x e.actor)

private theorem slice_ops (r : Route) (h : List Turn) (x : Positions) :
    operations r (slice x h) = QueueWord.clip (sent r (slice x h)).length
      (received r (slice x h)).length (operations r h) := by
  induction h generalizing x with
  | nil => rfl
  | cons e es ih =>
    by_cases skip : x e.actor = 0
    · cases op : e.operation r with
      | none => simpa [slice, skip, operations, op] using ih x
      | some act =>
        have owner := Turn.operation_owner op
        cases act with
        | put v =>
          change r.1 = e.actor at owner
          have zero : sent r (slice x es) = [] := by
            rw [sent_local, slice_local, show x r.1 = 0 by rw [owner, skip]]
            rfl
          simpa [slice, skip, operations, op, zero, QueueWord.clip] using ih x
        | take v =>
          change r.2 = e.actor at owner
          have zero : received r (slice x es) = [] := by
            rw [received_local, slice_local, show x r.2 = 0 by rw [owner, skip]]
            rfl
          simpa [slice, skip, operations, op, zero, QueueWord.clip] using ih x
    · have rest := ih (decrement x e.actor)
      cases op : e.operation r with
      | none => simpa [slice, skip, operations, sent, received, op] using rest
      | some act =>
        have both := congrArg (List.cons act) rest
        cases act <;> simpa [slice, skip, operations, sent, received, op, QueueWord.clip] using both

private theorem slice_legal {n} (h : List Turn) (ok : h.all (Turn.legal n) = true) (x) :
    (slice x h).all (Turn.legal n) = true := by
  induction h generalizing x with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases c : x e.actor = 0 <;> simp only [slice, c, ite_true, ite_false, List.all_cons, one,
      Bool.true_and] <;> exact ih rest _

def sentAt (h : List Turn) (x : Positions) (r : Route) :=
  outgoing r.2 ((localWord r.1 h).take (x r.1))

def receivedAt (h : List Turn) (x : Positions) (r : Route) :=
  incoming r.1 ((localWord r.2 h).take (x r.2))

def CutFits (cap : Capacity) (q : Queues) (h : List Turn) (x : Positions) : Prop :=
  ∀ r, let sentCount := (sentAt h x r).length
       let receivedCount := (receivedAt h x r).length
       receivedCount ≤ (q r).length + sentCount ∧
         (q r).length + sentCount ≤ receivedCount + cap r

private theorem slice_sent (r : Route) (h : List Turn) (x) :
    sent r (slice x h) = sentAt h x r := by rw [sent_local, slice_local]; rfl

private theorem slice_received (r : Route) (h : List Turn) (x) :
    received r (slice x h) = receivedAt h x r := by rw [received_local, slice_local]; rfl

private theorem counts_le (h : List Turn) (r : Route) (x : Positions) :
    (sent r (slice x h)).length ≤ (QueueWord.writes (operations r h)).length ∧
    (received r (slice x h)).length ≤ (QueueWord.reads (operations r h)).length := by
  rw [writes_operations, reads_operations, slice_sent, slice_received, sent_local, received_local]
  constructor
  · exact (List.IsPrefix.filterMap _ (List.take_prefix (x r.1) (localWord r.1 h))).length_le
  · exact (List.IsPrefix.filterMap _ (List.take_prefix (x r.2) (localWord r.2 h))).length_le

/-- Filter a complete reference in its original order. The two bounds on
    each route suffice, regardless of how many local positions were chosen. -/
theorem run_slice {cap} {s f : Room n} (ref : Run cap s h f) (x : Positions)
    (fits : CutFits cap s.queues h x) : ∃ u, Run cap s (slice x h) u := by
  obtain ⟨legal, wire, roles⟩ := (run_iff ..).mp ref
  have perQueue (r : Route) :
      ∃ u, QueueWord.replay (cap r) (s.queues r) (operations r (slice x h)) = some u := by
    obtain ⟨hm, hn⟩ := counts_le h r x
    have bounds := fits r
    rw [← slice_sent, ← slice_received] at bounds
    rw [slice_ops]
    exact QueueWord.clip_feasible (drain_iff.mp wire r) _ _ hm hn bounds.1 bounds.2
  have perRole (i : Fin n) : ∃ u, replayPorts (s.roles i) (localWord i (slice x h)) = some u := by
    rw [slice_local]
    have full := roles i
    rw [← List.take_append_drop (x i) (localWord i h), replayPorts_append] at full
    obtain ⟨u, step, _⟩ := Option.bind_eq_some_iff.mp full
    exact ⟨u, step⟩
  exact ⟨⟨fun i => (perRole i).choose, fun r => (perQueue r).choose⟩,
    (run_iff ..).mpr ⟨slice_legal h legal x, drain_iff.mpr (fun r => (perQueue r).choose_spec),
      fun i => (perRole i).choose_spec⟩⟩

theorem cut_iff {cap} {s f : Room n} (ref : Run cap s h f) (fit : Fits cap s.queues) (x : Positions) :
    (∃ w u, Run cap s w u ∧ ∀ i, localWord i w = (localWord i h).take (x i)) ↔
        CutFits cap s.queues h x := by
  constructor
  · rintro ⟨w, u, run, projected⟩ r
    have eq := congrArg List.length (balance ((run_iff ..).mp run).2.1 r)
    rw [sent_local, received_local, projected, projected] at eq
    simp only [List.length_append] at eq
    have within := run_fits run fit r
    change _ ≤ _ ∧ _ ≤ _
    simp only [sentAt, receivedAt]
    omega
  · intro valid
    obtain ⟨u, run⟩ := run_slice ref x valid
    exact ⟨_, u, run, fun i => slice_local i h x⟩

end Koto.Link.Buffered
