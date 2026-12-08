import Proof.BufferedLink

/-! Prefixes of the writer and reader of one FIFO channel. -/
namespace Koto.Link.Buffered

open Sequence (Value)

def operations (r : Route) (w : List Turn) : List Operation := w.filterMap (fun e => e.operation r)

namespace QueueWord

def replay (cap : Nat) (q : List Value) : List Operation → Option (List Value)
  | [] => some q
  | op :: rest => (serve cap q (some op)).bind (fun next => replay cap next rest)

def writes (w : List Operation) := w.filterMap fun op =>
  match op with | .put v => some v | .take _ => none

def reads (w : List Operation) := w.filterMap fun op =>
  match op with | .take v => some v | .put _ => none

theorem balance {cap q w t} (run : replay cap q w = some t) :
    q ++ writes w = reads w ++ t := by
  induction w generalizing q with
  | nil => cases run; simp [writes, reads]
  | cons op _ ih =>
    obtain ⟨mid, st, tail⟩ := Option.bind_eq_some_iff.mp run
    have eq := ih tail
    cases op with
    | put v =>
      simp [serve] at st
      rw [← st.2] at eq
      simpa [writes, reads, List.append_assoc] using eq
    | take v =>
      cases q with
      | nil => simp [serve] at st
      | cons x xs => simp [serve] at st; simp_all [writes, reads]

/-- Keep the first `m` enqueues and the first `n` dequeues in their
    original relative order. -/
def clip (m n : Nat) : List Operation → List Operation
  | [] => []
  | .put v :: rest => match m with
    | 0 => clip 0 n rest
    | k + 1 => .put v :: clip k n rest
  | .take v :: rest => match n with
    | 0 => clip m 0 rest
    | k + 1 => .take v :: clip m k rest

private theorem clip_puts (w : List Operation) (m : Nat) :
    clip m 0 w = ((writes w).take m).map Operation.put := by
  induction w generalizing m with
  | nil => simp [clip, writes]
  | cons op rest ih =>
    cases op with
    | put v => cases m <;> simp [clip, writes, ih]
    | take v => simpa [clip, writes] using ih m

private theorem clip_takes (w : List Operation) (n : Nat) :
    clip 0 n w = ((reads w).take n).map Operation.take := by
  induction w generalizing n with
  | nil => simp [clip, reads]
  | cons op rest ih =>
    cases op with
    | take v => cases n <;> simp [clip, reads, ih]
    | put v => simpa [clip, reads] using ih n

private theorem replay_puts {cap q} (vs : List Value) (fit : q.length + vs.length ≤ cap) :
    replay cap q (vs.map Operation.put) = some (q ++ vs) := by
  induction vs generalizing q with
  | nil => simp [replay]
  | cons v vs ih =>
    simp only [List.length_cons] at fit
    have room : q.length < cap := by omega
    simpa [replay, serve, room, List.append_assoc] using ih (q := q ++ [v]) (by simp; omega)

private theorem replay_takes (cap : Nat) (vs tail : List Value) :
    replay cap (vs ++ tail) (vs.map Operation.take) = some tail := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simpa [replay, serve] using ih

/-- For two local prefix lengths of a legal queue history it suffices to
    check the final occupancy. The chosen operations can be replayed in the
    reference order. FIFO content agreement follows from the reference. -/
theorem clip_feasible {cap q t w} (ref : replay cap q w = some t) (m n : Nat)
    (hm : m ≤ (writes w).length) (hn : n ≤ (reads w).length)
    (enough : n ≤ q.length + m) (fits : q.length + m ≤ n + cap) :
    ∃ u, replay cap q (clip m n w) = some u := by
  induction w generalizing q m n with
  | nil =>
    cases m <;> cases n <;> simp_all [clip, replay, writes, reads]
  | cons op rest ih =>
    obtain ⟨mid, st, run⟩ := Option.bind_eq_some_iff.mp ref
    cases n with
    | zero =>
      rw [clip_puts]
      exact ⟨_, replay_puts _ (by simpa [List.length_take, Nat.min_eq_left hm] using fits)⟩
    | succ j =>
      cases m with
      | zero =>
        rw [clip_takes]
        have le : j + 1 ≤ q.length := by omega
        have eq := congrArg (List.take (j+1)) (balance ref)
        rw [List.take_append_of_le_length le, List.take_append_of_le_length hn] at eq
        rw [← eq]
        exact ⟨q.drop (j+1), by simpa using replay_takes cap (q.take (j+1)) (q.drop (j+1))⟩
      | succ k =>
        cases op with
        | put v =>
          simp [serve] at st
          obtain ⟨u, ok⟩ := ih run k (j+1) (by simpa [writes] using hm)
            (by simpa [reads] using hn) (by rw [← st.2]; simp; omega) (by rw [← st.2]; simp; omega)
          exact ⟨u, by simpa [clip, replay, serve, st.1, st.2] using ok⟩
        | take v =>
          cases q with
          | nil => simp [serve] at st
          | cons x xs =>
            simp [serve] at st
            obtain ⟨rfl, rfl⟩ := st
            obtain ⟨u, ok⟩ := ih run (k+1) j (by simpa [writes] using hm)
              (by simpa [reads] using hn) (by simp_all; omega) (by simp_all; omega)
            exact ⟨u, by simpa [clip, replay, serve] using ok⟩

end QueueWord

theorem drain_iff {cap q u w} : drain cap q w = some u ↔
    ∀ r, QueueWord.replay (cap r) (q r) (operations r w) = some (u r) := by
  induction w generalizing q with
  | nil =>
    simp [drain, operations, QueueWord.replay, funext_iff]
  | cons e es ih =>
    have one (r : Route) : QueueWord.replay (cap r) (q r) (operations r (e :: es)) =
        (serve (cap r) (q r) (e.operation r)).bind
          (fun next => QueueWord.replay (cap r) next (operations r es)) := by
      cases op : e.operation r <;> simp [operations, op, QueueWord.replay, serve]
    constructor
    · intro run r
      obtain ⟨mid, st, tail⟩ := Option.bind_eq_some_iff.mp run
      rw [one, (drive_iff.mp st) r]
      exact (ih.mp tail) r
    · intro all
      have components (r : Route) := Option.bind_eq_some_iff.mp (one r ▸ all r)
      let mid := fun r => (components r).choose
      have st : drive cap q e = some mid := drive_iff.mpr (fun r => (components r).choose_spec.1)
      simpa [drain, st] using ih.mpr (fun r => (components r).choose_spec.2)

theorem writes_operations (r : Route) (w : List Turn) :
    QueueWord.writes (operations r w) = sent r w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    cases op : e.operation r with
    | none => simpa [QueueWord.writes, operations, sent, op] using ih
    | some x => cases x <;> simp_all [QueueWord.writes, operations, sent]

theorem reads_operations (r : Route) (w : List Turn) :
    QueueWord.reads (operations r w) = received r w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    cases op : e.operation r with
    | none => simpa [QueueWord.reads, operations, received, op] using ih
    | some x => cases x <;> simp_all [QueueWord.reads, operations, received]

end Koto.Link.Buffered
