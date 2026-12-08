import Proof.LinkSchedule

/-! A committed FIFO send or receive advances just the endpoint that performs it. -/
namespace Koto.Link.Buffered

open Sequence (Value)

abbrev Route := Nat × Nat
abbrev Queues := Route → List Value
abbrev Capacity := Route → Nat

inductive Operation where
  | put (value : Value)
  | take (value : Value)
  deriving DecidableEq, Repr

inductive Turn where
  | localAction (actor : Nat)
  | send (sender recipient : Nat) (value : Value)
  | recv (sender recipient : Nat) (value : Value)
  deriving DecidableEq, Repr

def Turn.actor : Turn → Nat
  | .localAction r | .send r .. | .recv _ r _ => r

def Turn.port : Turn → Port
  | .localAction _ => .localAction
  | .send _ r v => .send r v
  | .recv r _ v => .recv r v

def Turn.view (r : Nat) (e : Turn) : Option Port :=
  if r = e.actor then some e.port else none

def Turn.legal (n : Nat) : Turn → Bool
  | .localAction r => r < n
  | .send a b _ | .recv a b _ => a < n && b < n && a != b

def Turn.request : Turn → Option (Route × Operation)
  | .localAction _ => none
  | .send a b v => some ((a,b), .put v)
  | .recv a b v => some ((a,b), .take v)

def Turn.operation (e : Turn) (r : Route) : Option Operation := do
  let (edge, op) ← e.request
  if edge = r then some op else none

def serve (bound : Nat) (q : List Value) : Option Operation → Option (List Value)
  | none => some q
  | some (.put v) => if q.length < bound then some (q ++ [v]) else none
  | some (.take v) => match q with
    | [] => none
    | x :: rest => if x = v then some rest else none

def drive (cap : Capacity) (q : Queues) (e : Turn) : Option Queues := do
  match e.request with
  | none => return q
  | some (r, op) =>
    let next ← serve (cap r) (q r) (some op)
    return fun i => if i = r then next else q i

theorem drive_iff {cap q e t} :
    drive cap q e = some t ↔ ∀ r, serve (cap r) (q r) (e.operation r) = some (t r) := by
  cases h : e.request with
  | none =>
    simp [drive, Turn.operation, h, serve, funext_iff]
  | some req =>
    rcases req with ⟨edge,op⟩
    cases atEdge : serve (cap edge) (q edge) (some op) with
    | none =>
      constructor
      · simp [drive, h, atEdge]
      · intro all
        have bad := all edge
        simp [Turn.operation, h, atEdge] at bad
    | some result =>
      constructor
      · intro eq r
        simp [drive, h, atEdge] at eq
        subst t
        by_cases hr : r = edge
        · subst r; simp [Turn.operation, h, atEdge]
        · simp [Turn.operation, h, hr, Ne.symm hr, serve]
      · intro all
        simp [drive, h, atEdge]
        funext r
        by_cases hr : r = edge
        · subst r; simpa [Turn.operation, h, atEdge] using all edge
        · simpa [Turn.operation, h, hr, Ne.symm hr, serve] using all r

structure Room (n : Nat) where
  roles : Network n
  queues : Queues

def localStep (c : Endpoint) : Option Port → Option Endpoint
  | none => some c
  | some p => tick c p

structure Step (cap : Capacity) {n : Nat} (s : Room n) (e : Turn) (t : Room n) : Prop where
  legal : e.legal n = true
  role : ∀ i : Fin n, localStep (s.roles i) (e.view i) = some (t.roles i)
  wire : drive cap s.queues e = some t.queues

abbrev Run (cap : Capacity) {n} := Concurrent.Path (@Step cap n)
def Stopped (cap : Capacity) {n} (s : Room n) : Prop := ∀ e t, ¬ Step cap s e t

def localWord (i : Nat) (w : List Turn) : List Port := w.filterMap (Turn.view i)

def drain (cap : Capacity) (q : Queues) : List Turn → Option Queues
  | [] => some q
  | e :: es => (drive cap q e).bind (fun next => drain cap next es)

private theorem replay_cons (i : Nat) (c : Endpoint) (e : Turn) (es : List Turn) :
    replayPorts c (localWord i (e :: es)) =
      (localStep c (e.view i)).bind (fun t => replayPorts t (localWord i es)) := by
  cases h : e.view i <;> simp [localStep, localWord, replayPorts, h]

/-- An ordered word runs exactly when its endpoints and its directed queues
    can replay their own actions. Each receive checks the actual head value. -/
theorem run_iff {n} (cap : Capacity) (s t : Room n) (w : List Turn) :
    Run cap s w t ↔ w.all (Turn.legal n) = true ∧ drain cap s.queues w = some t.queues ∧
      ∀ i : Fin n, replayPorts (s.roles i) (localWord i w) = some (t.roles i) := by
  constructor
  · intro run
    induction run with
    | nil => exact ⟨rfl, rfl, fun _ => rfl⟩
    | cons step _ ih =>
      exact ⟨by simp [step.legal, ih.1], by simpa [drain, step.wire] using ih.2.1,
        fun i => by simpa [replay_cons, step.role i] using ih.2.2 i⟩
  · induction w generalizing s with
    | nil =>
      rintro ⟨_, queues, roles⟩
      have hq : s.queues = t.queues := Option.some.inj queues
      have hr : s.roles = t.roles := funext (fun i => Option.some.inj (roles i))
      cases s; cases t; simp_all
      exact .nil
    | cons e es ih =>
      rintro ⟨legal, queues, roles⟩
      obtain ⟨q, wire, rest⟩ := Option.bind_eq_some_iff.mp queues
      have perRole (i : Fin n) := Option.bind_eq_some_iff.mp (replay_cons i (s.roles i) e es ▸ roles i)
      let mid : Room n := ⟨fun i => (perRole i).choose, q⟩
      obtain ⟨first, remaining⟩ := Bool.and_eq_true_iff.mp legal
      exact .cons (t := mid) ⟨first, fun i => (perRole i).choose_spec.1, wire⟩
        (ih mid ⟨remaining, rest, fun i => (perRole i).choose_spec.2⟩)

def sent (r : Route) (w : List Turn) : List Value :=
  w.filterMap fun e => match e.operation r with | some (.put v) => some v | _ => none

def received (r : Route) (w : List Turn) : List Value :=
  w.filterMap fun e => match e.operation r with | some (.take v) => some v | _ => none

def outgoing (peer : Nat) (word : List Port) : List Value :=
  word.filterMap fun p => match p with
    | .send to v => if to = peer then some v else none
    | _ => none

def incoming (peer : Nat) (word : List Port) : List Value :=
  word.filterMap fun p => match p with
    | .recv fromRole v => if fromRole = peer then some v else none
    | _ => none

theorem sent_local (a b : Nat) (w : List Turn) : sent (a,b) w = outgoing b (localWord a w) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | localAction i => by_cases h : a = i <;> simp [sent, outgoing, localWord, Turn.operation,
        Turn.request, Turn.view, Turn.actor, Turn.port, h] at ih ⊢ <;> exact ih
    | send i j v | recv i j v =>
      by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hj : a = j <;>
        simp_all [sent, outgoing, localWord, Turn.operation, Turn.request, Turn.view,
          Turn.actor, Turn.port, eq_comm]

theorem received_local (a b : Nat) (w : List Turn) : received (a,b) w = incoming a (localWord b w) := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | localAction i => by_cases h : b = i <;> simp [received, incoming, localWord, Turn.operation,
        Turn.request, Turn.view, Turn.actor, Turn.port, h] at ih ⊢ <;> exact ih
    | send i j v | recv i j v =>
      by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hi : b = i <;>
        simp_all [received, incoming, localWord, Turn.operation, Turn.request, Turn.view,
          Turn.actor, Turn.port, eq_comm]

/-- Reads remove an ordered prefix of the old contents followed by writes. -/
theorem balance {cap q t w} (run : drain cap q w = some t) (r : Route) :
    q r ++ sent r w = received r w ++ t r := by
  induction w generalizing q with
  | nil => cases run; simp [sent, received]
  | cons e es ih =>
    obtain ⟨mid, step, rest⟩ := Option.bind_eq_some_iff.mp run
    have eq := ih rest
    have atEdge := (drive_iff.mp step) r
    cases op : e.operation r with
    | none =>
      simp [op, serve] at atEdge
      simpa [sent, received, op, atEdge] using eq
    | some op' =>
      cases op' with
      | put v =>
        simp only [op, serve] at atEdge
        split at atEdge
        · rw [← Option.some.inj atEdge] at eq
          simpa [sent, received, op, List.append_assoc] using eq
        · contradiction
      | take v =>
        cases head : q r with
        | nil => simp [op, serve, head] at atEdge
        | cons x xs =>
          simp only [op, serve, head] at atEdge
          split at atEdge <;> simp_all [sent, received]

/-- The same future word reaching the same final queues determines every
    initial queue, even when some messages were already in flight. -/
theorem initial_queues_unique {cap cap' q q' t w}
    (h : drain cap q w = some t) (h' : drain cap' q' w = some t) : q = q' := by
  funext r
  exact List.append_cancel_right ((balance h r).trans (balance h' r).symm)

theorem queue_after {cap q t w} (run : drain cap q w = some t) (r : Route) :
    t r = (q r ++ sent r w).drop (received r w).length := by
  rw [balance run r]
  simp

theorem queue_before {cap q t w} (run : drain cap q w = some t) (r : Route) :
    q r = (received r w ++ t r).take ((received r w).length + (t r).length - (sent r w).length) := by
  have eq := balance run r
  have lengths := congrArg List.length eq
  simp only [List.length_append] at lengths
  rw [← eq, show (received r w).length + (t r).length - (sent r w).length = (q r).length by omega]
  simp

def split : Event → List Turn
  | .localAction a => [.localAction a]
  | .wire a b v => [.send a b v, .recv a b v]

def empty : Queues := fun _ => []

private theorem split_view {n} (r : Nat) (e : Event) (legal : e.legal n = true) :
    (split e).filterMap (Turn.view r) = (e.port r).toList := by
  cases e with
  | localAction a =>
    by_cases h : r = a
    · subst r; simp [split, Turn.view, Turn.actor, Turn.port, Event.port]
    · simp [split, Turn.view, Turn.actor, Event.port, h, Ne.symm h]
  | wire a b v =>
    have ne : a ≠ b := by simpa using (Bool.and_eq_true_iff.mp legal).2
    by_cases ha : r = a
    · subst r; simp [split, Turn.view, Turn.actor, Turn.port, Event.port, ne]
    · by_cases hb : r = b
      · subst r; simp [split, Turn.view, Turn.actor, Turn.port, Event.port, ha, ne]
      · simp [split, Turn.view, Turn.actor, Event.port, ha, hb, Ne.symm ha, Ne.symm hb]

theorem split_localWord (r : Nat) (h : List Event) (legal : h.all (Event.legal n) = true) :
    localWord r (h.flatMap split) = ports r h := by
  induction h with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp legal
    simp only [localWord, List.flatMap_cons, List.filterMap_append, split_view r e first]
    change (e.port r).toList ++ localWord r (es.flatMap split) = _
    rw [ih rest]
    cases p : e.port r <;> simp [ports, p]

/-- Realize each synchronized event by an enqueue immediately followed by
    its dequeue. One slot on each used directed edge suffices for this run. -/
theorem of_synchronous {n cap} {s f : Network n} (ref : Link.Run s h f)
    (room : ∀ a b v, Event.wire a b v ∈ h → 0 < cap (a,b)) :
    Run cap ⟨s, empty⟩ (h.flatMap split) ⟨f, empty⟩ := by
  obtain ⟨legal, actors⟩ := (compose_iff ..).mp ref
  apply (run_iff ..).mpr
  refine ⟨?_, ?_, fun i => ?_⟩
  · clear actors ref room
    induction h with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp legal
      have tail := ih rest
      cases e <;> simp only [Event.legal] at first <;>
        simp only [List.flatMap_cons, split, List.cons_append, List.nil_append,
          List.all_cons, Turn.legal, first, tail, Bool.and_self]
  · clear actors ref legal
    induction h with
    | nil => rfl
    | cons e es ih =>
      have tail := ih (fun a b v mem => room a b v (List.mem_cons_of_mem _ mem))
      cases e with
      | localAction a => simpa [split, drain, drive, Turn.request] using tail
      | wire a b v =>
        have pos := room a b v List.mem_cons_self
        have clearQueue : (fun i : Route => if i = (a,b) then ([] : List Value)
            else if i = (a,b) then [v] else []) = empty := by
          funext i; by_cases eq : i = (a,b) <;> simp [empty, eq]
        simpa [split, drain, drive, Turn.request, serve, empty, pos, clearQueue] using tail
  · rw [split_localWord i h legal, ← follow_ports]
    exact actors i

end Koto.Link.Buffered
