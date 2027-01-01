import Proof.RoleProjection

/-! A joint cut need not be a prefix of any one scheduler's chosen order.
    Each finite recording fixes the sends and the expected receive values.
    Replay with unconstrained receives, then compare all local words. -/
namespace Koto.Role.Cut
open Link (Endpoint Port Event ports replayPorts)
open Link.Buffered (Turn Queues Capacity empty drain localWord Room)

structure Bit where
  send : Bool
  peer : Nat
  value : Bool
  deriving DecidableEq

def Bit.port (m : Bit) : Port :=
  if m.send then .send m.peer (.bool m.value) else .recv m.peer (.bool m.value)

abbrev Words (n : Nat) := Fin n → List Bit

private def program : List Bit → Branch.Program
  | [] => .pure .unit
  | m :: rest => .seq (if m.send then .send (.bool m.value) else .recv .bool) (program rest)

/-- The finite endpoint forgets received values when choosing an order.
    It keeps message direction, peer and the value of every send. -/
def frame (ms : List Bit) : Endpoint :=
  ⟨program ms,⟨[],some (Execution.session (ms.map Bit.send))⟩,ms.map Bit.peer⟩

private theorem tick (m : Bit) (ms : List Bit) :
    Link.tick (frame (m :: ms)) m.port = some (frame ms) := by
  rcases m with ⟨_ | _,j,b⟩ <;> change
    (do
      let peers ← Link.consume _ _ _
      let s ← Sequence.Action.advance _ _
      pure (⟨_,s,peers⟩ : Endpoint)) = _ <;>
    simp [frame,program,Bit.port,Execution.session,Link.consume,Sequence.Action.advance,
      Sequence.Value.type]

private theorem full (ms : List Bit) :
    replayPorts (frame ms) (ms.map Bit.port) = some (frame []) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [List.map_cons,replayPorts,tick]; exact ih

variable {n : Nat} {xs : Words n}

def Rendezvous (xs : Words n) : Prop :=
  ∃ w : List Event, w.all (Event.legal n) = true ∧ ∀ i : Fin n, ports i w = (xs i).map Bit.port

def Buffered (xs : Words n) (width : Nat) : Prop :=
  ∃ (w : List Turn) (q : Queues), w.all (Turn.legal n) = true ∧
    drain (fun _ => width) empty w = some q ∧ ∀ i : Fin n, localWord i w = (xs i).map Bit.port

private def start (xs : Words n) : Link.Network n := fun i => frame (xs i)

private def endAt (xs : Words n) (w : List Event) : Link.Network n :=
  fun i => (Link.follow i (start xs i) w).getD (start xs i)

private def propose (i : Nat) (c : Endpoint) : Option Event :=
  match c.offer with
  | some .localAction => some (.localAction i)
  | some (.send j v) => some (.wire i j v)
  | _ => none

private def ready (s : Link.Network n) (i : Fin n) : Bool :=
  (propose i (s i)).any fun e => e.legal n &&
    (List.finRange n).all fun j => (Link.atRole j (s j) e).isSome

private theorem proposed {s t : Link.Network n} {e} (st : Link.Commit s e t) :
    ∃ i : Fin n, propose i (s i) = some e := by
  cases e with
  | localAction a =>
    let i : Fin n := ⟨a,by simpa [Event.legal] using st.legal⟩
    have act : Link.tick (s i) .localAction = some (t i) := by
      simpa [Link.atRole,Event.port,i] using st.step i
    exact ⟨i,by simp [propose,Link.offer_of_tick act,Port.offer,i]⟩
  | wire a b v =>
    let i : Fin n := ⟨a,by have h := st.legal; simp [Event.legal] at h; exact h.1.1⟩
    have act : Link.tick (s i) (.send b v) = some (t i) := by
      simpa [Link.atRole,Event.port,i] using st.step i
    exact ⟨i,by simp [propose,Link.offer_of_tick act,Port.offer,i]⟩

def maximal (xs : Words n) (w : List Event) : Bool :=
  w.all (Event.legal n) && (List.finRange n).all fun i =>
    (Link.follow i (start xs i) w).isSome && !ready (endAt xs w) i

/-- Any checked maximal interleaving decides the existential question.
    A blocked order or a wrong receive excludes every other order. -/
theorem rendezvous_iff {w} (done : maximal xs w = true) :
    Rendezvous xs ↔ ∀ i : Fin n, ports i w = (xs i).map Bit.port := by
  simp only [maximal,Bool.and_eq_true,List.all_eq_true] at done
  have run : Link.Run (start xs) w (endAt xs w) := by
    refine (Link.compose_iff ..).mpr ⟨List.all_eq_true.mpr done.1, fun i => ?_⟩
    unfold endAt
    have h := (done.2 i (List.mem_finRange i)).1
    cases e : Link.follow i (start xs i) w <;> simp_all
  have stopped : Link.Stopped (endAt xs w) := by
    intro e t st
    obtain ⟨i,hi⟩ := proposed st
    have active : ready (endAt xs w) i = true := by
      simp [ready,hi,st.legal,st.step]
    have none := (done.2 i (List.mem_finRange i)).2
    simp [active] at none
  refine ⟨?_,fun eq => ⟨w,List.all_eq_true.mpr done.1,eq⟩⟩
  rintro ⟨z,legal,eq⟩ i
  have ref : Link.Run (start xs) z (fun _ => frame []) :=
    (Link.compose_iff ..).mpr ⟨legal,fun j => by rw [Link.follow_ports,eq j]; exact full _⟩
  exact ((run.maximal_result stopped ref (Link.stopped_of_returns fun _ => rfl)).2 i).trans (eq i)

open Link.Buffered (after accepts checked_run stopped_of_no_turn run_enlarge run_iff)

private def room (xs : Words n) : Room n := ⟨start xs,empty⟩
private abbrev uniform (k : Nat) : Capacity := fun _ => k

def stalled (xs : Words n) (k : Nat) (w : List Turn) : Bool :=
  accepts (uniform k) (room xs) w && (List.finRange n).all fun i =>
    !Link.Buffered.ready (uniform k) (after (uniform k) (room xs) w) i

variable {k b : Nat} {w : List Turn}

private theorem recorded {q} (legal : w.all (Turn.legal n) = true)
    (wire : drain (uniform k) empty w = some q)
    (eq : ∀ i : Fin n, localWord i w = (xs i).map Bit.port) :
    Link.Buffered.Run (uniform k) (room xs) w ⟨fun _ => frame [],q⟩ :=
  (run_iff ..).mpr ⟨legal,wire,fun i => by rw [eq i]; exact full _⟩

private theorem replay_iff {t} (run : Link.Buffered.Run (uniform k) (room xs) w t)
    (stop : Link.Buffered.Stopped (uniform k) t) :
    Buffered xs k ↔ ∀ i : Fin n, localWord i w = (xs i).map Bit.port := by
  obtain ⟨legal,wire,_⟩ := (run_iff ..).mp run
  refine ⟨?_,fun eq => ⟨_,_,legal,wire,eq⟩⟩
  rintro ⟨z,q,valid,drained,eq⟩ i
  exact ((Link.Buffered.maximal_result run stop (recorded valid drained eq)
    (Link.Buffered.stopped_of_returns fun _ => rfl)).2 i).trans (eq i)

private theorem stopped (done : stalled xs k w = true) :
    Link.Buffered.Stopped (uniform k) (after (uniform k) (room xs) w) := by
  apply stopped_of_no_turn
  intro i
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp done).2 i (List.mem_finRange i)

theorem buffered_iff (done : stalled xs k w = true) :
    Buffered xs k ↔ ∀ i : Fin n, localWord i w = (xs i).map Bit.port :=
  replay_iff (checked_run (Bool.and_eq_true_iff.mp done).1) (stopped done)

theorem Buffered.larger (cut : Buffered xs k) (le : k ≤ b) : Buffered xs b := by
  obtain ⟨z,q,legal,wire,eq⟩ := cut
  have run := run_enlarge (next := uniform b) (recorded legal wire eq) (fun _ => le)
  exact ⟨z,q,legal,((run_iff ..).mp run).2.1,eq⟩

theorem minimum (yes : Buffered xs k) (no : 0 < k → ¬ Buffered xs (k-1)) (b : Nat) :
    Buffered xs b ↔ k ≤ b :=
  ⟨fun h => Nat.le_of_not_gt fun lt => no (by omega) (h.larger (by omega)),yes.larger⟩

/-- At a stall with no send outstanding, adding space cannot enable a step.
    This gives a finite certificate of impossibility at every capacity. -/
def noSender (xs : Words n) (k : Nat) (w : List Turn) : Bool :=
  (List.finRange n).all fun i =>
    match ((after (uniform k) (room xs) w).roles i).offer with
    | some (.send ..) => false
    | _ => true

theorem impossible (done : stalled xs k w = true) (quiet : noSender xs k w = true)
    (diff : ¬ ∀ i : Fin n, localWord i w = (xs i).map Bit.port) (b : Nat) :
    ¬ Buffered xs b := by
  intro yes
  by_cases le : b ≤ k
  · exact diff ((buffered_iff done).mp (yes.larger le))
  have run := run_enlarge (next := uniform b)
    (checked_run (Bool.and_eq_true_iff.mp done).1) (fun _ => Nat.le_of_not_ge le)
  apply diff
  refine (replay_iff run ?_).mp yes
  intro e t st
  apply stopped done e t
  refine st.change ?_
  cases e with
  | recv | localAction => trivial
  | send a r v =>
    have none := List.all_eq_true.mp quiet ⟨a,Turn.actor_lt st.legal⟩ (List.mem_finRange _)
    have offer := Link.offer_of_tick st.active
    simp [Turn.port,Turn.actor,Port.offer] at offer
    simp [offer] at none

/-- All admissible schedules and widths leave exactly the same ordered bits. -/
def outstanding (xs : Words n) (a b : Fin n) : List Sequence.Value :=
  (Link.Buffered.outgoing b ((xs a).map Bit.port)).drop
    (Link.Buffered.incoming a ((xs b).map Bit.port)).length

theorem queue {c q} (wire : drain c empty w = some q)
    (eq : ∀ i : Fin n, localWord i w = (xs i).map Bit.port) (a b : Fin n) :
    q (a,b) = outstanding xs a b := by
  rw [Link.Buffered.queue_after wire,Link.Buffered.sent_local,Link.Buffered.received_local,
    eq a,eq b,empty,List.nil_append]
  rfl

end Koto.Role.Cut
