import Proof.BufferCapacity
import Proof.ObserverSchedule

/-! Read the range of safe live capacities from one schedule per receiver. -/
namespace Koto.Link.Buffered

open Koto.Concurrent.Observer

/-- A room visited by a prefix of this particular history. -/
def Along (cap : Capacity) (s : Room n) (h : List Turn) (u : Room n) : Prop :=
  ∃ w, w.IsPrefix h ∧ Run cap s w u

/-- At this cut, making room for another message would enable its sender. -/
def Waiting (cap : Capacity) (u : Room n) (r : Route) : Prop :=
  (u.queues r).length = cap r ∧ ∃ v t, Step (fun _ => cap r + 1) u (.send r.1 r.2 v) t

private theorem waiting_iff {cap} {s : Room n} {r : Route} :
    UnderPressure cap s r ↔ ∃ u, Reachable cap s u ∧ Waiting cap u r := by
  constructor
  · rintro ⟨u,v,t,here,full,st⟩
    exact ⟨u,here,full,v,t,st⟩
  · rintro ⟨u,here,full,v,t,st⟩
    exact ⟨u,v,t,here,full,st⟩

/-- Between two steps of the receiver its incoming queues can only grow. -/
theorem depth_le_of_unobserved {cap} {s t : Room n} (r : Route)
    (run : Run cap s w t) (unseen : count (Turn.view r.2) w = 0) :
    (s.queues r).length ≤ (t.queues r).length := by
  obtain ⟨a,b⟩ := r
  have empty : localWord b w = [] := List.length_eq_zero_iff.mp unseen
  have recv : received (a,b) w = [] := by rw [received_local,empty]; rfl
  have eq := congrArg List.length (balance ((run_iff ..).mp run).2.1 (a,b))
  simp only [recv,List.nil_append,List.length_append] at eq
  omega

/-- A full queue with a waiting sender stays full with that sender ready
    until the receiver takes another step. -/
theorem waiting_of_unobserved {cap} {s t : Room n} (r : Route)
    (run : Run cap s w t) (unseen : count (Turn.view r.2) w = 0)
    (fit : Fits cap s.queues) (blocked : Waiting cap s r) : Waiting cap t r := by
  induction run with
  | nil => exact blocked
  | @cons s e u es t st rest ih =>
    have head : e.view r.2 = none := by
      cases h : e.view r.2 with
      | none => rfl
      | some => simp [count,h] at unseen
    have tail : count (Turn.view r.2) es = 0 := by simpa [count,head] using unseen
    have single : Run cap s [e] u := .cons st .nil
    have depth := depth_le_of_unobserved r single (by simp [count,head])
    have fits := run_fits single fit
    obtain ⟨full,v,succ,waiting⟩ := blocked
    have stillFull : (u.queues r).length = cap r := Nat.le_antisymm (fits r) (by simpa [full] using depth)
    have diff : e ≠ .send r.1 r.2 v := by
      rintro rfl
      have permit := st.permit
      change (s.queues r).length < cap r at permit
      omega
    let both : Capacity := fun q => max (cap q) (cap r + 1)
    have old : Step both s e u := st.change (by
      cases e with
      | localAction | recv => trivial
      | send a b _ => exact Nat.lt_of_lt_of_le st.permit (Nat.le_max_left ..))
    have potential : Step both s (.send r.1 r.2 v) succ := waiting.change (by
      change (s.queues r).length < max (cap r) (cap r + 1)
      omega)
    obtain ⟨target,advance,_⟩ := (commutes both n).diamond old potential diff
    refine ih tail fits ⟨stillFull,v,target,advance.change ?_⟩
    change (u.queues r).length < cap r + 1
    omega

/-- Every reachable lower bound and every capacity-sensitive send can be
    seen on the single schedule that postpones this queue's receiver. -/
theorem receiver_bounds {cap next : Capacity} {s f : Room n} (r : Route)
    (late : Deferred (@Step cap n) (Turn.view r.2) s h f) (fit : Fits cap s.queues) :
    ((∀ u, Reachable cap s u → (u.queues r).length ≤ next r) ∧
      (UnderPressure cap s r → next r ≤ cap r)) ↔
    (∀ v, Along cap s h v →
      (v.queues r).length ≤ next r ∧ (Waiting cap v r → next r ≤ cap r)) := by
  constructor
  · rintro ⟨depth,pin⟩ v ⟨z,_,run⟩
    exact ⟨depth v ⟨z,run⟩, fun pending => pin (waiting_iff.mpr ⟨v,⟨z,run⟩,pending⟩)⟩
  · intro checked
    constructor
    · rintro u ⟨w,run⟩
      obtain ⟨z,v,_,pre,ref,more,zero⟩ := covers (commutes cap n) r.2 late run
      exact Nat.le_trans (depth_le_of_unobserved r more zero) (checked v ⟨z,pre,ref⟩).1
    · intro pressure
      obtain ⟨u,⟨w,run⟩,pending⟩ := waiting_iff.mp pressure
      obtain ⟨z,v,_,pre,ref,more,zero⟩ := covers (commutes cap n) r.2 late run
      exact (checked v ⟨z,pre,ref⟩).2 (waiting_of_unobserved r more zero (run_fits run fit) pending)

/-- Simultaneous resizing preserves all labeled prefixes and stopped rooms
    exactly when its capacities pass these tests on the old receiver schedules. -/
theorem live_capacity_iff {cap next} {s f : Room n} (history : Nat → List Turn)
    (late : ∀ i, Deferred (@Step cap n) (Turn.view i) s (history i) f)
    (fit : Fits cap s.queues) :
    Fits next s.queues ∧ SameBehavior cap next s s ↔
    ∀ r v, Along cap s (history r.2) v →
      (v.queues r).length ≤ next r ∧ (Waiting cap v r → next r ≤ cap r) := by
  rw [capacity_iff s fit]
  constructor
  · exact fun bounds r => (receiver_bounds r (late r.2) fit).mp (bounds r)
  · exact fun checked r => (receiver_bounds r (late r.2) fit).mpr (checked r)

/-- A finite stopped reference supplies the schedules used by the criterion. -/
theorem receiver_schedules {cap} {s f : Room n} (ref : Run cap s h f) (stop : Stopped cap f) :
    ∃ history : Nat → List Turn, ∀ i, Deferred (@Step cap n) (Turn.view i) s (history i) f := by
  classical
  let each (i : Nat) := deferred_exists (commutes cap n) i ref stop
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec⟩

/-- Only distinct roles in this room can take a turn on a route. -/
def LegalRoute (n : Nat) (r : Route) : Prop := r.1 < n ∧ r.2 < n ∧ r.1 ≠ r.2

private theorem legal_send_route {n a b v} (legal : (Turn.send a b v).legal n = true) :
    LegalRoute n (a,b) := by
  simpa [LegalRoute, Turn.legal, and_assoc] using legal

theorem unusable_queue {cap} {s t : Room n} {r : Route} (unused : ¬LegalRoute n r)
    (run : Run cap s w t) : t.queues r = s.queues r := by
  induction run with
  | nil => rfl
  | @cons s e u es t st _ ih =>
    have unchanged : e.operation r = none := by
      cases e with
      | localAction => rfl
      | send a b v | recv a b v =>
        have route : LegalRoute n (a,b) := by
          simpa [LegalRoute, Turn.legal, and_assoc] using st.legal
        have ne : (a,b) ≠ r := fun eq => unused (eq ▸ route)
        simp [Turn.operation, Turn.request, ne]
    have next := (drive_iff.mp st.wire) r
    have eq : s.queues r = u.queues r := by simpa [unchanged,serve] using next
    exact ih.trans eq.symm

private theorem no_pressure_on_unusable_route {cap} {s : Room n} {r : Route} (unused : ¬LegalRoute n r) :
    ¬ UnderPressure cap s r := by
  rintro ⟨_,_,_,_,_,st⟩
  exact unused (legal_send_route st.legal)

/-- A family indexed by just the n actual receivers suffices. For every
    other route the initial messages simply have to fit. -/
theorem finite_live_capacity_iff {cap next} {s : Room n} (history : Fin n → List Turn)
    (late : ∀ i : Fin n, ∃ f, Deferred (@Step cap n) (Turn.view i) s (history i) f)
    (fit : Fits cap s.queues) :
    Fits next s.queues ∧ SameBehavior cap next s s ↔
    (∀ r, ¬LegalRoute n r → (s.queues r).length ≤ next r) ∧
    ∀ a b : Fin n, a ≠ b → ∀ v, Along cap s (history b) v →
      (v.queues (a.val,b.val)).length ≤ next (a.val,b.val) ∧
      (Waiting cap v (a.val,b.val) → next (a.val,b.val) ≤ cap (a.val,b.val)) := by
  rw [capacity_iff s fit]
  constructor
  · intro all
    refine ⟨fun r _ => (all r).1 s ⟨[],.nil⟩, fun a b _ => ?_⟩
    obtain ⟨_,replay⟩ := late b
    exact (receiver_bounds (a.val,b.val) replay fit).mp (all _)
  · rintro ⟨unchanged,bounds⟩ r
    by_cases used : LegalRoute n r
    · let a : Fin n := ⟨r.1, used.1⟩
      let b : Fin n := ⟨r.2, used.2.1⟩
      have ne : a ≠ b := fun eq => used.2.2 (congrArg Fin.val eq)
      obtain ⟨_,replay⟩ := late b
      exact (receiver_bounds r replay fit).mpr (bounds a b ne)
    · refine ⟨?_, fun pressure => (no_pressure_on_unusable_route used pressure).elim⟩
      rintro u ⟨w,run⟩
      simpa [unusable_queue used run] using unchanged r used

/-- Each receiver's certificate contains exactly one full reference's worth
    of commitments, including when the reference ends at a deadlock. -/
theorem finite_receiver_schedules {cap} {s f : Room n} (ref : Run cap s h f) (stop : Stopped cap f) :
    ∃ history : Fin n → List Turn, ∀ i : Fin n,
      Deferred (@Step cap n) (Turn.view i) s (history i) f ∧ (history i).length = h.length := by
  obtain ⟨history,late⟩ := receiver_schedules ref stop
  refine ⟨fun i => history i, fun i => ⟨late i, ?_⟩⟩
  obtain ⟨tail,more,eq,_⟩ := complete_prefix (late i).path ref stop
  cases more with
  | nil => simpa using eq
  | cons st _ => exact (stop _ _ st).elim

end Koto.Link.Buffered
