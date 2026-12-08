import Proof.BufferedSchedule

/-! Which FIFO capacities preserve the observable behavior of a running room? -/
namespace Koto.Link.Buffered

def Fits (cap : Capacity) (q : Queues) : Prop := ∀ r, (q r).length ≤ cap r

def Permit (cap : Capacity) (q : Queues) : Turn → Prop
  | .send a b _ => (q (a,b)).length < cap (a,b)
  | _ => True

theorem Step.permit {cap s e t} (st : @Step cap n s e t) : Permit cap s.queues e := by
  cases e with
  | localAction | recv => trivial
  | send a b v =>
    have h := (drive_iff.mp st.wire) (a,b)
    simp [Turn.operation, Turn.request, serve] at h
    exact h.1

theorem Step.change {cap s e t} (st : @Step cap n s e t) {next : Capacity}
    (permit : Permit next s.queues e) : Step next s e t := by
  refine ⟨st.legal, st.role, ?_⟩
  have wire := st.wire
  cases e with
  | localAction | recv => exact wire
  | send a b v =>
    have prev := st.permit
    change (s.queues (a,b)).length < cap (a,b) at prev
    change (s.queues (a,b)).length < next (a,b) at permit
    simpa [drive, Turn.request, serve, permit, prev] using wire

theorem run_enlarge {cap next} {s t : Room n} (run : Run cap s w t) (larger : ∀ r, cap r ≤ next r) :
    Run next s w t := by
  induction run with
  | nil => exact .nil
  | @cons s e t _ _ st _ ih =>
    refine .cons (st.change ?_) ih
    cases e with
    | localAction | recv => trivial
    | send a b v => exact Nat.lt_of_lt_of_le st.permit (larger (a,b))

private theorem Step.cross_unique {cap cap' s e t u} (st : @Step cap n s e t)
    (other : Step cap' s e u) : t = u := (st.change other.permit).unique other

private theorem Step.send_length {cap s a b v t} (st : @Step cap n s (.send a b v) t) :
    (t.queues (a,b)).length = (s.queues (a,b)).length + 1 := by
  have h := (drive_iff.mp st.wire) (a,b)
  simp [Turn.operation, Turn.request, serve] at h
  simp [← h.2]

private theorem Step.fits {cap s e t} (st : @Step cap n s e t) (fit : Fits cap s.queues) :
    Fits cap t.queues := by
  intro r
  have h := (drive_iff.mp st.wire) r
  have old := fit r
  cases a : e.operation r with
  | none =>
    have eq : s.queues r = t.queues r := by simpa [a, serve] using h
    exact eq ▸ old
  | some op =>
    cases op with
    | put v => simp [a, serve] at h; simp [← h.2]; omega
    | take v =>
      cases q : s.queues r with
      | nil => simp [a, serve, q] at h
      | cons x xs => simp [a, serve, q] at h; simp_all; omega

theorem run_fits {cap} {s t : Room n} (run : Run cap s w t)
    (fit : Fits cap s.queues) : Fits cap t.queues := by
  induction run with
  | nil => exact fit
  | cons step _ ih => exact ih (step.fits fit)

def Reachable (cap : Capacity) (s u : Room n) : Prop := ∃ w, Run cap s w u

private theorem Reachable.step {cap} {s u v : Room n} (here : Reachable cap s u)
    (st : Step cap u e v) : Reachable cap s v := by
  obtain ⟨w, run⟩ := here
  exact ⟨w ++ [e], run.append (.cons st .nil)⟩

private theorem common_target {cap cap'} {s t u : Room n} (one : Run cap s w t)
    (two : Run cap' s w u) : t = u := by
  induction one with
  | nil => cases two; rfl
  | cons a _ ih => cases two with | cons b rest => cases a.cross_unique b; exact ih rest

private theorem last_step {cap cap'} {s t u : Room n} (one : Run cap s w t)
    (two : Run cap' s (w ++ [e]) u) : Step cap' t e u := by
  induction one with
  | nil => cases two with | cons b rest => cases rest; exact b
  | cons a _ ih => cases two with | cons b rest => cases a.cross_unique b; exact ih rest

private def SameSteps (cap cap' : Capacity) (s : Room n) : Prop :=
  ∀ u, Reachable cap s u → ∀ e v, Step cap u e v ↔ Step cap' u e v

private theorem runs_of_steps {cap cap'} {s : Room n} (agree : SameSteps cap cap' s)
    {u} (here : Reachable cap s u) (w) (t) : Run cap u w t ↔ Run cap' u w t := by
  induction w generalizing u with
  | nil => constructor <;> intro run <;> cases run <;> exact .nil
  | cons e es ih =>
    constructor
    · intro run
      cases run with
      | cons st rest => exact .cons ((agree _ here ..).mp st) ((ih (here.step st)).mp rest)
    · intro run
      cases run with
      | cons st rest =>
        have old := (agree _ here ..).mpr st
        exact .cons old ((ih (here.step old)).mpr rest)

private theorem same_iff_steps {cap cap'} (s : Room n) :
    SameBehavior cap cap' s s ↔ SameSteps cap cap' s := by
  constructor
  · intro same u ⟨w, old⟩ e v
    obtain ⟨t, other⟩ := (same.1 w).mp ⟨_, old⟩
    cases common_target old other
    constructor
    · intro st
      obtain ⟨_, more⟩ := (same.1 (w ++ [e])).mp ⟨_, old.append (.cons st .nil)⟩
      have next := last_step old more
      cases st.cross_unique next
      exact next
    · intro st
      obtain ⟨_, more⟩ := (same.1 (w ++ [e])).mpr ⟨_, other.append (.cons st .nil)⟩
      have next := last_step old more
      cases st.cross_unique next
      exact next
  · intro agree
    have runs := runs_of_steps agree (u := s) ⟨[], .nil⟩
    refine ⟨fun w => exists_congr (runs w), fun w u => ?_⟩
    constructor
    · rintro ⟨run, stop⟩
      exact ⟨(runs w u).mp run, fun e v st => stop e v ((agree u ⟨w,run⟩ e v).mpr st)⟩
    · rintro ⟨other, stop⟩
      have run := (runs w u).mpr other
      exact ⟨run, fun e v st => stop e v ((agree u ⟨w,run⟩ e v).mp st)⟩

/-- The same visible action reaches the same concrete FIFO and endpoint state. -/
theorem SameBehavior.step_iff {cap next} {s : Room n} (agree : SameBehavior cap next s s) {e t} :
    Step cap s e t ↔ Step next s e t :=
  (same_iff_steps s).mp agree s ⟨[],.nil⟩ e t

/-- At some reachable cut this queue is full and its sender could write one
    more value if the host offered another slot. -/
def UnderPressure (cap : Capacity) (s : Room n) (r : Route) : Prop :=
  ∃ u v t, Reachable cap s u ∧ (u.queues r).length = cap r ∧
    Step (fun _ => cap r + 1) u (.send r.1 r.2 v) t

/-- Preserve every old depth. A full queue that actually holds back its
    sender also fixes an upper bound. All route tests use the same old room. -/
theorem capacity_iff {cap next} (s : Room n) (fit : Fits cap s.queues) :
    Fits next s.queues ∧ SameBehavior cap next s s ↔
      ∀ r, (∀ u, Reachable cap s u → (u.queues r).length ≤ next r) ∧
        (UnderPressure cap s r → next r ≤ cap r) := by
  constructor
  · rintro ⟨initial, same⟩ r
    have agree := (same_iff_steps s).mp same
    refine ⟨?_, ?_⟩
    · rintro u ⟨w, run⟩
      exact run_fits ((runs_of_steps agree ⟨[], .nil⟩ w u).mp run) initial r
    · rintro ⟨u, v, t, here, full, extra⟩
      by_cases small : next r ≤ cap r
      · exact small
      exfalso
      have newStep : Step next u (.send r.1 r.2 v) t := extra.change (by simpa [Permit, full] using Nat.lt_of_not_ge small)
      have old := ((agree u here _ _).mpr newStep).permit
      simp [Permit, full] at old
  · intro bounds
    refine ⟨fun r => (bounds r).1 s ⟨[], .nil⟩, (same_iff_steps s).mpr ?_⟩
    intro u here e t
    constructor
    · intro st
      apply st.change
      cases e with
      | localAction | recv => trivial
      | send a b v =>
        have depth := (bounds (a,b)).1 t (here.step st)
        rw [st.send_length] at depth
        exact depth
    · intro st
      apply st.change
      cases e with
      | localAction | recv => trivial
      | send a b v =>
        change (u.queues (a,b)).length < cap (a,b)
        obtain ⟨w, run⟩ := here
        have oldDepth := run_fits run fit (a,b)
        by_cases allowed : (u.queues (a,b)).length < cap (a,b)
        · exact allowed
        exfalso
        have full : (u.queues (a,b)).length = cap (a,b) := by omega
        have pressure : UnderPressure cap s (a,b) :=
          ⟨u, v, t, ⟨w,run⟩, full, st.change (by simp [Permit, full])⟩
        have max := (bounds (a,b)).2 pressure
        have admitted : (u.queues (a,b)).length < next (a,b) := st.permit
        omega

private theorem SameBehavior.symm {a b s t} (h : @SameBehavior n a b s t) :
    SameBehavior b a t s := ⟨fun w => (h.1 w).symm, fun w u => (h.2 w u).symm⟩

private theorem SameBehavior.trans {a b c s t u} (h : @SameBehavior n a b s t)
    (k : SameBehavior b c t u) : SameBehavior a c s u :=
  ⟨fun w => (h.1 w).trans (k.1 w), fun w v => (h.2 w v).trans (k.2 w v)⟩

/-- Roles, queued payloads and all capacity changes can be checked
    independently against the same original cut. -/
theorem transfer_iff {cap next} {s t f : Room n} (ref : Run cap s h f)
    (returned : ∀ i, (f.roles i).returned = true) (fit : Fits cap s.queues) :
    Fits next t.queues ∧ SameBehavior cap next s t ↔
      s.queues = t.queues ∧
      (∀ i : Fin n, replayPorts (t.roles i) (localWord i h) = some (f.roles i)) ∧
      ∀ r, (∀ u, Reachable cap s u → (u.queues r).length ≤ next r) ∧
        (UnderPressure cap s r → next r ≤ cap r) := by
  have oldStop := stopped_of_returns (cap := cap) returned
  have newStop := stopped_of_returns (cap := next) returned
  have old := (run_iff ..).mp ref
  constructor
  · rintro ⟨fits, same⟩
    have other := (run_iff ..).mp (((same.2 h f).mp ⟨ref, oldStop⟩).1)
    have eq := initial_queues_unique old.2.1 other.2.1
    have replay : Run next s h f := (run_iff ..).mpr ⟨old.1, eq ▸ other.2.1, old.2.2⟩
    have roles := (replacement_iff replay newStop).mpr ⟨eq, other.2.2⟩
    exact ⟨eq, other.2.2, (capacity_iff s fit).mp ⟨eq ▸ fits, same.trans roles.symm⟩⟩
  · rintro ⟨eq, roles, profile⟩
    obtain ⟨fits, same⟩ := (capacity_iff s fit).mpr profile
    have replay := ((same.2 h f).mp ⟨ref, oldStop⟩).1
    exact ⟨eq ▸ fits, same.trans ((replacement_iff replay newStop).mpr ⟨eq, roles⟩)⟩

private theorem drain_agrees {a b : Capacity} (w : List Turn)
    (agree : ∀ i j v, Turn.send i j v ∈ w → a (i,j) = b (i,j)) (q : Queues) :
    drain a q w = drain b q w := by
  induction w generalizing q with
  | nil => rfl
  | cons e rest ih =>
    have first : drive a q e = drive b q e := by
      cases e with
      | localAction | recv => rfl
      | send i j v => simp [drive, Turn.request, agree i j v (by simp)]
    simp only [drain, first]
    cases drive b q e with
    | none => rfl
    | some t => exact ih (fun i j v mem => agree i j v (by simp [mem])) t

/-- A physical resize only needs to fit the queued values after the last
    remaining send on each changed route. Other routes may still send. -/
theorem same_after_last_send {a b : Capacity} {s f : Room n} (ref : Run a s h f)
    (ret : ∀ i, (f.roles i).returned = true)
    (limits : ∀ (i : Fin n) j v, Port.send j v ∈ localWord i h → a (i,j) = b (i,j)) :
    SameBehavior a b s s := by
  have replay (w : List Turn) (legal : w.all (Turn.legal n) = true)
      (prefixes : ∀ i : Fin n, (localWord i w).IsPrefix (localWord i h)) :
      drain a s.queues w = drain b s.queues w := by
    apply drain_agrees
    intro i j v mem
    have ok := List.all_eq_true.mp legal (.send i j v) mem
    have bound : i < n := by simpa [Turn.actor] using Turn.actor_lt ok
    let role : Fin n := ⟨i, bound⟩
    apply limits role j v
    apply (prefixes role).subset
    exact List.mem_filterMap.mpr ⟨.send i j v, mem, by simp [Turn.view, Turn.actor, Turn.port, role]⟩
  have old := (run_iff ..).mp ref
  have ref' : Run b s h f := (run_iff ..).mpr
    ⟨old.1, (replay h old.1 (fun _ => ⟨[], by simp⟩)) ▸ old.2.1, old.2.2⟩
  have stop := stopped_of_returns (cap := a) ret
  have stop' := stopped_of_returns (cap := b) ret
  have words (w) (u : Room n) : Run a s w u ↔ Run b s w u := by
    constructor
    · intro run
      obtain ⟨legal, _, localPrefixes⟩ := (prefix_iff ref stop w).mp ⟨u,run⟩
      simpa only [run_iff, ← replay w legal localPrefixes] using run
    · intro run
      obtain ⟨legal, _, localPrefixes⟩ := (prefix_iff ref' stop' w).mp ⟨u,run⟩
      simpa only [run_iff, replay w legal localPrefixes] using run
  refine ⟨fun w => exists_congr (words w), fun w u => ?_⟩
  constructor
  · rintro ⟨run, last⟩
    obtain ⟨rfl, _⟩ := maximal_result run last ref stop
    exact ⟨(words w _).mp run, stop'⟩
  · rintro ⟨run,last⟩
    obtain ⟨rfl, _⟩ := maximal_result run last ref' stop'
    exact ⟨(words w _).mpr run, stop⟩

end Koto.Link.Buffered
