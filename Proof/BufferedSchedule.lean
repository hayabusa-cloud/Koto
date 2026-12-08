import Proof.BufferedLink

/-! Legal interleavings and replacement with messages already in flight. -/
namespace Koto.Link.Buffered

open Sequence (Value)

theorem Turn.actor_lt {n : Nat} {e : Turn} (ok : e.legal n = true) : e.actor < n := by
  cases e <;> simp_all [Turn.legal, Turn.actor]

theorem Step.active {n cap s e t} (step : @Step cap n s e t) :
    let i : Fin n := ⟨e.actor, e.actor_lt step.legal⟩
    tick (s.roles i) e.port = some (t.roles i) := by
  simpa [Turn.view, localStep] using step.role ⟨e.actor, e.actor_lt step.legal⟩

private theorem take_head {cap q t v} (ok : serve cap q (some (.take v)) = some t) :
    q.head? = some v := by
  cases q with
  | nil => simp [serve] at ok
  | cons x xs => simp only [serve] at ok; split at ok <;> simp_all

theorem Step.head {n cap s a b v t} (step : @Step cap n s (.recv a b v) t) :
    (s.queues (a,b)).head? = some v := by
  apply take_head
  simpa [Turn.operation, Turn.request] using (drive_iff.mp step.wire) (a,b)

private theorem same_actor {n cap s a b t u} (first : @Step cap n s a t) (second : Step cap s b u)
    (actor : a.actor = b.actor) : a = b := by
  let i : Fin n := ⟨a.actor, a.actor_lt first.legal⟩
  have ha : tick (s.roles i) a.port = some (t.roles i) := first.active
  have hb : tick (s.roles i) b.port = some (u.roles i) := by
    simpa [Turn.view, localStep, i, actor] using second.role i
  have offers := tick_same_offer ha hb
  cases a <;> cases b <;> simp_all [Turn.actor, Turn.port, Port.offer]
  next sa da va sb db vb =>
    subst sb; subst db
    exact Option.some.inj (first.head.symm.trans second.head)

theorem Step.unique {n cap s a t u} (first : @Step cap n s a t) (second : Step cap s a u) :
    t = u := by
  have hr : t.roles = u.roles := funext (fun i => Option.some.inj ((first.role i).symm.trans (second.role i)))
  have hq := Option.some.inj (first.wire.symm.trans second.wire)
  cases t; cases u; simp_all

def Operation.owner (r : Route) : Operation → Nat
  | .put _ => r.1
  | .take _ => r.2

theorem Turn.operation_owner {e : Turn} {r : Route} {op : Operation} (active : e.operation r = some op) :
    op.owner r = e.actor := by
  cases e with
  | localAction => simp [Turn.operation, Turn.request] at active
  | send a b v | recv a b v =>
    simp [Turn.operation, Turn.request] at active
    obtain ⟨rfl, rfl⟩ := active
    rfl

private theorem put_take {bound q left right v w}
    (put : serve bound q (some (.put v)) = some left)
    (take : serve bound q (some (.take w)) = some right) :
    ∃ result, serve bound left (some (.take w)) = some result ∧
      serve bound right (some (.put v)) = some result := by
  cases q with
  | nil => simp [serve] at take
  | cons x rest =>
    simp only [serve] at put take
    split at put <;> try contradiction
    split at take <;> try contradiction
    obtain rfl := Option.some.inj put
    obtain rfl := Option.some.inj take
    refine ⟨rest ++ [v], ?_, ?_⟩
    · simp_all [serve]
    · simp [serve, show rest.length < bound by simp_all [List.length_cons]; omega]

private theorem queue_diamond {n cap s a b t u} (first : @Step cap n s a t)
    (second : Step cap s b u) (distinct : a.actor ≠ b.actor) (r : Route) :
    ∃ q, serve (cap r) (t.queues r) (b.operation r) = some q ∧
      serve (cap r) (u.queues r) (a.operation r) = some q := by
  have x := (drive_iff.mp first.wire) r
  have y := (drive_iff.mp second.wire) r
  cases ha : a.operation r with
  | none =>
    have eq : s.queues r = t.queues r := by simpa [ha, serve] using x
    exact ⟨u.queues r, eq ▸ y, rfl⟩
  | some oa =>
    cases hb : b.operation r with
    | none =>
      have eq : s.queues r = u.queues r := by simpa [hb, serve] using y
      exact ⟨t.queues r, rfl, by simpa [← eq, ← ha] using x⟩
    | some ob =>
      rw [ha] at x
      rw [hb] at y
      have different : oa.owner r ≠ ob.owner r := by simpa [Turn.operation_owner ha, Turn.operation_owner hb] using distinct
      cases oa <;> cases ob
      · exact (different rfl).elim
      · exact put_take x y
      · obtain ⟨q, one, two⟩ := put_take y x
        exact ⟨q, two, one⟩
      · exact (different rfl).elim

private theorem separate {n cap s a b t u} (first : @Step cap n s a t)
    (second : Step cap s b u) (ne : a ≠ b) (i : Nat) : a.view i = none ∨ b.view i = none := by
  by_cases h : i = a.actor
  · right
    have diff : i ≠ b.actor := fun eq => ne (same_actor first second (h.symm.trans eq))
    simp [Turn.view, diff]
  · exact Or.inl (by simp [Turn.view, h])

private theorem Step.diamond {n cap s a b t u} (first : @Step cap n s a t)
    (second : Step cap s b u) (ne : a ≠ b) :
    ∃ v, Step cap t b v ∧ Step cap u a v := by
  have dist : a.actor ≠ b.actor := fun eq => ne (same_actor first second eq)
  let q := fun r => (queue_diamond first second dist r).choose
  let v : Room n := ⟨fun i => if a.view i = none then u.roles i else t.roles i, q⟩
  refine ⟨v, ⟨second.legal, ?_, drive_iff.mpr (fun r => (queue_diamond first second dist r).choose_spec.1)⟩,
    ⟨first.legal, ?_, drive_iff.mpr (fun r => (queue_diamond first second dist r).choose_spec.2)⟩⟩
  · intro i
    by_cases h : a.view i = none
    · have eq : s.roles i = t.roles i := by simpa [h, localStep] using first.role i
      simpa [v, h, ← eq] using second.role i
    · have k := (separate first second ne i).resolve_left h
      simp [v, h, k, localStep]
  · intro i
    by_cases h : a.view i = none
    · simp [v, h, localStep]
    · have k := (separate first second ne i).resolve_left h
      have eq : s.roles i = u.roles i := by simpa [k, localStep] using second.role i
      simpa [v, h, ← eq] using first.role i

/-- Enabled turns commute, and distinct turns have distinct observers. -/
theorem commutes (cap : Capacity) (n : Nat) :
    Concurrent.Commutes (@Step cap n) (fun i : Nat => Turn.view i) :=
  ⟨Step.unique, Step.diamond, separate⟩

theorem stopped_of_returns {n cap} {s : Room n} (ret : ∀ i, (s.roles i).returned = true) :
    Stopped cap s := by
  intro e t st
  let i : Fin n := ⟨e.actor, e.actor_lt st.legal⟩
  have active : tick (s.roles i) e.port = some (t.roles i) := st.active
  have done_ := ret i
  cases hp : (s.roles i).program <;> simp_all [Endpoint.returned, tick]

theorem complete_prefix {cap} {s u f : Room n} (run : Run cap s w u)
    (ref : Run cap s h f) (stop : Stopped cap f) :
    ∃ tail, Run cap u tail f ∧ (w ++ tail).length = h.length ∧
      ∀ i : Fin n, localWord i (w ++ tail) = localWord i h :=
  Concurrent.complete_prefix (step := @Step cap n) (view := fun (i : Fin n) => Turn.view i)
    ⟨Step.unique, Step.diamond, fun a b d i => separate a b d i⟩ run ref stop

/-- Local word prefixes, legal names and a successful queue replay are
    sufficient for an arbitrary interleaving, even if the cut has queued data. -/
theorem prefix_iff {cap} {s f : Room n} (ref : Run cap s h f) (stop : Stopped cap f) (w) :
    (∃ u, Run cap s w u) ↔ w.all (Turn.legal n) = true ∧ (drain cap s.queues w).isSome = true ∧
      ∀ i : Fin n, (localWord i w).IsPrefix (localWord i h) := by
  constructor
  · rintro ⟨u, run⟩
    have ok := (run_iff ..).mp run
    obtain ⟨tail, _, _, all⟩ := complete_prefix run ref stop
    exact ⟨ok.1, by simp [ok.2.1], fun i => ⟨localWord i tail,
      by simpa [localWord, List.filterMap_append] using all i⟩⟩
  · rintro ⟨legal, queues, prefixes⟩
    have full := ((run_iff ..).mp ref).2.2
    have locals (i : Fin n) : ∃ c, replayPorts (s.roles i) (localWord i w) = some c := by
      obtain ⟨z, eq⟩ := prefixes i
      have replay := full i
      rw [← eq, replayPorts_append] at replay
      obtain ⟨c, valid, _⟩ := Option.bind_eq_some_iff.mp replay
      exact ⟨c, valid⟩
    exact ⟨⟨fun i => (locals i).choose, (drain cap s.queues w).get queues⟩,
      (run_iff ..).mpr ⟨legal, (Option.some_get queues).symm, fun i => (locals i).choose_spec⟩⟩

theorem maximal_result {cap} {s f u : Room n} (run : Run cap s w u) (done_ : Stopped cap u)
    (ref : Run cap s h f) (stop : Stopped cap f) :
    u = f ∧ ∀ i : Fin n, localWord i w = localWord i h := by
  obtain ⟨tail, finish, _, projections⟩ := complete_prefix run ref stop
  cases finish with
  | nil => exact ⟨rfl, by simpa using projections⟩
  | cons step _ => exact (done_ _ _ step).elim

/-- The two local positions and the certified run reconstruct the exact
    queue word at an intervening cut. Payload order is part of the result. -/
theorem queue_at_positions {cap} {s u f : Room n} (run : Run cap s w u)
    (ref : Run cap s h f) (stop : Stopped cap f) (a b : Fin n) :
    u.queues (a,b) =
      (s.queues (a,b) ++ outgoing b ((localWord a h).take (localWord a w).length)).drop
        (incoming a ((localWord b h).take (localWord b w).length)).length := by
  have pre := ((prefix_iff ref stop w).mp ⟨u,run⟩).2.2
  have atRole (i : Fin n) : (localWord i h).take (localWord i w).length = localWord i w := by
    obtain ⟨z, eq⟩ := pre i
    rw [← eq]; simp
  rw [atRole a, atRole b, ← sent_local, ← received_local]
  exact queue_after ((run_iff ..).mp run).2.1 _

/-- Observe the finite prefixes and the endpoint and channel states at rest. -/
def SameBehavior {n} (cap cap' : Capacity) (s t : Room n) : Prop :=
  (∀ w, (∃ u, Run cap s w u) ↔ ∃ u, Run cap' t w u) ∧
  ∀ w u, (Run cap s w u ∧ Stopped cap u) ↔ (Run cap' t w u ∧ Stopped cap' u)

private theorem terminal_replay {cap} {s t f u : Room n}
    (refS : Run cap s h f) (refT : Run cap t h f) (stop : Stopped cap f)
    (queues : s.queues = t.queues) (run : Run cap s w u) (endRun : Stopped cap u) :
    Run cap t w u := by
  obtain ⟨rfl, projections⟩ := maximal_result run endRun refS stop
  obtain ⟨legal, wire, _⟩ := (run_iff ..).mp run
  exact (run_iff ..).mpr ⟨legal, queues ▸ wire, fun i => by rw [projections i]; exact ((run_iff ..).mp refT).2.2 i⟩

/-- At a live cut the entire old behavior survives simultaneous changes
    exactly when the queued payloads agree in order and each role replays
    its own remaining word to the same return. -/
theorem replacement_iff {cap} {s t f : Room n} (ref : Run cap s h f) (stop : Stopped cap f) :
    SameBehavior cap cap s t ↔ s.queues = t.queues ∧
      ∀ i : Fin n, replayPorts (t.roles i) (localWord i h) = some (f.roles i) := by
  have old := (run_iff ..).mp ref
  constructor
  · intro eq
    have newRun := ((eq.2 h f).mp ⟨ref, stop⟩).1
    have replay := (run_iff ..).mp newRun
    exact ⟨initial_queues_unique old.2.1 replay.2.1, replay.2.2⟩
  · rintro ⟨queues, roles⟩
    have other := (run_iff ..).mpr ⟨old.1, queues ▸ old.2.1, roles⟩
    refine ⟨fun w => ?_, fun w u => ⟨fun ⟨run, endRun⟩ => ?_, fun ⟨run, endRun⟩ => ?_⟩⟩
    · rw [prefix_iff ref stop, prefix_iff other stop, queues]
    · exact ⟨terminal_replay ref other stop queues run endRun, endRun⟩
    · exact ⟨terminal_replay other ref stop queues.symm run endRun, endRun⟩

end Koto.Link.Buffered
