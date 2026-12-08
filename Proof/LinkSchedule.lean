import Proof.Link
import Proof.ConcurrentRun

/-! Complete schedules of finite synchronous endpoints with fixed peers. -/
namespace Koto.Link

/-- A commitment is one legal event accepted by all its participants. -/
structure Commit {n : Nat} (s : Network n) (e : Event) (t : Network n) : Prop where
  legal : e.legal n = true
  step : ∀ i : Fin n, atRole i (s i) e = some (t i)

def Stopped {n} (s : Network n) : Prop := ∀ e t, ¬ Commit s e t

def ports (role : Nat) (events : List Event) : List Port :=
  events.filterMap (Event.port role)

private def Event.driver : Event → Nat
  | .localAction a | .wire a .. => a

private def Event.driverPort : Event → Port
  | .localAction _ => .localAction
  | .wire _ b v => .send b v

private def Offer.driver (role : Nat) : Offer → Nat
  | .localAction | .send .. => role
  | .recv a => a

private def Offer.emit (role : Nat) : Offer → Option Event
  | .localAction => some (.localAction role)
  | .send b v => some (.wire role b v)
  | .recv _ => none

private theorem driver_of_port {e : Event} {r : Nat} {p : Port} (hp : e.port r = some p) :
    p.offer.driver r = e.driver := by
  cases e with
  | localAction a =>
    by_cases h : a = r <;> simp_all [Event.port, Event.driver] <;> subst p <;> rfl
  | wire a b v =>
    by_cases ha : a = r <;> by_cases hb : b = r <;>
      simp_all [Event.port, Event.driver] <;> subst p <;> rfl

private theorem port_at_driver (e : Event) : e.port e.driver = some e.driverPort := by
  cases e <;> simp [Event.driver, Event.port, Event.driverPort]

private theorem emit_at_driver (e : Event) : e.driverPort.offer.emit e.driver = some e := by
  cases e <;> rfl

private theorem driver_lt {e : Event} (h : e.legal n = true) : e.driver < n := by
  cases e <;> simp_all [Event.legal, Event.driver]

private theorem Commit.same_offer {s t u : Network n} (ha : Commit s a t) (hb : Commit s b u)
    (i : Fin n) (hp : a.port i = some p) (hq : b.port i = some q) : p.offer = q.offer :=
  tick_same_offer (by simpa [atRole, hp] using ha.step i)
    (by simpa [atRole, hq] using hb.step i)

/-- Overlap forces the whole event, even if the shared endpoint receives an
    unknown payload. Its peer fixes that payload. -/
theorem Commit.agree_of_overlap {s t u : Network n} (ha : Commit s a t) (hb : Commit s b u)
    (i : Fin n) (hp : a.port i = some p) (hq : b.port i = some q) : a = b := by
  have offers := ha.same_offer hb i hp hq
  have drivers : a.driver = b.driver := by
    rw [← driver_of_port hp, ← driver_of_port hq, offers]
  let j : Fin n := ⟨a.driver, driver_lt ha.legal⟩
  have right : b.port j = some b.driverPort := by
    change b.port a.driver = _
    rw [drivers, port_at_driver]
  have outgoing := ha.same_offer hb j (port_at_driver a) right
  apply Option.some.inj
  calc
    some a = a.driverPort.offer.emit a.driver := (emit_at_driver a).symm
    _ = b.driverPort.offer.emit b.driver := by rw [drivers, outgoing]
    _ = some b := emit_at_driver b

private theorem Commit.deterministic {s t u : Network n} (ha : Commit s e t)
    (hb : Commit s e u) : t = u :=
  funext fun i => Option.some.inj ((ha.step i).symm.trans (hb.step i))

private theorem Commit.disjoint {s t u : Network n} (ha : Commit s a t) (hb : Commit s b u)
    (ne : a ≠ b) (i : Fin n) : a.port i = none ∨ b.port i = none := by
  cases h : a.port i with
  | none => exact Or.inl rfl
  | some p =>
    right
    cases k : b.port i with
    | none => rfl
    | some q => exact (ne (ha.agree_of_overlap hb i h k)).elim

private theorem unchanged {s t : Network n} (c : Commit s e t) (i : Fin n)
    (h : e.port i = none) : s i = t i := by
  simpa [atRole, h] using c.step i

private theorem Commit.diamond {s t u : Network n} (ha : Commit s a t) (hb : Commit s b u)
    (ne : a ≠ b) : ∃ v, Commit t b v ∧ Commit u a v := by
  let v : Network n := fun i => if a.port i = none then u i else t i
  refine ⟨v, ⟨hb.legal, ?_⟩, ⟨ha.legal, ?_⟩⟩
  · intro i
    by_cases h : a.port i = none
    · simpa [v, h, ← unchanged ha i h] using hb.step i
    · have k := (ha.disjoint hb ne i).resolve_left h
      simp [v, h, atRole, k]
  · intro i
    by_cases h : a.port i = none
    · simp [v, h, atRole]
    · have k := (ha.disjoint hb ne i).resolve_left h
      simpa [v, h, ← unchanged hb i k] using ha.step i

def Endpoint.returned (c : Endpoint) : Bool :=
  match c.program with
  | .pure _ => true
  | _ => false

theorem stopped_of_returns {s : Network n} (h : ∀ i, (s i).returned = true) : Stopped s := by
  intro e t commit
  let i : Fin n := ⟨e.driver, driver_lt commit.legal⟩
  have port : e.port i = some e.driverPort := port_at_driver e
  have step := commit.step i
  have done_ := h i
  cases prog : (s i).program <;> simp_all [Endpoint.returned, atRole, tick]

private theorem run_path {s t : Network n} {w : List Event} :
    Run s w t ↔ Concurrent.Path Commit s w t := by
  constructor
  · intro run
    induction run with
    | nil => exact .nil
    | cons legal step _ ih => exact .cons ⟨legal, step⟩ ih
  · intro path
    induction path with
    | nil => exact .nil
    | cons step _ ih => exact .cons step.legal step.step ih

/-- Every executable prefix extends to the same terminal network, with
    exactly the same number of commitments and the same word at each role. -/
theorem Run.complete_prefix {s u f : Network n} (run : Run s w u)
    (reference : Run s hist f) (stop : Stopped f) :
    ∃ tail, Run u tail f ∧ (w ++ tail).length = hist.length ∧
      ∀ i : Fin n, ports i (w ++ tail) = ports i hist := by
  have law : Concurrent.Commutes (@Commit n) (fun (r : Fin n) e => e.port r) :=
    ⟨Commit.deterministic, Commit.diamond, Commit.disjoint⟩
  obtain ⟨tail, finish, len, projections⟩ :=
    Concurrent.complete_prefix law (run_path.mp run) (run_path.mp reference) stop
  exact ⟨tail, run_path.mpr finish, len, projections⟩

def replayPorts (c : Endpoint) : List Port → Option Endpoint
  | [] => some c
  | p :: rest => (tick c p).bind (fun next => replayPorts next rest)

theorem follow_ports (r c w) : follow r c w = replayPorts c (ports r w) := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih =>
    cases h : a.port r <;> simp [ports, follow, atRole, replayPorts, h, ih]

theorem replayPorts_append (c : Endpoint) (w z : List Port) :
    replayPorts c (w ++ z) = (replayPorts c w).bind (fun u => replayPorts u z) := by
  induction w generalizing c with
  | nil => rfl
  | cons p w ih =>
    cases h : tick c p <;> simp [replayPorts, h, ih]

/-- One complete reference suffices to characterize all executable words.
    Legality excludes foreign roles and self-messages. -/
theorem prefix_iff {s f : Network n} (reference : Run s hist f) (stop : Stopped f)
    (w : List Event) : (∃ u, Run s w u) ↔
      w.all (Event.legal n) = true ∧ ∀ i : Fin n, (ports i w).IsPrefix (ports i hist) := by
  constructor
  · rintro ⟨u, run⟩
    obtain ⟨tail, _, _, eq⟩ := run.complete_prefix reference stop
    refine ⟨((compose_iff s u w).mp run).1, fun i => ?_⟩
    exact ⟨ports i tail, by simpa [ports, List.filterMap_append] using eq i⟩
  · rintro ⟨legal, prefixes⟩
    have full := ((compose_iff s f hist).mp reference).2
    have localRuns (i : Fin n) : ∃ c, follow i (s i) w = some c := by
      obtain ⟨z, eq⟩ := prefixes i
      have done_ := full i
      rw [follow_ports, ← eq, replayPorts_append] at done_
      obtain ⟨c, start, _⟩ := Option.bind_eq_some_iff.mp done_
      exact ⟨c, (follow_ports ..).trans start⟩
    exact ⟨fun i => (localRuns i).choose,
      (compose_iff ..).mpr ⟨legal, fun i => (localRuns i).choose_spec⟩⟩

theorem Run.maximal_result {s f u : Network n} (run : Run s w u) (endRun : Stopped u)
    (reference : Run s hist f) (stop : Stopped f) :
    u = f ∧ ∀ i : Fin n, ports i w = ports i hist := by
  obtain ⟨tail, finish, _, projections⟩ := run.complete_prefix reference stop
  cases finish with
  | nil => exact ⟨rfl, by simpa using projections⟩
  | cons legal step _ => exact (endRun _ _ ⟨legal, step⟩).elim

/-- Observe possible finite commitment histories and the state at the end
    of each maximal history. Intermediate program representations are private. -/
def SameBehavior (s t : Network n) : Prop :=
  (∀ w, (∃ u, Run s w u) ↔ (∃ u, Run t w u)) ∧
    ∀ w u, Stopped u → (Run s w u ↔ Run t w u)

private theorem terminal_replay {s t f u : Network n} (refS : Run s hist f)
    (refT : Run t hist f) (stop : Stopped f) (run : Run s w u) (endRun : Stopped u) :
    Run t w u := by
  obtain ⟨eq, projections⟩ := run.maximal_result endRun refS stop
  rw [eq]
  refine (compose_iff ..).mpr ⟨((compose_iff ..).mp run).1, fun i => ?_⟩
  rw [follow_ports, projections i, ← follow_ports]
  exact ((compose_iff ..).mp refT).2 i

/-- Two networks have the same prefix language and terminal results exactly
    when the second can replay a complete reference to the same returns. -/
theorem same_behavior_iff {s t f : Network n} (reference : Run s hist f) (stop : Stopped f) :
    SameBehavior s t ↔ ∀ i : Fin n, follow i (t i) hist = some (f i) := by
  constructor
  · intro eq
    exact ((compose_iff ..).mp ((eq.2 hist f stop).mp reference)).2
  · intro h
    have replay : Run t hist f := (compose_iff ..).mpr ⟨((compose_iff ..).mp reference).1, h⟩
    exact ⟨fun w => (prefix_iff reference stop w).trans (prefix_iff replay stop w).symm,
      fun _ _ endRun => ⟨fun run => terminal_replay reference replay stop run endRun,
        fun run => terminal_replay replay reference stop run endRun⟩⟩

def replaceRole (s : Network n) (r : Fin n) (c : Endpoint) : Network n :=
  fun i => if i = r then c else s i

/-- At any stable cut with a complete reference, checking the candidate on
    just this role's port word is necessary and sufficient for preserving
    the behavior of the closed network with all other roles fixed. -/
theorem replacement_iff {s f : Network n} (reference : Run s hist f) (stop : Stopped f)
    (r : Fin n) (c : Endpoint) :
    SameBehavior s (replaceRole s r c) ↔ replayPorts c (ports r hist) = some (f r) := by
  rw [same_behavior_iff reference stop]
  constructor
  · intro h
    simpa [replaceRole, follow_ports] using h r
  · intro h i
    by_cases eq : i = r
    · subst i
      simpa [replaceRole, follow_ports] using h
    · simpa [replaceRole, eq] using ((compose_iff ..).mp reference).2 i

/-- Changes independently accepted against one reference can be installed
    together. Conversely, every role in a jointly accepted installation
    could have been installed on its own. -/
theorem independent_replacements_iff {s t f : Network n} (reference : Run s hist f)
    (stop : Stopped f) :
    SameBehavior s t ↔ ∀ i, SameBehavior s (replaceRole s i (t i)) := by
  constructor
  · intro allRoles i
    apply (replacement_iff reference stop i (t i)).mpr
    exact (follow_ports ..).symm.trans (((same_behavior_iff reference stop).mp allRoles) i)
  · intro eachRole
    apply (same_behavior_iff reference stop).mpr
    intro i
    exact (follow_ports ..).trans ((replacement_iff reference stop i (t i)).mp (eachRole i))

end Koto.Link
