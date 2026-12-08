import Proof.BufferedCut

/-! Executable checks for the ordinary linker's buffered certificates. -/
namespace Koto.Link.Buffered

def after (cap : Capacity) (s : Room n) (w : List Turn) : Room n :=
  ⟨fun i => (replayPorts (s.roles i) (localWord i w)).getD (s.roles i),
   (drain cap s.queues w).getD s.queues⟩

def accepts (cap : Capacity) (s : Room n) (w : List Turn) : Bool :=
  w.all (Turn.legal n) && (drain cap s.queues w).isSome &&
    (List.finRange n).all (fun i => (replayPorts (s.roles i) (localWord i w)).isSome)

theorem checked_run {cap} {s : Room n} {w} (ok : accepts cap s w = true) :
    Run cap s w (after cap s w) := by
  simp only [accepts, Bool.and_eq_true_iff, List.all_eq_true] at ok
  have faithful {α} (x : Option α) (d : α) (h : x.isSome = true) : x = some (x.getD d) := by
    cases x <;> simp_all
  exact (run_iff ..).mpr ⟨List.all_eq_true.mpr ok.1.1, faithful _ _ ok.1.2,
    fun i => faithful _ _ (ok.2 i (List.mem_finRange i))⟩

theorem accepts_iff {cap} (s : Room n) (w : List Turn) :
    accepts cap s w = true ↔ ∃ t, Run cap s w t := by
  constructor
  · exact fun ok => ⟨_, checked_run ok⟩
  · rintro ⟨t, run⟩
    obtain ⟨legal, wire, roles⟩ := (run_iff ..).mp run
    simp [accepts, legal, wire, roles]

/-- Checking the clipped witness decides the inequalities characterizing
    a joint cut. Successful replay also constructs its roles and queues. -/
theorem cut_check {cap} {s f : Room n} (ref : Run cap s h f) (fit : Fits cap s.queues)
    (x : Positions) : accepts cap s (slice x h) = true ↔ CutFits cap s.queues h x := by
  constructor
  · exact fun ok => (cut_iff ref fit x).mp
      ⟨_, _, checked_run ok, fun i => slice_local i h x⟩
  · exact fun ok => (accepts_iff s _).mpr (run_slice ref x ok)

def proposed (r : Nat) (c : Endpoint) (q : Queues) : Option Turn := do
  match ← c.offer with
  | .localAction => return .localAction r
  | .send b v => return .send r b v
  | .recv a => return .recv a r (← (q (a,r)).head?)

def ready (cap : Capacity) (s : Room n) (i : Fin n) : Bool :=
  (proposed i (s.roles i) s.queues).any fun e =>
    e.legal n && (tick (s.roles i) e.port).isSome && (drive cap s.queues e).isSome

theorem Step.proposed_turn {cap} {s t : Room n} {e} (step : Step cap s e t) :
    let i : Fin n := ⟨e.actor, e.actor_lt step.legal⟩
    proposed i (s.roles i) s.queues = some e := by
  have offer := offer_of_tick step.active
  cases e with
  | localAction | send => simp_all [proposed, Turn.port, Port.offer, Turn.actor]
  | recv a b v => simp_all [proposed, Turn.port, Port.offer, Turn.actor, step.head]

theorem Step.ready {cap} {s t : Room n} {e} (step : Step cap s e t) :
    ready cap s ⟨e.actor, e.actor_lt step.legal⟩ = true := by
  let i : Fin n := ⟨e.actor, e.actor_lt step.legal⟩
  have next : proposed i (s.roles i) s.queues = some e := step.proposed_turn
  have accepted : tick (s.roles i) e.port = some (t.roles i) := step.active
  change Buffered.ready cap s i = true
  simp [Buffered.ready, next, accepted, step.wire, step.legal]

/-- A finite, decidable refusal rules out every endpoint and every payload. -/
theorem stopped_of_no_turn {cap} {s : Room n} (noneReady : ∀ i, ready cap s i = false) :
    Stopped cap s := by
  intro e t step
  have yes := step.ready
  simp [noneReady] at yes

def CanReturn (cap : Capacity) (s : Room n) : Prop :=
  ∃ w f, Run cap s w f ∧ (∀ i, (f.roles i).returned = true) ∧ f.queues = empty

theorem deadlock_excludes_return {cap} {s stalled : Room n} (bad : Run cap s blocked stalled)
    (stopped : Stopped cap stalled) (pending : ∃ i, (stalled.roles i).returned = false) :
    ¬ CanReturn cap s := by
  rintro ⟨h, f, ref, returned, _⟩
  obtain ⟨eq, _⟩ := maximal_result bad stopped ref (stopped_of_returns returned)
  obtain ⟨i, missed⟩ := pending
  simp [eq, returned i] at missed

/-- A return at the proposed width and a checked stall just below it decide
    completion at every uniform width, including arbitrary larger widths. -/
theorem minimum_uniform {s : Room n} {minimum : Nat}
    (upper : CanReturn (fun _ => minimum) s)
    (lower : 0 < minimum → ¬ CanReturn (fun _ => minimum - 1) s) (b : Nat) :
    CanReturn (fun _ => b) s ↔ minimum ≤ b := by
  constructor
  · intro ⟨h,f,run,ret,emptyQueues⟩
    by_cases ok : minimum ≤ b
    · exact ok
    exact False.elim (lower (by omega) ⟨h, f, run_enlarge run (fun _ => by omega), ret, emptyQueues⟩)
  · rintro ok
    obtain ⟨h,f,run,ret,emptyQueues⟩ := upper
    exact ⟨h,f,run_enlarge run (fun _ => ok),ret,emptyQueues⟩

theorem source_run {c final : Endpoint} {w} (checked : replayPorts c w = some final) :
    Branch.Run c.config (w.map Port.reply) final.config := by
  induction w generalizing c with
  | nil => cases checked; exact .nil
  | cons p ps ih =>
    obtain ⟨mid, one, rest⟩ := Option.bind_eq_some_iff.mp checked
    exact .cons (tick_source one) (ih rest)

theorem source_return {src tree st peers v ps} (spec : Surface.specialize src [] = some tree)
    (checked : replayPorts ⟨tree, st, peers⟩ ps = some ⟨.pure v, ⟨[], none⟩, []⟩) :
    ∃ final env, Surface.Run ⟨src, [], st⟩ (ps.map Port.reply) ⟨final, env, ⟨[], none⟩⟩ ∧
      Surface.Returns final env v := by
  obtain ⟨final, env, run, related⟩ :=
    Surface.Specializes.source_run (source_run checked) (Surface.specialize_sound spec)
  exact ⟨final, env, run, related.source_return⟩

private def routes (h : List Turn) : List Route :=
  h.filterMap (fun e => e.request.map Prod.fst)

private theorem unused {cap q t w} (run : drain cap q w = some t) {r} (absent : r ∉ routes w) :
    t r = q r := by
  induction w generalizing q with
  | nil => cases run; rfl
  | cons e es ih =>
    obtain ⟨mid, one, rest⟩ := Option.bind_eq_some_iff.mp run
    have next := (drive_iff.mp one) r
    cases req : e.request with
    | none =>
      simp [Turn.operation, req, serve] at next
      exact (ih rest (by simpa [routes, req] using absent)).trans next.symm
    | some pair =>
      rcases pair with ⟨edge,op⟩
      simp [routes, req] at absent
      have uneq : edge ≠ r := Ne.symm absent.1
      simp [Turn.operation, req, uneq, serve] at next
      exact (ih rest (by simpa [routes] using absent.2)).trans next.symm

def drained (q : Queues) (h : List Turn) : Bool := (routes h).all (fun r => (q r).isEmpty)

theorem checked_empty {cap w q} (run : drain cap empty w = some q)
    (checked : drained q w = true) : q = empty := by
  funext r
  by_cases hit : r ∈ routes w
  · exact List.isEmpty_iff.mp (List.all_eq_true.mp checked r hit)
  · exact unused run hit

theorem checked_complete {cap} {s f : Network n} {w}
    (ok : accepts cap ⟨s, empty⟩ w = true)
    (last : ∀ i, (after cap ⟨s, empty⟩ w).roles i = f i)
    (noMessages : drained (after cap ⟨s, empty⟩ w).queues w = true) :
    Run cap ⟨s, empty⟩ w ⟨f, empty⟩ := by
  have run := checked_run ok
  obtain ⟨legal, qs, rs⟩ := (run_iff ..).mp run
  have eq := checked_empty qs noMessages
  exact (run_iff ..).mpr ⟨legal, qs.trans (congrArg some eq),
    fun i => (rs i).trans (congrArg some (last i))⟩

end Koto.Link.Buffered
