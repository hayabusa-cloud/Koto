import Proof.LiveCapacity
import Proof.BufferedCheck

/-! A finite certificate for all capacities at a live FIFO cut. -/
namespace Koto.Link.Buffered.Resize

open Concurrent.Observer

/-- Execute just the acting role and the affected FIFO. -/
def advance (cap : Capacity) (s : Room n) (e : Turn) : Option (Room n) := do
  if legal : e.legal n = true then
    let i : Fin n := ⟨e.actor, e.actor_lt legal⟩
    let role ← tick (s.roles i) e.port
    let queues ← drive cap s.queues e
    return ⟨fun j => if j = i then role else s.roles j, queues⟩
  else none

theorem advance_iff {cap} {s t : Room n} {e : Turn} :
    advance cap s e = some t ↔ Step cap s e t := by
  constructor
  · intro ok
    unfold advance at ok
    split at ok
    next legal =>
      obtain ⟨role,active,other⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨queues,wire,eq⟩ := Option.bind_eq_some_iff.mp other
      cases eq
      refine ⟨legal, fun j => ?_, wire⟩
      let i : Fin n := ⟨e.actor, e.actor_lt legal⟩
      by_cases same : j = i
      · subst j; simpa [Turn.view, localStep, i] using active
      · have ne : j.val ≠ e.actor := fun h => same (Fin.ext h)
        simp [Turn.view, localStep, ne, same, i] at *
    next => contradiction
  · intro st
    let i : Fin n := ⟨e.actor, e.actor_lt st.legal⟩
    have active : tick (s.roles i) e.port = some (t.roles i) := st.active
    have roles : (fun j => if j = i then t.roles i else s.roles j) = t.roles := by
      funext j
      by_cases eq : j = i
      · simp [eq]
      · have ne : j.val ≠ e.actor := fun h => eq (Fin.ext h)
        simpa [Turn.view, localStep, ne, eq] using st.role j
    simpa [advance, st.legal, active, st.wire, i] using congrArg some (show
      (⟨fun j => if j = i then t.roles i else s.roles j,t.queues⟩ : Room n) = t by rw [roles])

private def quiet (cap : Capacity) (s : Room n) (receiver : Nat) : Bool :=
  (List.finRange n).all fun i => i.val == receiver || !ready cap s i

private theorem only_of_quiet {cap} {s : Room n} {r : Nat} (ok : quiet cap s r = true) :
    Only (@Step cap n) (Turn.view r) s := by
  intro e t st
  have okAt := List.all_eq_true.mp ok ⟨e.actor, e.actor_lt st.legal⟩ (List.mem_finRange _)
  have yes := st.ready
  simp [yes] at okAt
  simp [Turn.view, okAt]

/-- A receiver turn is admissible only after every other role is blocked
    or has returned. The final state must be stopped. -/
def checks (cap : Capacity) (r : Nat) (s : Room n) : List Turn → Bool
  | [] => (List.finRange n).all fun i => !ready cap s i
  | e :: es => (e.actor != r || quiet cap s r) &&
      (advance cap s e).any (fun t => checks cap r t es)

theorem checked_schedule {cap r} {s : Room n} {w} (ok : checks cap r s w = true) :
    ∃ f, Deferred (@Step cap n) (Turn.view r) s w f := by
  induction w generalizing s with
  | nil =>
    exact ⟨s, .nil (stopped_of_no_turn fun i => by
      have h := List.all_eq_true.mp ok i (List.mem_finRange _)
      simpa using h)⟩
  | cons e es ih =>
    obtain ⟨bias, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,step,tail⟩ := (Option.any_eq_true ..).mp rest
    obtain ⟨f,late⟩ := ih tail
    refine ⟨f,.cons (advance_iff.mp step) (fun seen => ?_) late⟩
    have eq : r = e.actor := by simpa [Turn.view] using seen
    exact only_of_quiet (by simpa [eq] using bias)

def visits (cap : Capacity) (s : Room n) : List Turn → List (Room n)
  | [] => [s]
  | e :: es => s :: ((advance cap s e).map (fun t => visits cap t es)).getD []

private theorem along_nil {cap} {s v : Room n} : Along cap s [] v ↔ v = s := by
  constructor
  · rintro ⟨w,pre,run⟩
    cases List.prefix_nil.mp pre
    cases run; rfl
  · rintro rfl
    exact ⟨[],⟨[],rfl⟩,.nil⟩

private theorem along_cons {cap} {s t v : Room n} (st : Step cap s e t) :
    Along cap s (e :: es) v ↔ v = s ∨ Along cap t es v := by
  constructor
  · rintro ⟨_,pre,run⟩
    cases run with
    | nil => exact Or.inl rfl
    | cons first rest =>
      obtain ⟨rfl,shorter⟩ := List.cons_prefix_cons.mp pre
      cases st.unique first
      exact Or.inr ⟨_,shorter,rest⟩
  · rintro (rfl | ⟨w,pre,run⟩)
    · exact ⟨[],⟨_,rfl⟩,.nil⟩
    · exact ⟨e :: w,List.cons_prefix_cons.mpr ⟨rfl,pre⟩,.cons st run⟩

theorem visited {cap} {s f v : Room n} (run : Run cap s w f) :
    v ∈ visits cap s w ↔ Along cap s w v := by
  induction run with
  | nil => simp [visits,along_nil]
  | cons st _ ih => simp [visits,advance_iff.mpr st,along_cons st,ih]

structure Bound where
  minimum : Nat
  pinned : Bool
  deriving DecidableEq, Repr

/-- A full queue that holds its sender fixes the old upper bound as well. -/
def Bound.allows (p : Bound) (old next : Nat) : Prop :=
  p.minimum ≤ next ∧ (p.pinned = true → next ≤ old)

def waitingAt (cap : Capacity) (s : Room n) (a b : Fin n) : Bool :=
  let r := (a.val,b.val)
  decide ((s.queues r).length = cap r) &&
    match (s.roles a).offer with
    | some (.send peer v) => peer == b.val &&
        (advance (fun _ => cap r + 1) s (.send a b v)).isSome
    | _ => false

theorem waitingAt_iff {cap} {s : Room n} {a b : Fin n} :
    waitingAt cap s a b = true ↔ Waiting cap s (a.val,b.val) := by
  constructor
  · intro ok
    obtain ⟨full,offered⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨of_decide_eq_true full,?_⟩
    cases h : (s.roles a).offer with
    | none => simp [h] at offered
    | some o =>
      cases o with
      | localAction | recv => simp [h] at offered
      | send peer v =>
        simp [h] at offered
        obtain ⟨t,step⟩ := Option.isSome_iff_exists.mp offered.2
        exact ⟨v,t,advance_iff.mp step⟩
  · rintro ⟨full,v,t,st⟩
    have h : (s.roles a).offer = some (.send b v) := offer_of_tick st.active
    simp [waitingAt,full,h,advance_iff.mpr st]

def observe (cap : Capacity) (s : Room n) (a b : Fin n) : Bound :=
  ⟨(s.queues (a.val,b.val)).length,waitingAt cap s a b⟩

def limits (cap : Capacity) (a b : Fin n) : List (Room n) → Bound
  | [] => ⟨0,false⟩
  | s :: ss =>
    let now := observe cap s a b
    let later := limits cap a b ss
    ⟨max now.minimum later.minimum, now.pinned || later.pinned⟩

private theorem limits_iff (cap next : Capacity) (a b : Fin n) (ss : List (Room n)) :
    (limits cap a b ss).allows (cap (a,b)) (next (a,b)) ↔
    ∀ v ∈ ss, (v.queues (a,b)).length ≤ next (a,b) ∧
      (Waiting cap v (a,b) → next (a,b) ≤ cap (a,b)) := by
  induction ss with
  | nil => simp [limits,Bound.allows]
  | cons s ss ih =>
    rw [List.forall_mem_cons, ← ih]
    simp only [limits,Bound.allows,observe,Nat.max_le, Bool.or_eq_true,waitingAt_iff]
    grind

/-- The report is checked for every actual directed pair. A route absent
    from an initially empty room and outside its legal names stays empty. -/
theorem all_resizes {cap} {initial : Network n} {s : Room n}
    (atCut : Run cap ⟨initial,empty⟩ cutWord s) (h : Fin n → List Turn)
    (ok : ∀ i : Fin n, checks cap i s (h i) = true)
    (table : Route → Bound)
    (exactRows : ∀ a b : Fin n, a ≠ b →
      limits cap a b (visits cap s (h b)) = table (a,b)) (next : Capacity) :
    Fits next s.queues ∧ SameBehavior cap next s s ↔
      ∀ a b : Fin n, a ≠ b → (table (a,b)).allows (cap (a,b)) (next (a,b)) := by
  let late (i : Fin n) := checked_schedule (ok i)
  have fit := run_fits atCut (fun _ => Nat.zero_le _)
  rw [finite_live_capacity_iff h late fit]
  have outside : ∀ r, ¬LegalRoute n r → (s.queues r).length ≤ next r := by
    intro r unused
    rw [unusable_queue unused atCut]
    exact Nat.zero_le _
  constructor
  · rintro ⟨_,all⟩ a b ne
    obtain ⟨_,deferred⟩ := late b
    rw [← exactRows a b ne, limits_iff]
    exact fun v mem => all a b ne v ((visited deferred.path).mp mem)
  · intro all
    refine ⟨outside,?_⟩
    intro a b ne v along
    obtain ⟨_,deferred⟩ := late b
    have one := all a b ne
    rw [← exactRows a b ne, limits_iff] at one
    exact one v ((visited deferred.path).mpr along)

end Koto.Link.Buffered.Resize
