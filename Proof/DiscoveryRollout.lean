import Proof.DiscoveryHandoff

/-! Every event can use a different barrier. Neither prior certification
    nor minimum participation is assumed for a proposed barrier. -/
namespace Koto.Discovery.Rollout
open Batch

structure Gate where
  waitFor : List Event
  hold : List Event
  deriving DecidableEq

abbrev WellFormed (b : Batch) (es : List Event) (gs : List Gate) :=
  gs ≠ [] ∧ ∀ g ∈ gs,
    PrefixOfBatch es g.waitFor ∧ PrefixOfBatch es g.hold ∧
    Batch.Subset (g.waitFor.map Event.id) b.withdrawals ∧
    Batch.Subset (g.hold.map Event.id) b.publications

def Gate.pending (g : Gate) (log : List Event) :=
  g.waitFor.filter fun e => decide (e.id ∉ log.map Event.id)

def openBy (gs : List Gate) (i : String) :=
  gs.any fun g => decide (i ∉ g.hold.map Event.id)

abbrev Ready (gs : List Gate) (log : List Event) :=
  ∃ g ∈ gs, Batch.Subset (g.waitFor.map Event.id) (log.map Event.id)

/-- A publisher must be able to name one whole rule at its own cut. -/
def Run (gs : List Gate) (log more : List Event) : Prop :=
  ∀ pre e tail, more = pre ++ e :: tail → ∃ g ∈ gs,
    e.id ∈ g.hold.map Event.id → Batch.Subset (g.waitFor.map Event.id) ((log ++ pre).map Event.id)

def Safe (p : Policy) (start es log : List Event) (gs : List Gate) : Prop :=
  ∀ more, PrefixOfBatch es (log ++ more) → Run gs log more →
    ∃ state, replay p (start ++ (log ++ more)) = some state ∧
      Valid p state ∧ Forced p (slots state)

private theorem extend {log more : List Event} {gs} (ready : Ready gs log) :
    Ready gs (log ++ more) := by
  obtain ⟨g,hg,h⟩ := ready
  exact ⟨g,hg,fun i hi => ((List.prefix_append log more).map Event.id).subset (h i hi)⟩

theorem permit_iff {gs : List Gate} {log : List Event} {id} :
    (∃ g ∈ gs, id ∈ g.hold.map Event.id →
      Batch.Subset (g.waitFor.map Event.id) (log.map Event.id)) ↔
    openBy gs id = true ∨ Ready gs log := by
  constructor
  · rintro ⟨g,hg,h⟩
    by_cases held : id ∈ g.hold.map Event.id
    · exact .inr ⟨g,hg,h held⟩
    exact .inl (List.any_eq_true.mpr ⟨g,hg,decide_eq_true held⟩)
  rintro (openNow | ⟨g,hg,ready⟩)
  · obtain ⟨g,hg,free⟩ := List.any_eq_true.mp openNow
    exact ⟨g,hg,fun held => ((of_decide_eq_true free) held).elim⟩
  exact ⟨g,hg,fun _ => ready⟩

private theorem run_split {gs : List Gate} {log more : List Event} :
    Run gs log more ↔ ∀ pre e tail, more = pre ++ e :: tail →
      openBy gs e.id = true ∨ Ready gs (log ++ pre) := by
  unfold Run
  simp only [permit_iff]

private theorem run_of_parts {gs : List Gate} {log early late : List Event}
    (free : ∀ e ∈ early, openBy gs e.id = true)
    (ready : Ready gs (log ++ early)) : Run gs log (early ++ late) := by
  apply run_split.mpr
  intro pre e tail eq
  have part : pre <+: early ++ late := ⟨e :: tail, eq.symm⟩
  rcases List.prefix_or_prefix_of_prefix part (List.prefix_append early late) with h | h
  · obtain ⟨_ | ⟨a,as⟩, ha⟩ := h
    · rw [List.append_nil] at ha
      exact .inr (ha ▸ ready)
    · rw [← ha, List.append_assoc] at eq
      have ae := List.append_cancel_left eq
      exact .inl (free e (by simp [← ha, (List.cons.inj ae).1]))
  obtain ⟨rest, eq⟩ := h
  rw [← eq, ← List.append_assoc]
  exact .inr (extend ready)

/-- A single scan stops at the first publication that every plan holds. -/
abbrev Ordered (gs : List Gate) (log more : List Event) :=
  let early := more.takeWhile fun e => openBy gs e.id
  early = more ∨ Ready gs (log ++ early)

theorem ordered_iff {gs : List Gate} {log more : List Event} :
    Ordered gs log more ↔ Run gs log more := by
  let free := fun e : Event => openBy gs e.id
  let early := more.takeWhile free
  have split : early ++ more.dropWhile free = more := List.takeWhile_append_dropWhile
  have yes : ∀ e ∈ early, openBy gs e.id = true := List.all_eq_true.mp List.all_takeWhile
  constructor
  · rintro (all | ready)
    · apply run_split.mpr
      intro pre e tail eq
      exact .inl (yes e (by rw [show early = more from all, eq]; simp))
    exact split ▸ run_of_parts (late := more.dropWhile free) yes ready
  intro run
  cases h : more.dropWhile free with
  | nil => exact .inl (by rw [h, List.append_nil] at split; exact split)
  | cons e rest =>
    rw [h] at split
    have first := List.head?_dropWhile_not free more
    rw [h] at first
    have no : openBy gs e.id ≠ true := by simpa [free] using first
    exact .inr ((run_split.mp run early e rest split.symm).resolve_left no)

theorem run_prefix {gs log more pre} (run : Run gs log more) (cut : pre <+: more) :
    Run gs log pre := by
  obtain ⟨rest, rfl⟩ := cut
  exact fun xs e ys eq => run xs e (ys ++ rest) (by simp [eq])

theorem pending_part {b : Batch} {es gs log g}
    (wf : WellFormed b es gs) (hg : g ∈ gs) (part : PrefixOfBatch es log) :
    PrefixOfBatch es (log ++ g.pending log) := by
  have need := (wf.2 g hg).1
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨part.1, need.1.sublist (List.filter_sublist.map Event.id), ?_⟩
    intro i hi j hj eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    exact (of_decide_eq_true (List.mem_filter.mp he).2) (eq ▸ hi)
  intro e he
  exact (List.mem_append.mp he).elim (part.2 _) (fun h => need.2 _ (List.mem_filter.mp h).1)

private theorem paid {g : Gate} {log} :
    Batch.Subset (g.waitFor.map Event.id) ((log ++ g.pending log).map Event.id) := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  rw [List.map_append, List.mem_append]
  by_cases seen : e.id ∈ log.map Event.id
  · exact .inl seen
  exact .inr (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he,decide_eq_true seen⟩,rfl⟩)

/-- One opening test and one test per possible release suffice, even if
    a proposed rule was unsafe at the original roster. -/
theorem safe_iff {b : Batch} {p : Policy} {es start log gs}
    (input : replay p start = some b.before) (apart : p.host ∉ p.accepts)
    (ok : b.Checked p es) (part : PrefixOfBatch es log) (wf : WellFormed b es gs) :
    Safe p start es log gs ↔ FreeWindow p start es log (openBy gs) ∧
      ∀ g ∈ gs, FreeWindow p start es (log ++ g.pending log) (fun _ => true) := by
  constructor
  · intro safe
    constructor
    · intro more sub free
      apply safe more sub
      exact run_split.mpr fun pre e tail eq => .inl (free e (by simp [eq]))
    intro g hg more sub _
    rw [List.append_assoc log] at sub ⊢
    apply safe _ sub
    apply run_of_parts _ ⟨g,hg,paid⟩
    intro e he
    have h := wf.2 g hg
    have d := h.2.2.1 e.id (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩)
    exact List.any_eq_true.mpr ⟨g,hg,decide_eq_true fun u => sides ok d (h.2.2.2 _ u)⟩
  rintro ⟨free, released⟩ more sub auth
  by_cases ready : Ready gs (log ++ more)
  · obtain ⟨g,hg,seen⟩ := ready
    have fixed := (all_iff input apart ok (pending_part wf hg part)).mp (released g hg)
    have all := (all_iff input apart ok sub).mpr (hide_more apart fixed (by
      intro id h
      obtain ⟨d,done⟩ := List.mem_filter.mp h
      refine List.mem_filter.mpr ⟨d, decide_eq_true ?_⟩
      simp only [decide_eq_true_eq, List.map_append, List.mem_append] at done
      rcases done with old | new
      · exact ((List.prefix_append log more).map Event.id).subset old
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp new
      exact seen _ (List.mem_map.mpr ⟨e,(List.mem_filter.mp he).1,rfl⟩)))
    simpa using all [] (by simpa using sub) (by simp)
  apply free more sub
  intro e he
  obtain ⟨pre, tail, eq⟩ := List.append_of_mem he
  apply (run_split.mp auth pre e tail eq).resolve_right
  intro yes
  exact ready (by rw [eq, ← List.append_assoc]; exact extend yes)

/-- The certificate supplies one closed set of kinds for each replay.
    The checker computes the book from the events, including spares. -/
def test (b : Batch) (p : Policy) (start es log : List Event) (allow : String → Bool)
    (cut : List String) : Bool :=
  match replay p (start ++ (log ++ b.publicationsFirst es log allow)) with
  | none => false
  | some book => decide (Boundary p (slots book) cut)

def releases (b : Batch) (p : Policy) (start es log : List Event) :
    List Gate → List (List String) → Bool
  | [], [] => true
  | g :: gs, cut :: rest =>
    test b p start es (log ++ g.pending log) (fun _ => true) cut &&
      releases b p start es log gs rest
  | _, _ => false

private theorem test_sound {b : Batch} {p : Policy} {start es log allow cut}
    (input : replay p start = some b.before) (apart : p.host ∉ p.accepts)
    (ok : b.Checked p es) (part : PrefixOfBatch es log)
    (pass : test b p start es log allow cut = true) :
    FreeWindow p start es log allow := by
  unfold test at pass
  split at pass
  · contradiction
  next book run =>
    have h := of_decide_eq_true pass
    exact (window_iff input apart ok part run).mpr (forced h.1 h.2)

private theorem lookup {b : Batch} {p : Policy} {start es log gs cuts g}
    (checked : releases b p start es log gs cuts = true) (hg : g ∈ gs) :
    ∃ cut, test b p start es (log ++ g.pending log) (fun _ => true) cut = true := by
  induction gs generalizing cuts with
  | nil => contradiction
  | cons h gs ih =>
    cases cuts with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp hg with rfl | later
      · exact ⟨c,yes⟩
      exact ih rest later

theorem certify {b : Batch} {p : Policy} {es start log gs cut cuts}
    (input : replay p start = some b.before) (apart : p.host ∉ p.accepts)
    (ok : b.Checked p es) (part : PrefixOfBatch es log) (wf : WellFormed b es gs)
    (opening : test b p start es log (openBy gs) cut = true)
    (all : releases b p start es log gs cuts = true) : Safe p start es log gs := by
  apply (safe_iff input apart ok part wf).mpr
  refine ⟨test_sound input apart ok part opening, ?_⟩
  intro g hg
  obtain ⟨_,pass⟩ := lookup all hg
  exact test_sound input apart ok (pending_part wf hg part) pass

theorem conflict {p : Policy} {start es log gs more state}
    (part : PrefixOfBatch es (log ++ more)) (ordered : Ordered gs log more)
    (seen : replay p (start ++ (log ++ more)) = some state)
    (other : ¬ Forced p (slots state)) : ¬ Safe p start es log gs := by
  intro safe
  obtain ⟨actual,run,_,fixed⟩ := safe _ part (ordered_iff.mp ordered)
  exact other (Option.some.inj (run.symm.trans seen) ▸ fixed)

private theorem before {es log more pre : List Event}
    (part : PrefixOfBatch es (log ++ more)) (cut : pre <+: more) :
    PrefixOfBatch es (log ++ pre) := by
  have h : log ++ pre <+: log ++ more := by
    obtain ⟨tail,rfl⟩ := cut
    exact ⟨tail,List.append_assoc ..⟩
  exact ⟨part.1.sublist (h.map Event.id).sublist, fun e he => part.2 e (h.subset he)⟩

theorem atPrefix {p : Policy} {start es log gs more pre}
    (safe : Safe p start es log gs) (part : PrefixOfBatch es (log ++ more))
    (run : Run gs log more) (cut : pre <+: more) :
    ∃ state, replay p (start ++ (log ++ pre)) = some state ∧
      Valid p state ∧ Forced p (slots state) :=
  safe pre (before part cut) (run_prefix run cut)

def enabled (gs : List Gate) (es log : List Event) :=
  let ready := decide (Ready gs log)
  es.filter fun e => decide (e.id ∉ log.map Event.id) && (openBy gs e.id || ready)

private theorem mem_enabled {gs : List Gate} {es log : List Event} {e : Event} :
    e ∈ enabled gs es log ↔ e ∈ es ∧ e.id ∉ log.map Event.id ∧
      (openBy gs e.id = true ∨ Ready gs log) := by
  simp [enabled]

/-- The host may publish any subset of this list without exchanging
    further notices. Each event still requires one owner. -/
theorem enabled_order {gs log es done more} (part : PrefixOfBatch es (log ++ done))
    (run : Run gs log done) (pick : PrefixOfBatch (enabled gs es (log ++ done)) more) :
    PrefixOfBatch es (log ++ (done ++ more)) ∧ Run gs log (done ++ more) := by
  have chosen := fun e he => mem_enabled.mp (pick.2 e he)
  constructor
  · rw [← List.append_assoc, PrefixOfBatch, List.map_append, List.nodup_append]
    refine ⟨⟨part.1, pick.1, ?_⟩, ?_⟩
    · intro a ha z hz eq
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
      exact (chosen e he).2.1 (eq ▸ ha)
    intro e he
    exact (List.mem_append.mp he).elim (part.2 _) (fun h => (chosen _ h).1)
  apply run_split.mpr
  intro pre e tail eq
  have h : pre <+: done ++ more := ⟨e :: tail, eq.symm⟩
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append done more) with left | right
  · obtain ⟨_ | ⟨z,zs⟩, ha⟩ := left
    · rw [List.append_nil] at ha
      rw [← ha] at eq
      have he : e ∈ more := by rw [List.append_cancel_left eq]; simp
      rw [ha]
      exact (chosen _ he).2.2
    · rw [← ha, List.append_assoc] at eq
      have ze := (List.cons.inj (List.append_cancel_left eq)).1
      exact run_split.mp run pre e zs (by rw [← ha, ze])
  obtain ⟨rest, rfl⟩ := right
  rw [List.append_assoc] at eq
  have he : e ∈ more := by rw [List.append_cancel_left eq]; simp
  rw [← List.append_assoc]
  exact (chosen e he).2.2.imp_right extend

theorem enabled_iff {gs log es done e} (part : PrefixOfBatch es (log ++ done))
    (run : Run gs log done) :
    e ∈ enabled gs es (log ++ done) ↔
      PrefixOfBatch es (log ++ (done ++ [e])) ∧ Run gs log (done ++ [e]) := by
  constructor
  · intro h
    exact enabled_order part run ⟨by simp,by simpa using h⟩
  rintro ⟨sub,yes⟩
  rw [← List.append_assoc] at sub
  have distinct := sub.1
  rw [List.map_append, List.nodup_append] at distinct
  exact mem_enabled.mpr ⟨sub.2 _ (by simp),fun h => distinct.2.2 _ h _ (by simp) rfl,
    run_split.mp yes _ e [] rfl⟩

abbrev Includes (seen need : List Event) := ∀ e ∈ need, e ∈ seen

abbrev Hits (basis : List (List Event)) (seen : List Event) :=
  ∃ need ∈ basis, Includes seen need

/-- Only the minimal outstanding alternatives matter to a publisher. -/
abbrev Basis (gs : List Gate) (log : List Event) (basis : List (List Event)) :=
  basis.Nodup ∧
  (∀ need ∈ basis, ∃ g ∈ gs, g.pending log = need) ∧
  (∀ g ∈ gs, Hits basis (g.pending log)) ∧
  (∀ a ∈ basis, ∀ b ∈ basis, Includes a b → b = a)

def held (gs : List Gate) (es log : List Event) :=
  es.filter fun e => decide (e.id ∉ log.map Event.id) && !openBy gs e.id

theorem sameEvent {es : List Event} (ids : (es.map Event.id).Nodup)
    (x y : Event) (hx : x ∈ es) (hy : y ∈ es) (eq : x.id = y.id) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have h : i = j := ids.getElem_inj (hi := by simpa) (hj := by simpa) |>.mp (by simpa)
  subst j
  rfl

/-- Exact generation matching on a checked batch implements the release
    predicate. Reports may arrive in any order, with duplicates. -/
theorem hits_iff {b : Batch} {p : Policy} {es gs log basis seen}
    (ok : b.Checked p es) (wf : WellFormed b es gs)
    (exactBasis : Basis gs log basis) (reports : Includes es seen) :
    Hits basis seen ↔ Ready gs (log ++ seen) := by
  constructor
  · rintro ⟨need, h, present⟩
    obtain ⟨g,hg,rfl⟩ := exactBasis.2.1 _ h
    refine ⟨g,hg,?_⟩
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    rw [List.map_append, List.mem_append]
    by_cases old : e.id ∈ log.map Event.id
    · exact .inl old
    exact .inr (List.mem_map.mpr ⟨e,present e (List.mem_filter.mpr ⟨he,decide_eq_true old⟩),rfl⟩)
  rintro ⟨g,hg,ready⟩
  obtain ⟨need,h,small⟩ := exactBasis.2.2.1 _ hg
  refine ⟨need,h,?_⟩
  intro e he
  obtain ⟨req,missing⟩ := List.mem_filter.mp (small _ he)
  have observed := ready e.id (List.mem_map.mpr ⟨e,req,rfl⟩)
  rw [List.map_append, List.mem_append] at observed
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (observed.resolve_left (of_decide_eq_true missing))
  exact sameEvent ok.1 x e (reports _ hx) ((wf.2 _ hg).1.2 _ req) eq ▸ hx

theorem guard_iff {b : Batch} {p : Policy} {es gs log basis seen e}
    (ok : b.Checked p es) (wf : WellFormed b es gs)
    (exactBasis : Basis gs log basis) (reports : Includes es seen)
    (member : e ∈ es) (fresh : e.id ∉ log.map Event.id) :
    (e ∉ held gs es log ∨ Hits basis seen) ↔
    ∃ g ∈ gs, e.id ∈ g.hold.map Event.id →
      Batch.Subset (g.waitFor.map Event.id) ((log ++ seen).map Event.id) := by
  rw [permit_iff, hits_iff ok wf exactBasis reports]
  simp [held, member, fresh, -List.mem_map]

/-- Erasing any one notice from its own minimal clause changes the verdict.
    Thus no exact observer of this predicate can ignore that notice. -/
theorem essential {gs log basis need x} (h : Basis gs log basis)
    (clause : need ∈ basis) (used : x ∈ need) :
    Hits basis need ∧ ¬ Hits basis (need.filter (· != x)) := by
  refine ⟨⟨need,clause,fun _ he => he⟩, ?_⟩
  rintro ⟨other,ho,smaller⟩
  have eq := h.2.2.2 _ clause _ ho fun e he => (List.mem_filter.mp (smaller e he)).1
  subst other
  simpa using (List.mem_filter.mp (smaller x used)).2

end Koto.Discovery.Rollout
