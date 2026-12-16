import Proof.PortLabels

/-! Sufficient reports at a common cut. Each pair of possible turns can
    have several sets of grants that distinguish it. We compare predictions
    with the same future grants, leaving all owner ledgers unchanged. -/

namespace Prediction
open Koto Koto.Port Koto.Port.Cut Koto.Port.Cut.Handoff

abbrev Causes (X Q : Type) := X → X → List (List Q)

variable {X Q R S : Type} (w : Causes X Q)

def separates (d : List Q) (x y : X) : Prop :=
  ∃ u ∈ w x y, u ⊆ d

def presents (view : List Q → X → R) :=
  ∀ d x y, separates w d x y ↔ view d x ≠ view d y

/-- A port contributes at most one witness. Label equality is equality
    of the answers to every allowed test, including refusals. -/
def port (s : CutData X) (l : Lifetime.Loans) (b : Cursor) : Causes X Lifetime.Key :=
  fun x y => ((depth s x y).map (required l b s.base.rest)).toList

theorem one (s : CutData X) {xs} (all : ∀ x, x ∈ xs) (l b) :
    presents (port s l b) (fun d x => (label s all l b d x).val) := by
  intro d x y
  suffices goal : separates (port s l b) d x y ↔ label s all l b d x ≠ label s all l b d y by
    simpa only [ne_eq, Fin.ext_iff] using goal
  rw [distinguished]
  unfold separates port
  cases depth s x y <;> simp

theorem joint {v : Causes X Q} {left : List Q → X → R} {right : List Q → X → S}
    (hl : presents w left) (hr : presents v right) :
    presents (fun x y => w x y ++ v x y) (fun d x => (left d x,right d x)) := by
  intro d x y
  have h : separates (fun x y => w x y ++ v x y) d x y ↔
      separates w d x y ∨ separates v d x y := by simp [separates,or_and_right,exists_or]
  rw [h,hl,hr]
  simp only [ne_eq, Prod.mk.injEq]
  grind

theorem mono {d e : List Q} (sub : d ⊆ e) {x y} :
    separates w d x y → separates w e x y := by
  rintro ⟨u,m,h⟩
  exact ⟨u,m,h.trans sub⟩

/-- The views at d determine the requested views at i after every
    common continuation of additional grants. -/
def predicts (d i : List Q) :=
  ∀ (f : List Q) x y, separates w (i ++ f) x y → separates w (d ++ f) x y

theorem factor {view : List Q → X → R} (h : presents w view) (d i) :
    predicts w d i ↔ ∀ f x y, view (d ++ f) x = view (d ++ f) y →
      view (i ++ f) x = view (i ++ f) y := by
  unfold presents at h
  simp only [predicts,h,ne_eq]
  grind

theorem includes {d i : List Q} (sub : i ⊆ d) : predicts w d i :=
  fun _ _ _ => mono w (List.append_subset.mpr
    ⟨sub.trans (List.subset_append_left _ _),List.subset_append_right _ _⟩)

theorem chain {a b c} (h : predicts w a b) (k : predicts w b c) : predicts w a c :=
  fun f x y e => h f x y (k f x y e)

theorem extend {a b} (h : predicts w a b) (d : List Q) :
    predicts w (a ++ d) (b ++ d) := by
  intro f x y
  simpa only [List.append_assoc] using h (d ++ f) x y

/-- To compare against all future deliveries, try just the missing
    part of each witness of the requested observation. -/
theorem residual [DecidableEq Q] (d i) :
    predicts w d i ↔ ∀ x y, ∀ u ∈ w x y, separates w (d ++ u.filter (· ∉ i)) x y := by
  constructor
  · intro keep x y u m
    exact keep _ x y ⟨u,m,by simp only [List.subset_def,List.mem_append,
      List.mem_filter,decide_eq_true_eq]; grind⟩
  · rintro check f x y ⟨u,m,sub⟩
    apply mono w _ (check x y u m)
    simp only [List.subset_def,List.mem_append,List.mem_filter,decide_eq_true_eq] at *
    grind

def compareTurns [DecidableEq Q] (xs ys : List X) (d i : List Q) :=
  xs.all fun x => ys.all fun y => (w x y).all fun u =>
    let available := d ++ u.filter (· ∉ i)
    (w x y).any fun v => v.all (available.contains ·)

def accepts [DecidableEq Q] (xs : List X) (d i : List Q) :=
  compareTurns w xs xs d i

/-- Two populations can use the same report only if it also handles
    pairs spanning the boundary. Local checks can be reused unchanged. -/
theorem merge [DecidableEq Q] (xs ys d i) :
    accepts w (xs ++ ys) d i =
      (accepts w xs d i && accepts w ys d i &&
        compareTurns w xs ys d i && compareTurns w ys xs d i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,compareTurns,List.all_eq_true,List.mem_append,Bool.and_eq_true]
  grind

theorem accepts_iff [DecidableEq Q] {xs} (all : ∀ x, x ∈ xs) (d i) :
    accepts w xs d i = true ↔ predicts w d i := by
  simp [accepts,compareTurns,residual,separates,List.subset_def,all]

/-- The closure is the set of single reports predictable from the history. -/
def closure (d : List Q) (q : Q) := predicts w d [q]

theorem generated (d i) : predicts w d i ↔ ∀ q ∈ i, closure w d q := by
  constructor
  · exact fun h q m => chain w h (includes w (by simpa))
  · induction i with
    | nil => exact fun _ => includes w (by simp)
    | cons q i ih =>
      intro h
      have tail := ih fun r m => h r (List.mem_cons_of_mem _ m)
      have first := extend w (h q (by simp)) i
      have swap : predicts w (i ++ d) (d ++ i) := includes w (by
        simp only [List.subset_def,List.mem_append]; grind)
      have dup : predicts w d (d ++ d) := includes w (by simp)
      exact chain w dup (chain w (extend w tail d) (chain w swap first))

theorem laws :
    (∀ d q, q ∈ d → closure w d q) ∧
    (∀ d z, (∀ r ∈ d, closure w z r) → ∀ q, closure w d q → closure w z q) := by
  exact ⟨fun _ _ m => includes w (by simpa),fun d z h _ => chain w ((generated w z d).mpr h)⟩

theorem quotient (d i) : closure w d = closure w i ↔
    ∀ f x y, separates w (d ++ f) x y ↔ separates w (i ++ f) x y := by
  constructor
  · intro same f x y
    have lift {a b : List Q} (eq : closure w a = closure w b) : predicts w a b :=
      (generated w a b).mpr fun q m => by
        rw [eq]
        exact includes w (by simpa)
    exact ⟨lift same.symm f x y,lift same f x y⟩
  · intro same
    have l : predicts w d i := fun f x y => (same f x y).mpr
    have r : predicts w i d := fun f x y => (same f x y).mp
    exact funext fun _ => propext ⟨chain w r,chain w l⟩

/-- A valid repair may reissue any of the issued grants. -/
def repairs (a i b : List Q) :=
  b ⊆ i ∧ ∀ d, a ⊆ d → d ⊆ i → predicts w (d ++ b) i

theorem worst {a i b} (known : a ⊆ i) :
    repairs w a i b ↔ b ⊆ i ∧ predicts w (a ++ b) i := by
  constructor
  · exact fun h => ⟨h.1,h.2 a (by simp) known⟩
  · rintro ⟨sub,h⟩
    refine ⟨sub,fun _ yes _ => chain w (includes w ?_) h⟩
    exact List.append_subset.mpr ⟨yes.trans (List.subset_append_left _ _),
      List.subset_append_right _ _⟩

/-! Comparing deterministic encoders by the information in the message
    alone. The sender can observe both the prior and the target. -/
namespace Payload

variable {A I : Type} (prior : X → A) (target : X → I)

def works (send : X → R) := ∀ x y, prior x = prior y →
  send x = send y → target x = target y

def least (send : X → R) := works prior target send ∧
  ∀ other : X → R, works prior target other →
    ∀ x y, other x = other y → send x = send y

/-- A local renaming of symbols can identify any two turns with
    different priors, without increasing the alphabet. -/
theorem align {send : X → R} (ok : works prior target send) {x y}
    (diff : prior x ≠ prior y) :
    ∃ other : X → R, works prior target other ∧ other x = other y := by
  classical
  let swap := fun r => if r = send x then send y else if r = send y then send x else r
  have inv (r : R) : swap (swap r) = r := by unfold swap; split <;> grind
  refine ⟨fun z => if prior z = prior x then swap (send z) else send z,?_,?_⟩
  · intro u v eq same
    apply ok u v eq
    by_cases h : prior v = prior x
    · simp only [eq,h,ite_true] at same
      simpa only [inv] using congrArg swap same
    · simpa only [eq,ite_eq_right h] using same
  · simp [swap,Ne.symm diff]

/-- This covers every feasible alphabet, including a smallest one.
    Classification concerns all encoders that can inspect the full turn. -/
theorem classification {send : X → R} (ok : works prior target send) :
    (∃ f : X → R, least prior target f) ↔
      (∀ x y, prior x = prior y) ∨ (∀ x y, prior x = prior y → target x = target y) := by
  classical
  constructor
  · rintro ⟨f,good,small⟩
    by_cases h : ∀ x y, prior x = prior y
    · exact .inl h
    right
    intro x y eq
    have glue (u v) (ne : prior u ≠ prior v) : f u = f v := by
      obtain ⟨g,valid,same⟩ := align prior target ok ne
      exact small g valid u v same
    obtain ⟨z,ne⟩ : ∃ z, prior x ≠ prior z := by
      apply Classical.byContradiction
      intro none
      apply h
      have same (t) : prior x = prior t := Classical.byContradiction fun n => none ⟨t,n⟩
      exact fun u v => (same u).symm.trans (same v)
    exact good x y eq ((glue x z ne).trans (glue y z (eq ▸ ne)).symm)
  · rintro (fixed|enough)
    · let pick (i : {v // ∃ x, target x = v}) := Classical.choose i.property
      let key (x : X) : {v // ∃ y, target y = v} := ⟨target x,x,rfl⟩
      have law (x : X) : target (pick (key x)) = target x := Classical.choose_spec (key x).property
      refine ⟨fun x => send (pick (key x)),?_,?_⟩
      · intro x y _ same
        exact (law x).symm.trans ((ok _ _ (fixed _ _) same).trans (law y))
      · intro g valid x y same
        exact congrArg (fun i => send (pick i)) (show key x = key y from
          Subtype.ext (valid x y (fixed x y) same))
    · by_cases h : Nonempty X
      · exact ⟨fun _ => send (Classical.choice h), fun x y e _ => enough x y e,
          fun _ _ _ _ _ => rfl⟩
      · exact ⟨send,ok,fun _ _ x => False.elim (h ⟨x⟩)⟩

end Payload

/-- An intact payload plus the prior view must determine the issued
    view. It suffices to check the acknowledged prior. This compares
    encoders on turns, independently of how many grants they name. -/
theorem payload {view : List Q → X → R} (present : presents w view)
    {a i} (known : a ⊆ i) (send : X → S) :
    (∀ d, a ⊆ d → d ⊆ i → Payload.works (view d) (view i) send) ↔
    Payload.works (view a) (view i) send := by
  constructor
  · exact fun works => works a (by simp) known
  · intro ok d sub _ x y eq
    apply ok
    exact Classical.byContradiction fun ne =>
      (present d x y).mp (mono w sub ((present a x y).mpr ne)) eq

/-- Anti-exchange says two as yet unpredictable reports cannot each
    make the other predictable. -/
def antiExchange :=
  ∀ (d : List Q) p q, ¬ closure w d p → ¬ closure w d q →
    closure w (q :: d) p → closure w (p :: d) q → p = q

/-- Grow a deficient history until adding any remaining grant repairs it. -/
private theorem grow (i todo : List Q) {d} (bad : ¬ predicts w d i) :
    ∃ e, d ⊆ e ∧ ¬ predicts w e i ∧ ∀ q ∈ todo, q ∉ e → predicts w (q :: e) i := by
  induction todo generalizing d with
  | nil => exact ⟨d,by simp,bad,by simp⟩
  | cons q rest ih =>
    by_cases good : predicts w (q :: d) i
    · obtain ⟨e,le,ne,maximal⟩ := ih bad
      refine ⟨e,le,ne,?_⟩
      intro p mem miss
      rcases List.mem_cons.mp mem with rfl|m
      · exact chain w (includes w (List.cons_subset_cons _ le)) good
      · exact maximal p m miss
    · obtain ⟨e,le,ne,maximal⟩ := ih good
      exact ⟨e,fun _ m => le (List.mem_cons_of_mem _ m),ne,fun r mem miss =>
        maximal r ((List.mem_cons.mp mem).resolve_left fun eq => miss (le (by simp [eq]))) miss⟩

private theorem add_one {d i : List Q} {q : Q} (h : closure w d q)
    (k : predicts w (q :: d) i) : predicts w d i :=
  chain w (includes w (by simp : d ++ d ⊆ d)) (chain w (extend w h d) k)

/-- Every interval has a least repair by inclusion exactly when
    prediction satisfies anti-exchange. No finiteness of turns needed. -/
theorem uniform : antiExchange w ↔ ∀ a i : List Q, a ⊆ i →
    ∃ b, repairs w a i b ∧ ∀ c, repairs w a i c → b ⊆ c := by
  classical
  constructor
  · intro ae a i known
    let b := i.filter fun q => decide (∀ c, repairs w a i c → q ∈ c)
    refine ⟨b, (worst w known).mpr ⟨fun _ m => (List.mem_filter.mp m).1,?_⟩,
      fun c ok _ m => of_decide_eq_true (List.mem_filter.mp m).2 c ok⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨e,le,ne,maximal⟩ := grow w i i bad
    have outside (q) (m : q ∈ i) (miss : q ∉ e) : ¬ closure w e q :=
      fun h => ne (add_one w h (maximal q m miss))
    apply ne
    apply (generated w _ _).mpr
    intro p pm
    by_cases hit : p ∈ e
    · exact includes w (by simpa)
    have must (c) (ok : repairs w a i c) : p ∈ c := by
      apply Classical.byContradiction
      intro omitP
      have inE : c ⊆ e := by
        intro q m
        apply Classical.byContradiction
        intro miss
        have qm := ok.1 m
        have eq := ae e p q (outside p pm hit) (outside q qm miss)
          ((generated w _ _).mp (maximal q qm miss) p pm)
          ((generated w _ _).mp (maximal p pm hit) q qm)
        exact omitP (eq ▸ m)
      exact ne (chain w (includes w (List.append_subset.mpr
        ⟨(List.subset_append_left _ _).trans le,inE⟩)) ((worst w known).mp ok).2)
    exact False.elim (hit (le (List.mem_append_right _ (show p ∈ b from
      List.mem_filter.mpr ⟨pm,decide_eq_true must⟩))))
  · intro every d p q hp hq pq qp
    have sub : d ⊆ p :: q :: d := fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    have both (r) (hr : r ∈ [p,q]) (left : closure w (r :: d) p)
        (right : closure w (r :: d) q) : repairs w d (p :: q :: d) [r] := by
      rw [worst w sub]
      refine ⟨?_,chain w (b := r :: d) (includes w ?_) ?_⟩
      · simp at hr
        rcases hr with rfl|rfl <;> simp
      · exact (show r :: d ⊆ d ++ [r] from by simp [List.subset_def]; grind)
      · rw [generated]
        intro s m
        rcases List.mem_cons.mp m with rfl|m
        · exact left
        rcases List.mem_cons.mp m with rfl|m
        · exact right
        exact includes w (by simp [m])
    obtain ⟨b,ok,small⟩ := every d _ sub
    have mp := small _ (both p (by simp) (includes w (by simp)) qp)
    have mq := small _ (both q (by simp) pq (includes w (by simp)))
    apply Classical.byContradiction
    intro diff
    apply hp
    have empty : b = [] := by
      cases b with
      | nil => rfl
      | cons r rest =>
        have rp : r = p := List.mem_singleton.mp (mp (by simp))
        have rq : r = q := List.mem_singleton.mp (mq (by simp))
        exact False.elim (diff (rp.symm.trans rq))
    subst b
    simpa using (generated w _ _).mp ((worst w sub).mp ok).2 p (by simp)

variable [DecidableEq Q] {xs : List X} (all : ∀ x, x ∈ xs)

/-- Delete one key at a time. Remaining keys occur in every repair.
    They may fail to repair the prediction together. -/
def forced (xs : List X) (a i : List Q) := i.filter fun q =>
  !accepts w xs (a ++ i.filter (· ≠ q)) i

include all in
theorem forced_iff {a i} (known : a ⊆ i) (q) :
    q ∈ forced w xs a i ↔ ∀ b, repairs w a i b → q ∈ b := by
  have full : repairs w a i i := (worst w known).mpr
    ⟨by simp, includes w (List.subset_append_right _ _)⟩
  simp only [forced,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,accepts_iff w all]
  constructor
  · rintro ⟨_,bad⟩ b good
    by_cases hit : q ∈ b
    · exact hit
    · apply False.elim
      apply bad
      refine chain w (includes w ?_) ((worst w known).mp good).2
      have sub : b ⊆ i.filter (· ≠ q) := by
        intro r m
        exact List.mem_filter.mpr ⟨good.1 m,decide_eq_true (by grind)⟩
      exact List.append_subset.mpr ⟨List.subset_append_left _ _,sub.trans
        (List.subset_append_right _ _)⟩
  · refine fun every => ⟨every i full, fun h => ?_⟩
    have mem := every _ ((worst w known).mpr ⟨fun _ m => (List.mem_filter.mp m).1,h⟩)
    simp at mem

include all in
theorem least_iff {a i} (known : a ⊆ i) :
    (∃ b, repairs w a i b ∧ ∀ c, repairs w a i c → b ⊆ c) ↔
      accepts w xs (a ++ forced w xs a i) i = true := by
  rw [accepts_iff w all]
  constructor
  · rintro ⟨b,good,minimal⟩
    have sub : b ⊆ forced w xs a i :=
      fun q m => (forced_iff w all known q).mpr fun c ok => minimal c ok m
    exact chain w (includes w (List.append_subset.mpr ⟨List.subset_append_left _ _,
      sub.trans (List.subset_append_right _ _)⟩)) ((worst w known).mp good).2
  · exact fun h => ⟨_,(worst w known).mpr ⟨fun _ m => (List.mem_filter.mp m).1,h⟩,
      fun c ok q m => (forced_iff w all known q).mp m c ok⟩

end Prediction

#print axioms Prediction.one
#print axioms Prediction.joint
#print axioms Prediction.mono
#print axioms Prediction.factor
#print axioms Prediction.includes
#print axioms Prediction.chain
#print axioms Prediction.extend
#print axioms Prediction.residual
#print axioms Prediction.merge
#print axioms Prediction.accepts_iff
#print axioms Prediction.generated
#print axioms Prediction.laws
#print axioms Prediction.quotient
#print axioms Prediction.worst
#print axioms Prediction.Payload.align
#print axioms Prediction.Payload.classification
#print axioms Prediction.payload
#print axioms Prediction.uniform
#print axioms Prediction.forced_iff
#print axioms Prediction.least_iff
