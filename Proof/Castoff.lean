import Init

/-! Deriving causality from local exposure, and deciding when
a private control event can be eliminated. -/
namespace Koto.Castoff

abbrev Order (E : Type) := E → E → Prop
abbrev Cut (E : Type) := E → Prop
variable {E I V : Type} {R S T : Order E} {a b c : E} {d : Cut E}

inductive Path (R : Order E) : E → E → Prop where
  | stay {x : E} : Path R x x
  | push {x y z : E} : R x y → Path R y z → Path R x z

theorem edge (h : R a b) : Path R a b := .push h .stay

theorem trans (h : Path R a b) (k : Path R b c) : Path R a c := by
  induction h with
  | stay => exact k
  | push e _ ih => exact .push e (ih k)

theorem extend (h : ∀ x y, R x y → Path S x y) (p : Path R a b) : Path S a b := by
  induction p with
  | stay => exact .stay
  | push e _ ih => exact trans (h _ _ e) ih

def Closed (R : Order E) (d : Cut E) := ∀ x y, R x y → d y → d x

theorem back (h : Closed R d) (p : Path R a b) : d b → d a := by
  induction p with
  | stay => exact id
  | push e _ ih => exact fun hit => h _ _ e (ih hit)

theorem principal (R : Order E) (b : E) : Closed R (fun x => Path R x b) :=
  fun _ _ e h => .push e h

theorem necessary : (∀ d, Closed R d → d b → d a) ↔ Path R a b :=
  ⟨fun h => h _ (principal R b) .stay, fun p _ h => back h p⟩

theorem implements : (∀ d, Closed R d → Closed S d) ↔
    ∀ a b, S a b → Path R a b :=
  ⟨fun h a b e => necessary.mp (fun d k => h d k a b e),
   fun h _ k a b e => back k (h a b e)⟩

def union (R S : Order E) : Order E := fun a b => R a b ∨ S a b

theorem link : Closed (union R S) d ↔ Closed R d ∧ Closed S d := by
  constructor
  · exact fun h => ⟨fun a b e => h a b (.inl e), fun a b e => h a b (.inr e)⟩
  rintro ⟨h,k⟩ a b (e|e)
  · exact h a b e
  exact k a b e

/-- No finite-support condition on forbidden patterns. A cut is bad
if all positive events are in it and every negative event is out. -/
def Blocks (R : Order E) (pos neg : Cut E) := ∀ d, Closed R d →
  (∀ a, pos a → d a) → ¬ (∀ b, neg b → ¬d b)

theorem separation (pos neg : Cut E) :
    Blocks R pos neg ↔ ∃ b a, neg b ∧ pos a ∧ Path R b a := by
  classical
  constructor
  · intro h
    let down := fun x => ∃ y, pos y ∧ Path R x y
    have cl : Closed R down := by
      rintro x y e ⟨z,m,p⟩
      exact ⟨z,m,.push e p⟩
    apply Classical.byContradiction
    intro miss
    apply h down cl (fun x m => ⟨x,m,.stay⟩)
    rintro b n ⟨a,m,p⟩
    exact miss ⟨b,a,n,m,p⟩
  rintro ⟨b,a,n,m,p⟩ d cl yes no
  exact no b n (back cl p (yes a m))

/-- A local obligation is active between two distinct events. These
may be start and end sentinels. Each reader changes rule once. -/
structure Span (E : Type) where
  enter : E
  leave : E
  change : E
  old : Prop
  fresh : Prop

def Serves (s : Span E) (d : Cut E) := d s.enter → ¬d s.leave →
  (¬d s.change → s.old) ∧ (d s.change → s.fresh)

def Need (s : Span E) : Order E := fun x y =>
  (¬s.old ∧ x = s.change ∧ y = s.enter) ∨
  (¬s.fresh ∧ x = s.leave ∧ y = s.change)

theorem sufficient {s : Span E} (h : Closed (Need s) d) : Serves s d := by
  intro on off
  constructor
  · intro before
    exact Classical.byContradiction fun n => before (h _ _ (.inl ⟨n,rfl,rfl⟩) on)
  intro after
  exact Classical.byContradiction fun n => off (h _ _ (.inr ⟨n,rfl,rfl⟩) after)

/-- An unrealizable exposure can be omitted. Otherwise every edge is
forced. This direction also detects a switch that is too early, even
when the new client will see the obligation only in the future. -/
theorem forced (s : Span E) :
    (∀ d, Closed R d → Serves s d) ↔
      Path R s.leave s.enter ∨ ∀ x y, Need s x y → Path R x y := by
  constructor
  · intro good
    by_cases h : Path R s.leave s.enter
    · exact .inl h
    right
    rintro _ _ (⟨no,rfl,rfl⟩|⟨no,rfl,rfl⟩)
    · exact Classical.byContradiction fun n =>
        no ((good _ (principal R s.enter) .stay h).1 n)
    let d := fun x => Path R x s.enter ∨ Path R x s.change
    have cl : Closed R d := by
      rintro x y e (p|p)
      · exact .inl (.push e p)
      exact .inr (.push e p)
    exact Classical.byContradiction fun n =>
      no ((good d cl (.inl .stay) (fun p => p.elim h n)).2 (.inr .stay))
  rintro (skip|need) d cl
  · exact fun yes no => False.elim (no (back cl skip yes))
  exact sufficient (implements.mpr need d cl)

def derive (R : Order E) (spans : I → Span E) : Order E :=
  union R (fun a b => ∃ i, Need (spans i) a b)

theorem sound {spans : I → Span E} (h : Closed (derive R spans) d) :
    Closed R d ∧ ∀ i, Serves (spans i) d :=
  ⟨(link.mp h).1,fun i => sufficient (fun x y e => (link.mp h).2 x y ⟨i,e⟩)⟩

theorem weakest (spans : I → Span E)
    (live : ∀ i, ¬Path S (spans i).leave (spans i).enter) :
    (∀ d, Closed S d → Closed R d ∧ ∀ i, Serves (spans i) d) ↔
    ∀ d, Closed S d → Closed (derive R spans) d := by
  constructor
  · intro h
    apply implements.mpr
    rintro x y (e|⟨i,e⟩)
    · exact implements.mp (fun d cl => (h d cl).1) x y e
    exact ((forced _).mp (fun d cl => (h d cl).2 i)).resolve_left (live i) x y e
  exact fun h d cl => sound (h d cl)

/-- In a completed history obligations apply to each prefix. The same
dependencies are necessary even if the scheduler can branch on its past. -/
def Respects (R : Order E) (whenAt : E → Nat) :=
  ∀ x y, R x y → whenAt x ≤ whenAt y

theorem histories (spans : I → Span E) (whenAt : E → Nat)
    (nonempty : ∀ i, whenAt (spans i).enter < whenAt (spans i).leave) :
    Respects (derive R spans) whenAt ↔
      Respects R whenAt ∧ ∀ t i, Serves (spans i) (fun x => whenAt x ≤ t) := by
  constructor
  · intro h
    refine ⟨fun x y e => h x y (.inl e),fun t i => ?_⟩
    exact sufficient (fun x y e m => Nat.le_trans (h x y (.inr ⟨i,e⟩)) m)
  rintro ⟨b,ok⟩ _ _ (e|⟨i,(⟨no,rfl,rfl⟩|⟨no,rfl,rfl⟩)⟩)
  · exact b _ _ e
  · exact Classical.byContradiction fun n =>
      no ((ok _ i (Nat.le_refl _) (Nat.not_le.mpr (nonempty i))).1 n)
  apply Classical.byContradiction
  intro n
  have upper := Nat.lt_of_not_ge n
  have off := Nat.max_lt.mpr ⟨nonempty i,upper⟩
  exact no ((ok _ i (Nat.le_max_left _ _) (Nat.not_le.mpr off)).2 (Nat.le_max_right _ _))

/-- Exact observable cuts, including all paths through hidden actions. -/
def visible (R : Order E) (see : V → E) : Order V :=
  fun i j => Path R (see i) (see j)

theorem projection (see : V → E) (c : Cut V) :
    Closed (visible R see) c ↔ ∃ d, Closed R d ∧ ∀ i, d (see i) ↔ c i := by
  constructor
  · intro h
    refine ⟨fun x => ∃ j, c j ∧ Path R x (see j),?_,?_⟩
    · rintro x y e ⟨j,m,p⟩
      exact ⟨j,m,.push e p⟩
    exact fun i => ⟨fun ⟨j,m,p⟩ => h i j p m,fun m => ⟨i,m,.stay⟩⟩
  rintro ⟨d,cl,eq⟩ i j p m
  exact (eq i).mp (back cl p ((eq j).mpr m))

/-- Project each component to the common interface before linking.
The shared names are the only shared events. -/
theorem projectedLink {F : Type} {U : Order F} (f : V → E) (g : V → F) (c : Cut V) :
    Closed (union (visible R f) (visible U g)) c ↔
      ∃ d e, Closed R d ∧ Closed U e ∧ (∀ i, d (f i) ↔ c i) ∧ (∀ i, e (g i) ↔ c i) := by
  rw [link,projection,projection]
  exact ⟨fun ⟨⟨d,r,x⟩,⟨e,s,y⟩⟩ => ⟨d,e,r,s,x,y⟩,
    fun ⟨d,e,r,s,x,y⟩ => ⟨⟨d,r,x⟩,⟨e,s,y⟩⟩⟩

/-- A live change may compile the unfinished suffix on its own. -/
def pending (R : Order E) (d : Cut E) : Order E :=
  fun x y => R x y ∧ ¬d x ∧ ¬d y

theorem resume (old : Closed R d) {more : Cut E} (apart : ∀ x, more x → ¬d x) :
    Closed R (fun x => d x ∨ more x) ↔ Closed (pending R d) more := by
  constructor
  · rintro h x y ⟨e,n,_⟩ p
    exact (h x y e (.inr p)).resolve_left n
  intro h x y e m
  rcases m with k|k
  · exact .inl (old x y e k)
  by_cases p : d x
  · exact .inl p
  exact .inr (h x y ⟨e,p,apart y k⟩ k)

/-! Sharing a private switch. Each local obligation supplies predecessor
and successor sets. A single switch serving all obligations with the
same code must be after every predecessor and before every successor. -/
variable {B : Type} {left right : I → Cut E} {code : I → B}

def Fits (left right : I → Cut E) (code : I → B) (d : Cut E) (done : Cut B) :=
  ∀ i, (done (code i) → ∀ x, left i x → d x) ∧ (∀ y, right i y → d y → done (code i))

def joins (left right : I → Cut E) (code : I → B) : Order E :=
  fun x y => ∃ i j, code i = code j ∧ left i x ∧ right j y

theorem eliminate : (∃ done, Fits left right code d done) ↔
    Closed (joins left right code) d := by
  constructor
  · rintro ⟨done,h⟩ x y ⟨i,j,eq,l,r⟩ m
    exact (h i).1 (eq.symm ▸ (h j).2 y r m) x l
  intro cl
  refine ⟨fun b => ∃ j y, b = code j ∧ right j y ∧ d y,?_⟩
  intro i
  constructor
  · rintro ⟨j,y,e,r,m⟩ x l
    exact cl x y ⟨i,j,e,l,r⟩ m
  exact fun y r m => ⟨i,y,rfl,r,m⟩

def Free (R : Order E) (left right : I → Cut E) (code : I → B) :=
  ∀ d, Closed R d → ∃ done, Fits left right code d done

theorem hidden : Free R left right code ↔
    ∀ i j, code i = code j → ∀ x y, left i x → right j y → Path R x y := by
  constructor
  · intro h i j eq x y l r
    exact implements.mp (fun d cl => eliminate.mp (h d cl)) x y ⟨i,j,eq,l,r⟩
  intro h d cl
  apply eliminate.mpr
  rintro x y ⟨i,j,e,l,r⟩
  exact back cl (h i j e x y l r)

def Earlier (R : Order E) (x y : E) := Path R x y ∧ x ≠ y
def Ranked (R : Order E) (t : E → Nat) := ∀ x y, R x y → t x < t y

theorem monotone {t : E → Nat} (rank : Ranked R t) (p : Path R a b) : t a ≤ t b := by
  induction p with
  | stay => exact Nat.le_refl _
  | push e _ ih => exact Nat.le_trans (Nat.le_of_lt (rank _ _ e)) ih

theorem strict {t : E → Nat} (rank : Ranked R t) (p : Earlier R a b) : t a < t b := by
  obtain ⟨p,ne⟩ := p
  cases p with
  | stay => exact False.elim (ne rfl)
  | push e q => exact Nat.lt_of_lt_of_le (rank _ _ e) (monotone rank q)

/-- A cut projection alone permits simultaneous activation with a
visible event. An executable internal action needs a strict gap. -/
def Clash (R : Order E) (left right : I → Cut E) (i j : I) :=
  ∃ x y, left i x ∧ right j y ∧ ¬Earlier R x y

def Coloring (R : Order E) (left right : I → Cut E) (code : I → B) :=
  ∀ i j, Clash R left right i j → code i ≠ code j

def Between (left right : I → Cut E) (code : I → B) (t : E → Nat) (stamp : B → Nat) :=
  ∀ i, (∀ x, left i x → 2*t x + 1 < stamp (code i)) ∧
    (∀ y, right i y → stamp (code i) < 2*t y + 1)

/-- Choose the first gap after every predecessor. The bound only
concerns the given timeline. It need not enumerate events or codes. -/
theorem place {t : E → Nat} (rank : Ranked R t) (cap : ∃ n, ∀ x, t x < n)
    (ok : Coloring R left right code) : ∃ stamp, Between left right code t stamp := by
  classical
  let Ready := fun b n => ∀ i x, code i = b → left i x → t x < n
  have least : ∀ b, ∃ n, Ready b n ∧ ∀ m, Ready b m → n ≤ m := by
    intro b
    obtain ⟨n,c⟩ := cap
    have someReady : Ready b n := fun _ x _ _ => c x
    clear c
    induction n with
    | zero => exact ⟨0,someReady,fun m _ => Nat.zero_le m⟩
    | succ n ih =>
      by_cases k : Ready b n
      · exact ih k
      exact ⟨n+1,someReady,fun m h => Nat.lt_of_not_ge fun e =>
        k (fun i x g l => Nat.lt_of_lt_of_le (h i x g l) e)⟩
  let gap := fun b => Classical.choose (least b)
  have spec := fun b => Classical.choose_spec (least b)
  refine ⟨fun b => 2 * gap b,?_⟩
  intro i
  constructor
  · intro x l
    have e : t x < gap (code i) := (spec _).1 i x rfl l
    change 2*t x + 1 < 2*gap (code i)
    omega
  intro y r
  have e : gap (code i) ≤ t y := by
    apply (spec _).2
    intro j x eq l
    exact strict rank (Classical.byContradiction fun h => ok j i ⟨x,y,l,r,h⟩ eq)
  change 2*gap (code i) < 2*t y + 1
  omega

theorem colorExact {t : E → Nat} (rank : Ranked R t) (cap : ∃ n, ∀ x, t x < n) :
    Coloring R left right code ↔
      Free R left right code ∧ ∃ stamp, Between left right code t stamp := by
  constructor
  · intro ok
    refine ⟨hidden.mpr ?_,place rank cap ok⟩
    intro i j same x y l r
    exact (Classical.byContradiction fun bad =>
      ok i j ⟨x,y,l,r,bad⟩ same : Earlier R x y).1
  rintro ⟨free,stamp,time⟩ i j ⟨x,y,l,r,bad⟩ eq
  apply bad
  refine ⟨hidden.mp free i j eq x y l r,?_⟩
  rintro rfl
  have a := (time i).1 x l
  have b := (time j).2 x r
  rw [eq] at a
  omega

/-! Irredundant enforcement relative to causality already supplied.
Only direct precedence edges on the same event alphabet are priced. -/
def Cover (R : Order E) (x y : E) :=
  Earlier R x y ∧ ∀ z, Path R x z → Path R z y → z = x ∨ z = y

def Add (base R : Order E) (x y : E) := Cover R x y ∧ ¬Path base x y

def Exact (R S : Order E) := ∀ d, Closed R d ↔ Closed S d

theorem paths (eq : Exact R S) (x y : E) : Path R x y ↔ Path S x y := by
  rw [← necessary,← necessary]
  exact ⟨fun h d k => h d ((eq d).mpr k),fun h d k => h d ((eq d).mp k)⟩

theorem factor (eq : Exact R S) (h : Cover R a b) : S a b := by
  have p := (paths eq a b).mp h.1.1
  have go : ∀ x, Path S x b → x = a → S a b := by
    intro x q
    clear p
    induction q with
    | stay => exact fun e => False.elim (h.1.2 e.symm)
    | @push x y _ g tail ih =>
      rintro rfl
      rcases h.2 y ((paths eq _ _).mpr (edge g)) ((paths eq _ _).mpr tail) with e|e
      · exact ih h e
      exact e ▸ g
  exact go a p rfl

theorem lower (eq : Exact R (union S T)) (h : Add S R a b) : T a b :=
  (factor eq h.1).resolve_left (fun e => h.2 (edge e))

theorem realize {t : E → Nat} (rank : Ranked R t)
    (given : ∀ x y, S x y → Path R x y) : Exact R (union S (Add S R)) := by
  have build : ∀ n x y, t y - t x ≤ n → Path R x y → Path (union S (Add S R)) x y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y le xy
      by_cases e : x = y
      · subst y; exact .stay
      by_cases has : Path S x y
      · exact extend (fun _ _ g => edge (.inl g)) has
      by_cases short : ∃ z, Earlier R x z ∧ Earlier R z y
      · obtain ⟨z,l,r⟩ := short
        have lo := strict rank l
        have hi := strict rank r
        exact trans (ih (t z - t x) (by omega) x z (Nat.le_refl _) l.1)
          (ih (t y - t z) (by omega) z y (Nat.le_refl _) r.1)
      apply edge
      right
      refine ⟨⟨⟨xy,e⟩,?_⟩,has⟩
      intro z l r
      by_cases a : z = x
      · exact .inl a
      exact .inr (Classical.byContradiction (fun b => short ⟨z,⟨l,Ne.symm a⟩,r,b⟩))
  intro d
  constructor
  · refine (implements (S := union S (Add S R)) (R := R)).mpr ?_ d
    rintro x y (e|e)
    · exact given _ _ e
    exact e.1.1.1
  intro cl x y e
  exact back cl (build _ _ _ (Nat.le_refl _) (edge e))

/-- Hiding is safe under further visible dependencies. -/
theorem context (free : Free R left right code) (T : Order E) :
    Free (union R T) left right code :=
  fun d h => free d (link.mp h).1

/-- A reader changing from one exclusive site to another. The two
halves of its obligation impose exactly the bracket around its switch. -/
def departure (start lift change : E) : Span E := ⟨start,lift,change,True,False⟩
def arrival (drop finish change : E) : Span E := ⟨drop,finish,change,False,True⟩

theorem bracket (start lift drop finish change : E) :
    union (Need (departure start lift change)) (Need (arrival drop finish change)) a b ↔
      (a = lift ∧ b = change) ∨ (a = change ∧ b = drop) := by
  simp [union,Need,departure,arrival]

/-! When exposure is optional, can we preserve an arbitrary
collection of requested observations with one sound order? -/

abbrev Family (E : Type) := Cut E → Prop

def Safe (R : Order E) (spec : I → Span E) (d : Cut E) :=
  Closed R d ∧ ∀ i, Serves (spec i) d

def Supports (R : Order E) (spec : I → Span E) (F : Family E) (S : Order E) :=
  (∀ d, F d → Closed S d) ∧ ∀ d, Closed S d → Safe R spec d

def Joint (R : Order E) (spec : I → Span E) (F : Family E) :=
  ∀ d e, F d → F e → Safe R spec (fun x => d x ∧ e x) ∧ Safe R spec (fun x => d x ∨ e x)

def Seen (F : Family E) (s : Span E) := ∃ d, F d ∧ d s.enter ∧ ¬d s.leave

/-- If no requested observation exposes a span we may suppress it.
Otherwise enforce both local requirements on every cut. -/
def choose (F : Family E) (s : Span E) : Order E := fun a b =>
  (Seen F s ∧ Need s a b) ∨ (¬Seen F s ∧ a = s.leave ∧ b = s.enter)

def synthesize (R : Order E) (spec : I → Span E) (F : Family E) : Order E :=
  union R (fun a b => ∃ i, choose F (spec i) a b)

variable {spec : I → Span E} {F : Family E} {e : Cut E}

theorem safeOrder (ok : Closed (synthesize R spec F) d) : Safe R spec d := by
  refine ⟨(link.mp ok).1,fun i => ?_⟩
  by_cases active : Seen F (spec i)
  · exact sufficient (fun _ _ need => ok _ _ (.inr ⟨i,.inl ⟨active,need⟩⟩))
  exact fun yes no => False.elim (no (ok _ _ (.inr ⟨i,.inr ⟨active,rfl,rfl⟩⟩) yes))

theorem closedPair (u : Closed S d) (v : Closed S e) :
    Closed S (fun x => d x ∧ e x) ∧ Closed S (fun x => d x ∨ e x) :=
  ⟨fun a b ord h => ⟨u a b ord h.1,v a b ord h.2⟩,
   fun a b ord h => Or.imp (u a b ord) (v a b ord) h⟩

theorem jointNecessary (ok : Supports R spec F S) : Joint R spec F := by
  intro u v a b
  have both := closedPair (ok.1 u a) (ok.1 v b)
  exact ⟨ok.2 _ both.1,ok.2 _ both.2⟩

theorem requested (ok : Joint R spec F) (mem : F d) : Safe R spec d := by
  have eq : (fun x => d x ∧ d x) = d := by funext x; simp
  exact eq ▸ (ok d d mem mem).1

/-- Only two requested cuts are ever needed to refute one order.
A witness exposing a span can be paired with each other request.
Intersection forces the old test and union forces the new test. -/
theorem synthesizeCorrect (ok : Joint R spec F) :
    Supports R spec F (synthesize R spec F) := by
  refine ⟨?_,fun _ cl => safeOrder cl⟩
  rintro d mem x y (base|⟨i,rule⟩)
  · exact (requested ok mem).1 _ _ base
  rcases rule with ⟨⟨e,m,inside,outside⟩,need⟩ | ⟨skip,rfl,rfl⟩
  · have pair := ok d e mem m
    rcases need with ⟨old,rfl,rfl⟩|⟨fresh,rfl,rfl⟩
    · intro enter
      have service := pair.1.2 i ⟨enter,inside⟩ (fun h => outside h.2)
      exact Classical.byContradiction fun no => old (service.1 (fun h => no h.1))
    intro changed
    apply Classical.byContradiction
    intro no
    have service := pair.2.2 i (.inr inside) (fun h => h.elim no outside)
    exact fresh (service.2 (.inl changed))
  exact fun enter => Classical.byContradiction fun no => skip ⟨d,mem,enter,no⟩

theorem pairTest : (∃ S, Supports R spec F S) ↔ Joint R spec F :=
  ⟨fun ⟨_,h⟩ => jointNecessary h,fun h => ⟨_,synthesizeCorrect h⟩⟩

/-- A fixed pair suffices to challenge every candidate. -/
theorem obstruction : (¬∃ S, Supports R spec F S) ↔
    ∃ d e, F d ∧ F e ∧ ∀ S, (∀ t, Closed S t → Safe R spec t) →
      ¬(Closed S d ∧ Closed S e) := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro miss
    apply no
    apply pairTest.mpr
    intro d e u v
    apply Classical.byContradiction
    intro bad
    refine miss ⟨d,e,u,v,?_⟩
    rintro S sound ⟨a,b⟩
    have pair := closedPair a b
    exact bad ⟨sound _ pair.1,sound _ pair.2⟩
  rintro ⟨d,e,u,v,bad⟩ ⟨S,h⟩
  exact bad S h.2 ⟨h.1 d u,h.1 e v⟩

/-- A pointwise safe observation is attainable by some sound order.
Coincident occurrences are allowed. -/
theorem attainable (ok : Safe R spec d) :
    ∃ S, Closed S d ∧ ∀ e, Closed S e → Safe R spec e := by
  have pair : Joint R spec (fun e => e = d) := by
    rintro _ _ rfl rfl
    simpa only [and_self,or_self] using ok
  have sol := synthesizeCorrect pair
  exact ⟨_,sol.1 d rfl,sol.2⟩

def Greatest (R : Order E) (spec : I → Span E) (S : Order E) :=
  (∀ d, Closed S d → Safe R spec d) ∧
  ∀ T, (∀ d, Closed T d → Safe R spec d) → ∀ d, Closed T d → Closed S d

theorem universal : Greatest R spec S ↔ Supports R spec (Safe R spec) S := by
  constructor
  · intro h
    refine ⟨?_,h.1⟩
    intro d ok
    obtain ⟨T,mem,safe⟩ := attainable ok
    exact h.2 T safe d mem
  exact fun h => ⟨h.2,fun _ safe d mem => h.1 d (safe d mem)⟩

theorem greatestIff : (∃ S, Greatest R spec S) ↔ Joint R spec (Safe R spec) := by
  simp only [universal,pairTest]

/-- Group requests by a policy identifier fixed before execution.
A self-conflict detects an unsafe request. Pairwise compatibility
suffices even for infinite classes on infinite alphabets. -/
theorem policyCover {W : Type} (ask : W → Cut E) (code : W → B) :
    (∃ plans : B → Order E, (∀ b d, Closed (plans b) d → Safe R spec d) ∧
      ∀ w, Closed (plans (code w)) (ask w)) ↔
    ∀ u v, code u = code v →
      Safe R spec (fun x => ask u x ∧ ask v x) ∧ Safe R spec (fun x => ask u x ∨ ask v x) := by
  constructor
  · rintro ⟨plans,sound,covers⟩ u v same
    have first := covers u
    rw [same] at first
    have pair := closedPair first (covers v)
    exact ⟨sound _ _ pair.1,sound _ _ pair.2⟩
  intro good
  let group := fun b d => ∃ w, code w = b ∧ ask w = d
  have joint : ∀ b, Joint R spec (group b) := by
    rintro b _ _ ⟨u,lu,rfl⟩ ⟨v,lv,rfl⟩
    exact good u v (lu.trans lv.symm)
  exact ⟨fun b => synthesize R spec (group b),fun _ _ h => safeOrder h,
    fun w => (synthesizeCorrect (joint _)).1 _ ⟨w,rfl,rfl⟩⟩

end Koto.Castoff
