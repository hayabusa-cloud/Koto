import Proof.Tether

/-! Private requests and public reconfiguration. The environment chooses
an edge. The mover knows the reached state and may replace the current
decoder before serving this demand. The reader sees only the decoder
and a marker. No finiteness or termination assumption on the world. -/
namespace Koto.Gybe
open scoped Classical

abbrev World (S A : Type) := S → A → S → Prop
abbrev Menu (B A : Type) := B → A → Prop
abbrev Region (S B : Type) := Nat → S → B → Prop

variable {S A B : Type} {r : World S A} {h : Menu B A}
  {s t u : S} {d e : B} {a : A} {m n k : Nat}

def Covers (h : Menu B A) (d : B) (p : A → Prop) := ∀ a, p a → h d a

def Fits (h : Menu B A) (p : A → Prop) := ∃ d, Covers h d p

def add (a : A) (p : A → Prop) : A → Prop := fun b => b = a ∨ p b

theorem split : Covers h d (add a p) ↔ h d a ∧ Covers h d p := by
  constructor
  · exact fun ok => ⟨ok _ (.inl rfl),fun _ m => ok _ (.inr m)⟩
  rintro ⟨x,y⟩ b (rfl|m)
  · exact x
  exact y _ m

inductive Path (r : World S A) : S → S → Prop
  | refl {s : S} : Path r s s
  | more {s t u : S} {a : A} : r s a t → Path r t u → Path r s u

/-- A postfixed strategy certificate. The disjunction is inside the
edge quantifier. A paid move may choose any page serving this edge. -/
def Reply (h : Menu B A) (w : Region S B) (n : Nat) (d : B) (a : A) (t : S) :=
  (h d a ∧ w n t d) ∨ ∃ m e, n = m+1 ∧ h e a ∧ w m t e

def Closed (r : World S A) (h : Menu B A) (w : Region S B) :=
  ∀ n s d, w n s d → ∀ a t, r s a t → Reply h w n d a t

def Wins (r : World S A) (h : Menu B A) (n : Nat) (s : S) (d : B) :=
  ∃ w, Closed r h w ∧ w n s d

theorem unfoldWin (r : World S A) (h : Menu B A) : Closed r h (Wins r h) := by
  rintro n s d ⟨w,safe,live⟩ a t edge
  rcases safe _ _ _ live _ _ edge with ⟨hit,yes⟩|⟨m,e,eq,hit,yes⟩
  · exact .inl ⟨hit,w,safe,yes⟩
  exact .inr ⟨m,e,eq,hit,w,safe,yes⟩

theorem spare (ok : Wins r h m s d) (le : m ≤ n) : Wins r h n s d := by
  refine ⟨fun n t e => ∃ b, b ≤ n ∧ Wins r h b t e,?_,m,le,ok⟩
  rintro j x y ⟨b,l,w⟩ a u edge
  rcases unfoldWin _ _ _ _ _ w _ _ edge with ⟨hit,v⟩|⟨z,p,eq,hit,v⟩
  · exact .inl ⟨hit,b,l,v⟩
  exact .inr ⟨j-1,p,by omega,hit,z,by omega,v⟩

/-- Either the initial page is still installed or at least one
publication has been spent. This also covers speculative replacements. -/
theorem follow (ok : Wins r h n s d) (path : Path r s t) :
    Wins r h n t d ∨ ∃ m e, n = m+1 ∧ Wins r h m t e := by
  induction path generalizing n d with
  | refl => exact .inl ok
  | more edge _ ih =>
    rcases unfoldWin _ _ _ _ _ ok _ _ edge with ⟨_,w⟩|⟨b,e,rfl,_,w⟩
    · exact ih w
    right
    rcases ih w with x|⟨m,f,eq,x⟩
    · exact ⟨b,e,rfl,x⟩
    exact ⟨b,f,rfl,spare x (by omega)⟩

/-- Eliminate the page parameter. At level n+1 test only the *last*
edge and the preceding level at its target. Earlier edges merely
witness reachability. Reachability can contain unbounded loops. -/
def Need (r : World S A) (h : Menu B A) : Nat → S → A → Prop
  | 0, s, a => ∃ x y, Path r s x ∧ r x a y
  | n+1, s, a => ∃ x y, Path r s x ∧ r x a y ∧ ¬ Fits h (add a (Need r h n y))

theorem necessary (ok : Wins r h n s d) : Covers h d (Need r h n s) := by
  induction n generalizing s d with
  | zero =>
    rintro a ⟨x,y,p,edge⟩
    rcases follow ok p with w|⟨_,_,eq,_⟩
    · rcases unfoldWin _ _ _ _ _ w _ _ edge with ⟨hit,_⟩|⟨_,_,eq,_⟩
      · exact hit
      omega
    omega
  | succ n ih =>
    rintro a ⟨x,y,p,edge,impossible⟩
    have no : ∀ e, h e a → Wins r h n y e → False :=
      fun e hit yes => impossible ⟨e,split.mpr ⟨hit,ih yes⟩⟩
    rcases follow ok p with w|⟨m,e,eq,w⟩
    · rcases unfoldWin _ _ _ _ _ w _ _ edge with ⟨hit,_⟩|⟨m,e,eq,hit,yes⟩
      · exact hit
      have : m = n := by omega
      subst m
      exact False.elim (no e hit yes)
    rcases unfoldWin _ _ _ _ _ w _ _ edge with ⟨hit,yes⟩|⟨j,b,lt,hit,yes⟩
    · exact False.elim (no e hit (spare yes (by omega)))
    exact False.elim (no b hit (spare yes (by omega)))

theorem inheritEdge (edge : r s a t) (ok : Covers h d (Need r h n s)) :
    Covers h d (Need r h n t) := by
  cases n with
  | zero =>
    rintro c ⟨x,y,p,w⟩
    exact ok c ⟨x,y,.more edge p,w⟩
  | succ n =>
    rintro c ⟨x,y,p,w,no⟩
    exact ok c ⟨x,y,.more edge p,w,no⟩

theorem lazy (edge : r s a t) (ok : Covers h d (Need r h n s)) (miss : ¬ h d a) :
    ∃ m, n = m+1 ∧ Fits h (add a (Need r h m t)) := by
  cases n with
  | zero => exact False.elim (miss (ok _ ⟨s,t,.refl,edge⟩))
  | succ n =>
    exact ⟨n,rfl,Classical.byContradiction fun no => miss (ok _ ⟨s,t,.refl,edge,no⟩)⟩

theorem exact : Wins r h n s d ↔ Covers h d (Need r h n s) := by
  refine ⟨necessary,fun ok => ⟨fun m x b => Covers h b (Need r h m x),?_,ok⟩⟩
  intro m x b cov c y edge
  by_cases hit : h b c
  · exact .inl ⟨hit,inheritEdge edge cov⟩
  obtain ⟨l,rfl,e,yes⟩ := lazy edge cov hit
  exact .inr ⟨l,e,rfl,split.mp yes⟩

/-! Finite challenges. A different strategy may be used at each
depth. No finite branching assumption on the challenger or responder. -/
def Play (r : World S A) (h : Menu B A) : Nat → Region S B
  | 0, _, _, _ => True
  | z+1, n, s, d => ∀ a t, r s a t → Reply h (Play r h z) n d a t

theorem truncate (ok : Wins r h n s d) (z : Nat) : Play r h z n s d := by
  induction z generalizing s d n with
  | zero => trivial
  | succ z ih =>
    intro a t edge
    rcases unfoldWin _ _ _ _ _ ok _ _ edge with ⟨hit,v⟩|⟨m,b,eq,hit,v⟩
    · exact .inl ⟨hit,ih v⟩
    exact .inr ⟨m,b,eq,hit,ih v⟩

theorem weaken {z j : Nat} (ok : Play r h z n s d) (depth : j ≤ z) (money : n ≤ m) :
    Play r h j m s d := by
  induction j generalizing z s d n m with
  | zero => trivial
  | succ j ih =>
    cases z with
    | zero => omega
    | succ z =>
      intro a t edge
      rcases ok _ _ edge with ⟨hit,v⟩|⟨b,e,eq,hit,v⟩
      · exact .inl ⟨hit,ih v (by omega) money⟩
      exact .inr ⟨m-1,e,by omega,hit,ih v (by omega) (by omega)⟩

/-- A fixed horizon forcing a particular hit at a descendant can be
lifted to *all* candidate initial pages. Paid escapes must be excluded
at the terminal edge, even when the escape happens on the way in. -/
theorem liftPath {x y : S} {z : Nat} (path : Path r s x) (edge : r x a y)
    (no : ∀ m e, m < n → h e a → ¬ Play r h z m y e) :
    ∃ j, ∀ d, Play r h j n s d → h d a := by
  suffices go : ∃ j, ∀ d m, m ≤ n → Play r h j m s d → m = n ∧ h d a by
    obtain ⟨j,w⟩ := go
    exact ⟨j,fun _ yes => (w _ _ (Nat.le_refl _) yes).2⟩
  induction path with
  | refl =>
    refine ⟨z+1,?_⟩
    intro b m le yes
    rcases yes _ _ edge with ⟨hit,v⟩|⟨l,c,eq,hit,v⟩
    · exact ⟨Nat.le_antisymm le (Nat.le_of_not_gt (fun lt => no _ _ lt hit v)),hit⟩
    exact False.elim (no l c (by omega) hit v)
  | more e _ ih =>
    obtain ⟨j,w⟩ := ih edge
    refine ⟨j+1,?_⟩
    intro b m le yes
    rcases yes _ _ e with ⟨_,v⟩|⟨l,c,eq,_,v⟩
    · exact w _ _ le v
    have := (w c l (by omega) v).1
    omega

def Compact (h : Menu B A) :=
  ∀ p, ¬ Fits h p → ∃ xs : List A, (∀ a ∈ xs, p a) ∧ ¬ Fits h (· ∈ xs)

/-- Only countable chains of simultaneous requirements have to
admit a limit, even when each level is uncountable. -/
def ChainClosed (h : Menu B A) :=
  ∀ p : Nat → A → Prop, (∀ i j, i ≤ j → ∀ a, p i a → p j a) →
    (∀ i, Fits h (p i)) → Fits h (fun a => ∃ i, p i a)

theorem compactChain (small : Compact h) : ChainClosed h := by
  intro p inc all
  apply Classical.byContradiction
  intro no
  obtain ⟨xs,sub,fail⟩ := small _ no
  have spill : ∃ i, ∀ a ∈ xs, p i a := by
    clear fail
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨i,hi⟩ := sub x List.mem_cons_self
      obtain ⟨j,hj⟩ := ih fun a m => sub a (List.mem_cons_of_mem _ m)
      refine ⟨max i j,?_⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact inc i _ (by omega) _ hi
      exact inc j _ (by omega) _ (hj a m)
  obtain ⟨i,ok⟩ := spill
  obtain ⟨d,w⟩ := all i
  exact fail ⟨d,fun a m => w _ (ok a m)⟩

/-- Filter the plays at level j by any entrance condition. The
labels common to every remaining page form an increasing chain.
This yields one page for all individually forced labels. -/
theorem uniform (closed : ChainClosed h) {p : A → Prop} {gate : B → Prop}
    (each : ∀ a, p a → ∃ j, ∀ d, Play r h j n s d → gate d → h d a)
    (all : ∀ j, ∃ d, Play r h j n s d ∧ gate d) : Fits h p := by
  let q := fun j a => ∀ d, Play r h j n s d → gate d → h d a
  have inc : ∀ i j, i ≤ j → ∀ a, q i a → q j a :=
    fun _ _ le _ w d ok => w d (weaken ok le (Nat.le_refl _))
  have fits : ∀ j, Fits h (q j) := by
    intro j
    obtain ⟨d,ok,x⟩ := all j
    exact ⟨d,fun _ m => m d ok x⟩
  obtain ⟨d,cov⟩ := closed q inc fits
  exact ⟨d,fun a m => cov a (each a m)⟩

theorem force (small : ChainClosed h) (yes : Need r h n s a) :
    ∃ j, ∀ d, Play r h j n s d → h d a := by
  induction n generalizing a s with
  | zero =>
    obtain ⟨x,y,p,f⟩ := yes
    exact liftPath (z := 0) p f fun _ _ lt => by omega
  | succ n ih =>
    obtain ⟨x,y,p,f,no⟩ := yes
    have each : ∀ c, add a (Need r h n y) c →
        ∃ j, ∀ d, Play r h j n y d → h d a → h d c := by
      rintro c (rfl|m)
      · exact ⟨0,fun _ _ hit => hit⟩
      obtain ⟨j,w⟩ := ih m
      exact ⟨j,fun d ok _ => w d ok⟩
    have block : ∃ j, ¬ ∃ d, Play r h j n y d ∧ h d a :=
      Classical.byContradiction fun bad => no (uniform small each
        (fun j => Classical.byContradiction fun empty => bad ⟨j,empty⟩))
    obtain ⟨j,fail⟩ := block
    exact liftPath (z := j) p f fun m b lt hit ok =>
      fail ⟨b,weaken ok (Nat.le_refl _) (by omega),hit⟩

theorem finite (small : ChainClosed h) :
    Wins r h n s d ↔ ∀ j, Play r h j n s d := by
  refine ⟨truncate,fun all => exact.mpr ?_⟩
  intro a m
  obtain ⟨j,w⟩ := force small m
  exact w d (all j)

theorem initial (small : ChainClosed h) :
    Fits h (Need r h n s) ↔ ∀ j, ∃ d, Play r h j n s d := by
  constructor
  · rintro ⟨d,p⟩ j
    exact ⟨d,truncate (exact.mpr p) j⟩
  intro all
  refine uniform (r := r) (n := n) (s := s) small (gate := fun _ => True) ?_ ?_
  · intro a mem
    obtain ⟨j,w⟩ := force small mem
    exact ⟨j,fun d yes _ => w d yes⟩
  intro j
  obtain ⟨d,ok⟩ := all j
  exact ⟨d,ok,trivial⟩

/-- The limit condition is necessary. It suffices to test budget
zero on a chain of states with a single fixed successor per state.
A repeated seed makes even empty early levels traversable. -/
def levels (p : Nat → A → Prop) (seed : A) : World Nat A :=
  fun i a j => (a = seed ∨ p i a) ∧ j = i+1

theorem horizon :
    ChainClosed h ↔ ∀ (X : Type) (w : World X A) (x : X) (n : Nat),
      (∀ j, ∃ d, Play w h j n x d) → ∃ d, Wins w h n x d := by
  constructor
  · intro closed X w x n finite
    obtain ⟨d,cover⟩ := (initial closed).mpr finite
    exact ⟨d,exact.mpr cover⟩
  intro test p inc fits
  by_cases any : ∃ a i, p i a
  · obtain ⟨seed,first,chosen⟩ := any
    let w := levels p seed
    have travel : ∀ i j, Path w i (i+j) := by
      intro i j
      induction j generalizing i with
      | zero => exact .refl
      | succ j ih =>
        rw [show i+(j+1) = i+1+j by omega]
        exact .more (a := seed) ⟨.inl rfl,rfl⟩ (ih _)
    have finite : ∀ j, ∃ d, Play w h j 0 0 d := by
      intro j
      obtain ⟨d,cov⟩ := fits (max j first)
      suffices ∀ l i, i+l ≤ j → Play w h l 0 i d from ⟨d,this j 0 (by omega)⟩
      intro l
      induction l with
      | zero => exact fun _ _ => trivial
      | succ l ih =>
        rintro i le a _ ⟨label,rfl⟩
        refine .inl ⟨cov _ ?_,ih _ (by omega)⟩
        rcases label with rfl|m
        · exact inc first _ (by omega) _ chosen
        exact inc i _ (by omega) _ m
    obtain ⟨d,ok⟩ := test Nat w 0 0 finite
    refine ⟨d,?_⟩
    rintro a ⟨i,m⟩
    have path : Path w 0 i := by simpa using travel 0 i
    exact necessary ok a ⟨i,i+1,path,.inr m,rfl⟩
  obtain ⟨d,_⟩ := fits 0
  exact ⟨d,fun a m => False.elim (any ⟨a,m⟩)⟩

/-! Finite pages over arbitrary alphabets. Infeasible simultaneous
demands always have an obstruction of exactly k+1 distinct answers. -/
abbrev Page (A : Type) (k : Nat) := {xs : List A // xs.length ≤ k}

def slots (k : Nat) : Menu (Page A k) A := fun b a => a ∈ b.val

theorem crowd {p : A → Prop} :
    ¬ Fits (slots k) p ↔
    ∃ xs : List A, xs.Nodup ∧ xs.length = k+1 ∧ ∀ a ∈ xs, p a := by
  constructor
  · intro no
    suffices go : ∀ i, i ≤ k+1 → ∃ xs : List A, xs.Nodup ∧ xs.length = i ∧ ∀ a ∈ xs, p a from
      go _ (Nat.le_refl _)
    intro i lim
    induction i with
    | zero => exact ⟨[],by simp⟩
    | succ i ih =>
      obtain ⟨xs,nd,len,sub⟩ := ih (by omega)
      have more : ∃ a, p a ∧ a ∉ xs := Classical.byContradiction fun none =>
        no ⟨⟨xs,by omega⟩,fun a mem => Classical.byContradiction fun off => none ⟨a,mem,off⟩⟩
      obtain ⟨a,mem,off⟩ := more
      exact ⟨a::xs,List.nodup_cons.mpr ⟨off,nd⟩,by simp [len],by simpa [mem] using sub⟩
  rintro ⟨xs,nd,len,sub⟩ ⟨b,all⟩
  have bound := Tether.Allocation.size (v := b.val) nd (fun {a} mem => all a (sub a mem))
  have := b.property
  omega

theorem smallPages (k : Nat) : Compact (slots (A := A) k) := by
  intro p no
  obtain ⟨xs,nd,len,sub⟩ := crowd.mp no
  exact ⟨xs,sub,crowd.mpr ⟨xs,nd,len,fun _ mem => mem⟩⟩

/-- If all states can return to each other, no finite number of
replacements gives more power than a static page. -/
theorem recurrent (back : ∀ s t : S, Path r s t) :
    Fits h (Need r h n s) ↔ Fits h (Need r h 0 s) := by
  constructor
  · intro can
    induction n generalizing s with
    | zero => exact can
    | succ n ih =>
      by_cases free : ∃ t, Fits h (Need r h n t)
      · obtain ⟨t,w⟩ := free
        obtain ⟨b,ok⟩ := ih w
        refine ⟨b,?_⟩
        rintro a ⟨x,y,_,edge⟩
        exact ok a ⟨x,y,back t x,edge⟩
      obtain ⟨d,ok⟩ := can
      refine ⟨d,?_⟩
      rintro a ⟨x,y,p,edge⟩
      refine ok a ⟨x,y,p,edge,?_⟩
      rintro ⟨b,yes⟩
      exact free ⟨y,b,(split.mp yes).2⟩
  rintro ⟨d,covers⟩
  exact ⟨d,necessary (spare (exact.mpr covers) (Nat.zero_le n))⟩

/-! Substitution at a live exit. A prefix may contain cycles, read
private choices and hand control to any residual state. The last prefix
edge and the first suffix edge share the installed page and budget. -/
variable {X : Type} {q : World S A}

abbrev Front (X S A : Type) := X → A → X ⊕ S → Prop

def plug (c : Front X S A) (r : World S A) : World (X ⊕ S) A
  | .inl x, a, t => c x a t
  | .inr s, a, .inr t => r s a t
  | .inr _, _, .inl _ => False

theorem exit (c : Front X S A) :
    Wins (plug c r) h n (.inr s) d ↔ Wins r h n s d := by
  constructor
  · rintro ⟨w,cl,initial⟩
    exact ⟨fun m x b => w m (.inr x) b,
      fun _ _ _ yes _ _ e => cl _ _ _ yes _ (.inr _) e,initial⟩
  rintro ⟨w,cl,initial⟩
  let ready : Region (X ⊕ S) B := fun m x b =>
    match x with
    | .inl _ => False
    | .inr t => w m t b
  refine ⟨ready,?_,initial⟩
  rintro m (x|t) b yes a (y|u) edge
  · exact False.elim yes
  · exact False.elim yes
  · exact False.elim edge
  exact cl m t b yes a u edge

def Refines (r q : World S A) (h : Menu B A) :=
  ∀ n s d, Wins r h n s d → Wins q h n s d

theorem extend (safe : Refines r q h) (c : Front X S A) :
    Refines (plug c r) (plug c q) h := by
  let ok : Region (X ⊕ S) B := fun n x b =>
    match x with
    | .inl i => Wins (plug c r) h n (.inl i) b
    | .inr t => Wins q h n t b
  have up : ∀ n x b, Wins (plug c r) h n x b → ok n x b := by
    rintro n (i|t) b yes
    · exact yes
    exact safe _ _ _ ((exit c).mp yes)
  intro n x b win
  refine ⟨ok,?_,up _ _ _ win⟩
  rintro m (i|t) d good a u edge
  · have old : Wins (plug c r) h m (.inl i) d := good
    rcases unfoldWin _ _ _ _ _ old a u edge with ⟨hit,w⟩|⟨j,p,eq,hit,w⟩
    · exact .inl ⟨hit,up _ _ _ w⟩
    exact .inr ⟨j,p,eq,hit,up _ _ _ w⟩
  cases u with
  | inl _ => exact False.elim edge
  | inr v => exact unfoldWin q h m t d good a v edge

/-- Tests by page and remaining publications form a complete interface
for this preorder. Quantifying over prefix worlds adds no distinctions. -/
theorem context :
    (∀ n s d, Covers h d (Need r h n s) → Covers h d (Need q h n s)) ↔
    ∀ (X : Type) (c : Front X S A), Refines (plug c r) (plug c q) h := by
  constructor
  · intro ok X c
    exact extend (fun n s d w => exact.mpr (ok n s d (necessary w))) c
  intro any n s d ok
  let c : Front Unit S A := fun _ _ _ => False
  exact necessary ((exit c).mp (any Unit c _ _ _ ((exit c).mpr (exact.mpr ok))))

/-- One installation for a family of privately selected roots. The
root is known to the mover at service time, never to the reader. -/
theorem link {I : Type} (roots : I → S) :
    (∃ d, ∀ i, Wins r h n (roots i) d) ↔ Fits h (fun a => ∃ i, Need r h n (roots i) a) := by
  constructor
  · rintro ⟨b,w⟩
    refine ⟨b,?_⟩
    rintro a ⟨i,p⟩
    exact necessary (w i) a p
  rintro ⟨b,cov⟩
  exact ⟨b,fun i => exact.mpr fun a mem => cov a ⟨i,mem⟩⟩

/-- The next forced set can be computed from the previous level
without paths in the product of the world and the set of pages. -/
def enabled (r : World S A) (s : S) (p : A → S → Prop) (a : A) :=
  ∃ x y, Path r s x ∧ r x a y ∧ p a y

theorem iterate {prev : S → A → Prop} (correct : ∀ t b, prev t b ↔ Need r h n t b) :
    Need r h (n+1) s a ↔ enabled r s (fun b t => ¬ Fits h (add b (prev t))) a := by
  have e : prev = Need r h n := by funext t b; exact propext (correct _ _)
  subst prev
  rfl

/-! An unbounded separation from choosing an implementation for each
complete path. At state i+1 the next label is entirely private. -/
def countdown : World Nat A := fun i _ j => i = j+1

theorem separation (large : ¬ Fits h (fun _ => True)) (i : Nat) (lt : n < i) :
    ∀ a, Need countdown h n i a := by
  induction n generalizing i with
  | zero =>
    intro a
    exact ⟨i,i-1,.refl,show i = i-1+1 by omega⟩
  | succ n ih =>
    intro a
    refine ⟨i,i-1,.refl,show i = i-1+1 by omega,?_⟩
    rintro ⟨b,cov⟩
    exact large ⟨b,fun q _ => cov q (.inr (ih _ (by omega) q))⟩

theorem everyStep (large : ¬ Fits h (fun _ => True)) (serve : ∀ a, ∃ d, h d a)
    (d : B) (i : Nat) : Wins countdown h n i d ↔ i ≤ n := by
  constructor
  · intro ok
    exact Nat.le_of_not_gt fun lt =>
      large ⟨d,fun a _ => necessary ok a (separation large i lt a)⟩
  intro le
  refine ⟨fun b j _ => j ≤ b,?_,le⟩
  intro b j _ enough a t edge
  obtain ⟨e,hit⟩ := serve a
  change j = t+1 at edge
  exact .inr ⟨b-1,e,by omega,hit,show t ≤ b-1 by omega⟩

/-- In the same game every completed list of k requests admits one
static page. For a causal implementation even k-1 changes can fail. -/
theorem gap (pos : 0 < k) (rich : ∃ xs : List A, xs.Nodup ∧ xs.length = k+1) :
    (∀ xs : List A, xs.length ≤ k → Fits (slots k) (· ∈ xs)) ∧
      ∀ d : Page A k, Wins countdown (slots k) n k d ↔ k ≤ n := by
  obtain ⟨xs,nd,len⟩ := rich
  have large : ¬Fits (slots (A := A) k) (fun _ => True) :=
    crowd.mpr ⟨xs,nd,len,fun _ _ => trivial⟩
  have serve : ∀ a : A, ∃ b, slots k b a :=
    fun a => ⟨⟨[a],by simp; omega⟩,List.mem_cons_self⟩
  exact ⟨fun ys le => ⟨⟨ys,le⟩,fun _ m => m⟩,fun d => everyStep large serve d k⟩

end Koto.Gybe
