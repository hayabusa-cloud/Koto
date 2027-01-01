import Proof.Gybe

/-! Which equalities between observations force extra publications?
X contains nonempty histories, possibly of unbounded length. The mover
sees the current request and remembers the earlier observations. -/
namespace Koto.Mist
open Gybe
open scoped Classical

structure Forest (X A : Type) where
  prev : X → Option X
  ask : X → A
  rank : X → Nat
  before : ∀ x y, prev x = some y → rank y < rank x

variable {X A I J : Type} {D : Forest X A} {o : X → I}
  {n k : Nat} {x y : X} {a : A}

def Recall (D : Forest X A) (o : X → I) :=
  ∀ x y, o x = o y → D.ask x = D.ask y ∧ (D.prev x).map o = (D.prev y).map o

def edge (D : Forest X A) (o : X → I) : World (Option I) A :=
  fun s a t => ∃ x, (D.prev x).map o = s ∧ D.ask x = a ∧ some (o x) = t

def Aim (D : Forest X A) (o : X → I) (w n : Nat) :=
  Fits (slots w) (Need (edge D o) (slots w) n none)

def Below (D : Forest X A) (x y : X) :=
  Path (edge D id) (some x) (D.prev y)

theorem project {s t : Option X} (p : Path (edge D id) s t) (o : X → I) :
    Path (edge D o) (s.map o) (t.map o) := by
  induction p with
  | refl => exact .refl
  | more e _ ih =>
    obtain ⟨u,rfl,rfl,rfl⟩ := e
    exact .more ⟨u,by simp,rfl,rfl⟩ ih

/-- Lift *backwards* from the given final history. No assumption that
a chosen representative has all the futures of its class. -/
theorem liftPath (r : Recall D o) {s t : Option I} (p : Path (edge D o) s t)
    {u : Option X} (last : u.map o = t) :
    ∃ v, v.map o = s ∧ Path (edge D id) v u := by
  induction p with
  | refl => exact ⟨u,last,.refl⟩
  | more e _ ih =>
    obtain ⟨q,rfl,rfl,rfl⟩ := e
    obtain ⟨_|z,h,path⟩ := ih last
    · contradiction
    exact ⟨D.prev z,(r z q (Option.some.inj h)).2,.more ⟨z,by simp,rfl,rfl⟩ path⟩

theorem earlier (r : Recall D o) :
    Path (edge D o) (some (o x)) ((D.prev y).map o) ↔
    ∃ z, o z = o x ∧ Below D z y := by
  constructor
  · intro p
    obtain ⟨_|z,h,path⟩ := liftPath r p rfl
    · contradiction
    exact ⟨z,Option.some.inj h,path⟩
  rintro ⟨z,h,path⟩
  simpa [h] using project path o

theorem joinPath {s t u : Option I} (p : Path (edge D o) s t) (q : Path (edge D o) t u) :
    Path (edge D o) s u := by
  induction p with
  | refl => exact q
  | more e _ ih => exact .more e (ih q)

theorem reachable (D : Forest X A) (o : X → I) (x : X) :
    Path (edge D o) none ((D.prev x).map o) := by
  cases h : D.prev x with
  | none => exact .refl
  | some y =>
    have := D.before x y h
    have tail : Path (edge D o) ((D.prev y).map o) (some (o y)) :=
      .more ⟨y,rfl,rfl,rfl⟩ .refl
    have first := reachable D o y
    exact joinPath first tail
termination_by D.rank x

def Forced (D : Forest X A) (o : X → I) (w : Nat) : Nat → X → Prop
  | 0, _ => True
  | n+1, x => ¬ Fits (slots w) (add (D.ask x) (Need (edge D o) (slots w) n (some (o x))))

theorem demand {s : Option I} :
    Need (edge D o) (slots k) n s a ↔
    ∃ x, Path (edge D o) s ((D.prev x).map o) ∧ D.ask x = a ∧ Forced D o k n x := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨_,_,p,z,rfl,rfl,rfl⟩
      exact ⟨z,p,rfl,trivial⟩
    rintro ⟨z,p,rfl,_⟩
    exact ⟨_,_,p,z,rfl,rfl,rfl⟩
  | succ n =>
    constructor
    · rintro ⟨_,_,p,⟨z,rfl,rfl,rfl⟩,no⟩
      exact ⟨z,p,rfl,no⟩
    rintro ⟨z,p,rfl,no⟩
    exact ⟨_,_,p,⟨z,rfl,rfl,rfl⟩,no⟩

theorem other {p : A → Prop} :
    ¬ Fits (slots k) (add a p) ↔
    ∃ xs : List A, (a :: xs).Nodup ∧ xs.length = k ∧ ∀ b ∈ xs, p b := by
  constructor
  · intro no
    suffices go : ∀ i, i ≤ k → ∃ xs : List A, (a :: xs).Nodup ∧ xs.length = i ∧ ∀ b ∈ xs, p b from
      go k (Nat.le_refl _)
    intro i lim
    induction i with
    | zero => exact ⟨[],by simp⟩
    | succ i ih =>
      obtain ⟨xs,nd,len,sub⟩ := ih (by omega)
      have more : ∃ b, p b ∧ b ∉ a :: xs := by
        apply Classical.byContradiction
        intro h
        refine no ⟨⟨a :: xs,by simp [len,lim]⟩,?_⟩
        rintro b (rfl|mem)
        · exact List.mem_cons_self
        exact Classical.byContradiction fun off => h ⟨b,mem,off⟩
      obtain ⟨b,mem,off⟩ := more
      refine ⟨b::xs,?_,by simp [len],by simpa [mem] using sub⟩
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd off ⊢
      exact ⟨⟨Ne.symm off.1,nd.1⟩,off.2,nd.2⟩
  rintro ⟨xs,nd,len,sub⟩
  refine crowd.mpr ⟨a::xs,nd,by simp [len],?_⟩
  intro b mem
  exact (List.mem_cons.mp mem).imp_right (sub b)

abbrev Pairs (X : Type) := List (X × X)

def Same (o : X → I) (cs : Pairs X) := ∀ p ∈ cs, o p.1 = o p.2

/-- A finite, observation-independent derivation. Each branch either
uses the given history or crosses a declared equality before going
strictly below that prefix. -/
def Tree (D : Forest X A) (w : Nat) (cs : Pairs X) : Nat → X → Prop
  | 0, _ => True
  | n+1, x => ∃ xs : List A, (D.ask x :: xs).Nodup ∧ xs.length = w ∧
      ∀ a ∈ xs, ∃ z y, (x = z ∨ (x,z) ∈ cs) ∧ Below D z y ∧ D.ask y = a ∧ Tree D w cs n y

def Block (D : Forest X A) (w n : Nat) (cs : Pairs X) :=
  ∃ xs : List A, xs.Nodup ∧ xs.length = w + 1 ∧
    ∀ a ∈ xs, ∃ x, D.ask x = a ∧ Tree D w cs n x

variable {cs ds : Pairs X}

theorem weakenTree (h : Tree D k cs n x) (sub : cs ⊆ ds) : Tree D k ds n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨xs,nd,len,all⟩ := h
    refine ⟨xs,nd,len,?_⟩
    intro b m
    obtain ⟨z,y,e,p,l,t⟩ := all b m
    exact ⟨z,y,e.imp_right (fun u => sub u),p,l,ih t⟩

theorem forceTree (same : Same o cs) (t : Tree D k cs n x) : Forced D o k n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨xs,nd,len,all⟩ := t
    refine other.mpr ⟨xs,nd,len,?_⟩
    intro b m
    obtain ⟨z,y,e,p,l,h⟩ := all b m
    have eq : o x = o z := e.elim (congrArg o) (same (x,z))
    refine demand.mpr ⟨y,?_,l,ih h⟩
    rw [eq]
    exact project p o

theorem refute (h : Block D k n cs) (same : Same o cs) : ¬ Aim D o k n := by
  obtain ⟨xs,nd,len,all⟩ := h
  refine crowd.mpr ⟨xs,nd,len,?_⟩
  intro b m
  obtain ⟨y,l,t⟩ := all b m
  exact demand.mpr ⟨y,reachable _ _ _,l,forceTree same t⟩

theorem gather {p : A → Pairs X → Prop} {m : Nat} {xs : List A}
    (inc : ∀ a c d, c ⊆ d → p a c → p a d)
    (each : ∀ a ∈ xs, ∃ c, Same o c ∧ c.length ≤ m ∧ p a c) :
    ∃ c, Same o c ∧ c.length ≤ xs.length * m ∧ ∀ a ∈ xs, p a c := by
  induction xs with
  | nil => exact ⟨[],by simp [Same]⟩
  | cons a xs ih =>
    obtain ⟨c,eq,h,u⟩ := each a List.mem_cons_self
    obtain ⟨d,eq',h',v⟩ := ih fun b m => each b (List.mem_cons_of_mem _ m)
    refine ⟨c ++ d,?_,?_,?_⟩
    · exact fun b mem => (List.mem_append.mp mem).elim (eq b) (eq' b)
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    intro b mem
    rcases List.mem_cons.mp mem with rfl|l
    · exact inc _ c _ (List.subset_append_left _ _) u
    exact inc _ d _ (List.subset_append_right _ _) (v b l)

/-- Choose the first branch's actual ancestor as representative. This
saves one equality per internal vertex, including unary vertices. -/
theorem rebase (r : Recall D o) (h : Forced D o (k+1) n x) :
    ∃ u cs, o u = o x ∧ Same o cs ∧ cs.length + 1 ≤ (k+1)^n ∧ Tree D (k+1) cs n u := by
  induction n generalizing x with
  | zero => exact ⟨x,[],rfl,by simp [Same,Tree]⟩
  | succ n ih =>
    obtain ⟨xs,nd,len,all⟩ := other.mp h
    have each : ∀ a ∈ xs, ∃ z y c, o z = o x ∧ Below D z y ∧ D.ask y = a ∧
        Same o c ∧ c.length + 1 ≤ (k+1)^n ∧ Tree D (k+1) c n y := by
      intro a m
      obtain ⟨q,p,l,t⟩ := demand.mp (all a m)
      obtain ⟨y,c,e,s,b,f⟩ := ih t
      obtain ⟨la,pr⟩ := r _ _ e
      rw [← pr] at p
      obtain ⟨z,ez,pz⟩ := (earlier r).mp p
      exact ⟨z,y,c,ez,pz,la.trans l,s,b,f⟩
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨u,y,c,e,p,l,s,b,f⟩ := each a List.mem_cons_self
      let branch := fun a (d : Pairs X) => ∃ z q, (u,z) ∈ d ∧ Below D z q ∧
        D.ask q = a ∧ Tree D (k+1) d n q
      have many : ∀ a ∈ xs, ∃ d, Same o d ∧ d.length ≤ (k+1)^n ∧ branch a d := by
        intro j m
        obtain ⟨z,q,d,ez,pz,lz,sd,bd,fd⟩ := each j (List.mem_cons_of_mem _ m)
        refine ⟨(u,z) :: d,?_,bd,z,q,List.mem_cons_self,pz,lz,weakenTree fd ?_⟩
        · intro pair mem
          rcases List.mem_cons.mp mem with rfl|t
          · exact e.trans ez.symm
          exact sd _ t
        exact List.subset_cons_of_subset _ (List.Subset.refl _)
      have inc : ∀ j d g, d ⊆ g → branch j d → branch j g := by
        rintro j d g sub ⟨z,q,mem,pz,lz,fd⟩
        exact ⟨z,q,sub mem,pz,lz,weakenTree fd sub⟩
      obtain ⟨d,sd,bd,fd⟩ := gather inc many
      refine ⟨u,c ++ d,e,fun v m => (List.mem_append.mp m).elim (s v) (sd v),?_,
        a :: xs,?_,len,?_⟩
      · have size : xs.length = k := Nat.succ.inj len
        rw [size] at bd
        rw [List.length_append,Nat.pow_succ,Nat.mul_comm _ (k+1),Nat.succ_mul]
        omega
      · rw [(r _ _ e).1]
        exact nd
      intro j m
      rcases List.mem_cons.mp m with rfl|v
      · exact ⟨u,y,.inl rfl,p,l,weakenTree f (List.subset_append_left _ _)⟩
      obtain ⟨z,q,mem,pz,lz,t⟩ := fd j v
      exact ⟨z,q,.inr (List.mem_append_right _ mem),pz,lz,
        weakenTree t (List.subset_append_right _ _)⟩

def bound (w n : Nat) := (w + 1) * (w^n - 1)

theorem obstruction (r : Recall D o) :
    ¬ Aim D o (k+1) n ↔
    ∃ c, Block D (k+1) n c ∧ Same o c ∧ c.length ≤ bound (k+1) n := by
  constructor
  · intro no
    obtain ⟨xs,nd,len,all⟩ := crowd.mp no
    let test := fun a c => ∃ x, D.ask x = a ∧ Tree D (k+1) c n x
    have inc : ∀ j d g, d ⊆ g → test j d → test j g := by
      rintro j d g sub ⟨q,l,t⟩
      exact ⟨q,l,weakenTree t sub⟩
    have each : ∀ a ∈ xs, ∃ c, Same o c ∧ c.length ≤ (k+1)^n - 1 ∧ test a c := by
      intro a m
      obtain ⟨q,_,l,t⟩ := demand.mp (all a m)
      obtain ⟨u,c,e,s,b,f⟩ := rebase r t
      exact ⟨c,s,by omega,u,(r _ _ e).1.trans l,f⟩
    obtain ⟨c,s,b,f⟩ := gather inc each
    rw [len] at b
    exact ⟨c,⟨xs,nd,len,f⟩,s,b⟩
  rintro ⟨_,h,s,_⟩
  exact refute h s

/-- Disclosures are remembered transcripts. A field may rely on the
baseline for perfect recall. No finite alphabet or finite menu required. -/
def stamp (o : X → I) (f : J → X → A) (p : J → Prop) (x : X) :=
  (o x,fun j : {i // p i} => f j.val x)

variable {V : Type} {f : J → X → V} {p : J → Prop}

theorem stampEq :
    stamp o f p x = stamp o f p y ↔ o x = o y ∧ ∀ i, p i → f i x = f i y := by
  simp [stamp,funext_iff]

theorem remember (r : Recall D o) (fields : ∀ j, Recall D (fun u => (o u,f j u))) :
    Recall D (stamp o f p) := by
  intro u v eq
  obtain ⟨ho,hf⟩ := stampEq.mp eq
  obtain ⟨l,h⟩ := r _ _ ho
  refine ⟨l,?_⟩
  cases e : D.prev u <;> cases g : D.prev v <;> simp [e,g] at h ⊢
  refine stampEq.mpr ⟨h,?_⟩
  intro j use
  have m := (fields j u v (Prod.ext ho (hf j use))).2
  simp [e,g] at m
  exact m.2

def Hit (f : J → X → V) (p : J → Prop) (cs : Pairs X) :=
  ∃ i, p i ∧ ∃ t ∈ cs, f i t.1 ≠ f i t.2

theorem unseen : Same (stamp o f p) cs ↔ Same o cs ∧ ¬ Hit f p cs := by
  constructor
  · intro h
    refine ⟨fun t m => (stampEq.mp (h t m)).1,?_⟩
    rintro ⟨i,u,t,m,ne⟩
    exact ne ((stampEq.mp (h _ m)).2 i u)
  rintro ⟨s,h⟩ t m
  exact stampEq.mpr ⟨s t m,fun i u => Classical.byContradiction fun ne => h ⟨i,u,t,m,ne⟩⟩

/-- The constraints on fields can be generated without quantifying over
controllers, previously chosen pages or candidate selections. -/
theorem selection (r : Recall D o) (fields : ∀ j, Recall D (fun u => (o u,f j u))) :
    Aim D (stamp o f p) (k+1) n ↔
    ∀ c, Block D (k+1) n c → Same o c → c.length ≤ bound (k+1) n → Hit f p c := by
  constructor
  · intro ok c b s _
    exact Classical.byContradiction fun h => refute b (unseen.mpr ⟨s,h⟩) ok
  intro all
  apply Classical.byContradiction
  intro no
  obtain ⟨c,b,eq,len⟩ := (obstruction (remember r fields)).mp no
  exact (unseen.mp eq).2 (all c b (unseen.mp eq).1 len)

theorem overlay {q : J → Prop} :
    Hit f (fun j => p j ∨ q j) cs ↔ Hit f p cs ∨ Hit f q cs := by
  constructor
  · rintro ⟨i,u|u,h⟩
    · exact .inl ⟨i,u,h⟩
    exact .inr ⟨i,u,h⟩
  rintro (⟨i,u,h⟩|⟨i,u,h⟩)
  · exact ⟨i,.inl u,h⟩
  exact ⟨i,.inr u,h⟩

/-- The bound vanishes at one slot, even for a mover given the full history. -/
theorem unary (r : Recall D o) {v : X → J} (ok : Aim D v 1 n) : Aim D o 1 n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨c,b,_,len⟩ := (obstruction r).mp no
  simp [bound] at len
  subst c
  exact refute b (by simp [Same]) ok

/-- A strategy on concrete histories. Remaining credit and the installed
page are uniform across each observed prefix. -/
abbrev State (A : Type) (w : Nat) := Nat × Page A w

def Step (a : A) (s t : State A k) :=
  slots k t.2 a ∧ (s = t ∨ s.1 = t.1 + 1)

def Policy (D : Forest X A) (o : X → I) (w n : Nat) :=
  ∃ run : Option X → State A w, (run none).1 = n ∧
    (∀ x y, o x = o y → run (some x) = run (some y)) ∧
    ∀ x, Step (D.ask x) (run (D.prev x)) (run (some x))

def Ready (D : Forest X A) (o : X → I) (i : Option I) (u : State A k) :=
  Wins (edge D o) (slots k) u.1 i u.2

theorem driver (D : Forest X A) (o : X → I) (w : Nat) (r : Recall D o) :
    ∃ next : State A w → I → State A w, ∀ x s,
      Ready D o ((D.prev x).map o) s →
      Step (D.ask x) s (next s (o x)) ∧ Ready D o (some (o x)) (next s (o x)) := by
  have has : ∀ (s : State A w) i, ∃ t, ∀ x, o x = i →
      Ready D o ((D.prev x).map o) s → Step (D.ask x) s t ∧ Ready D o (some i) t := by
    intro s i
    by_cases e : ∃ x, o x = i ∧ Ready D o ((D.prev x).map o) s
    · obtain ⟨x,rfl,ok⟩ := e
      have pick : ∃ t, Step (D.ask x) s t ∧ Ready D o (some (o x)) t := by
        have edge' : edge D o ((D.prev x).map o) (D.ask x) (some (o x)) :=
          ⟨x,rfl,rfl,rfl⟩
        rcases unfoldWin _ _ _ _ _ ok _ _ edge' with ⟨hit,u⟩|⟨b,d,eq,hit,u⟩
        · exact ⟨s,⟨hit,.inl rfl⟩,u⟩
        exact ⟨(b,d),⟨hit,.inr eq⟩,u⟩
      obtain ⟨t,hit,win⟩ := pick
      exact ⟨t,fun y m _ => ⟨(r _ _ m).1.symm ▸ hit,win⟩⟩
    exact ⟨s,fun x m g => False.elim (e ⟨x,m,g⟩)⟩
  exact ⟨fun s i => (has s i).choose,fun x s ok => (has s (o x)).choose_spec x rfl ok⟩

def perform (D : Forest X A) (o : X → I) (next : State A k → I → State A k)
    (init : State A k) (x : X) : State A k :=
  next (match h : D.prev x with
    | none => init
    | some y =>
      have := D.before x y h
      perform D o next init y) (o x)
termination_by D.rank x

theorem performEq (D : Forest X A) (o : X → I) (next : State A k → I → State A k)
    (init : State A k) (x : X) :
    perform D o next init x = next ((D.prev x).elim init (perform D o next init)) (o x) := by
  rw [perform]
  split <;> rename_i h <;> simp [h,Option.elim]

theorem uniform {x y : X} (r : Recall D o) (next : State A k → I → State A k) (init : State A k)
    (e : o x = o y) : perform D o next init x = perform D o next init y := by
  rw [performEq,performEq D o next init y]
  have prev := (r x y e).2
  cases h : D.prev x <;> cases g : D.prev y <;> simp [h,g,Option.elim] at prev ⊢
  · rw [e]
  have := D.before _ _ h
  rw [uniform r next init prev,e]
termination_by D.rank x

theorem soundRun (D : Forest X A) (o : X → I) (init : State A k)
    (start : Ready D o none init) (next : State A k → I → State A k)
    (drive : ∀ x s, Ready D o ((D.prev x).map o) s →
      Step (D.ask x) s (next s (o x)) ∧ Ready D o (some (o x)) (next s (o x))) (x : X) :
    Step (D.ask x) ((D.prev x).elim init (perform D o next init)) (perform D o next init x) ∧
    Ready D o (some (o x)) (perform D o next init x) := by
  rw [performEq D o next init x]
  apply drive
  cases h : D.prev x with
  | none => exact start
  | some y =>
    have := D.before x y h
    exact (soundRun D o init start next drive y).2
termination_by D.rank x

/-- The quotient test is exact even against arbitrary uniform policies
on the original histories, including speculative writes on hits. -/
theorem strategy (r : Recall D o) : Policy D o k n ↔ Aim D o k n := by
  constructor
  · rintro ⟨run,initial,equal,steps⟩
    have same : ∀ s t : Option X, s.map o = t.map o → run s = run t := by
      rintro (_|x) (_|y) h
      · rfl
      · contradiction
      · contradiction
      exact equal _ _ (Option.some.inj h)
    refine ⟨(run none).2,Gybe.necessary ?_⟩
    refine ⟨fun m u d => ∃ t, t.map o = u ∧ run t = (m,d),?_,none,rfl,?_⟩
    · rintro j s d ⟨t,eq,e⟩ a u ⟨z,rfl,rfl,rfl⟩
      have prev := (same _ _ eq.symm).trans e
      have h := steps z
      rw [prev] at h
      rcases h with ⟨hit,stay|pay⟩
      · rw [← stay] at hit
        exact .inl ⟨hit,some z,rfl,stay.symm⟩
      exact .inr ⟨_,_,pay,hit,some z,rfl,rfl⟩
    rw [← initial]
  rintro ⟨d,ok⟩
  obtain ⟨next,drive⟩ := driver D o k r
  let init : State A k := (n,d)
  have start : Ready D o none init := Gybe.exact.mpr ok
  exact ⟨fun t => t.elim init (perform D o next init),rfl,
    fun _ _ e => uniform r next init e,fun z => (soundRun D o init start next drive z).1⟩

/-- A limit of increasingly coarse observations is safe if and only
if every approximation is safe. Directedness is on equality relations,
which need not be intersections of the selected fields. -/
theorem directed {L : Type} [Nonempty L] (v : L → X → J)
    (r : Recall D o) (rr : ∀ i, Recall D (v i))
    (limit : ∀ x y, o x = o y ↔ ∃ i, v i x = v i y)
    (join : ∀ i j, ∃ l, ∀ x y, v i x = v i y ∨ v j x = v j y → v l x = v l y) :
    Policy D o (k+1) n ↔ ∀ i, Policy D (v i) (k+1) n := by
  rw [strategy r]
  constructor
  · intro ok i
    apply (strategy (rr i)).mpr
    apply Classical.byContradiction
    intro no
    obtain ⟨c,b,s,_⟩ := (obstruction (rr i)).mp no
    exact refute b (fun t m => (limit _ _).mpr ⟨i,s t m⟩) ok
  intro all
  apply Classical.byContradiction
  intro no
  obtain ⟨c,b,s,_⟩ := (obstruction r).mp no
  have pick : ∀ d, Same o d → ∃ i, Same (v i) d := by
    intro d
    induction d with
    | nil => exact fun _ => ⟨Classical.ofNonempty,by simp [Same]⟩
    | cons t d ih =>
      intro h
      obtain ⟨i,e⟩ := (limit _ _).mp (h t List.mem_cons_self)
      obtain ⟨j,u⟩ := ih (fun z m => h z (List.mem_cons_of_mem _ m))
      obtain ⟨l,fine⟩ := join i j
      refine ⟨l,?_⟩
      intro q m
      rcases List.mem_cons.mp m with rfl|mem
      · exact fine _ _ (.inl e)
      exact fine _ _ (.inr (u _ mem))
  obtain ⟨i,t⟩ := pick c s
  exact refute b t ((strategy (rr i)).mp (all i))

end Koto.Mist
