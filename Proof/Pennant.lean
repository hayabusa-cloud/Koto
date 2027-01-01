import Proof.Tether
import Proof.Castoff

/-! One causal encoder for every interval observer. A demand states
the answer a reader must recover, even when several visits have that
same answer. Progress visible to each reader can be different. -/
namespace Koto.Pennant
open Tether.Allocation (size)
variable {A O : Type} {k i j n l r : Nat} {f g : Nat → A} {p : Nat → Nat}

def Small (k : Nat) (f : Nat → A) (l r : Nat) :=
  ∃ xs : List A, xs.length ≤ k ∧ ∀ i, l ≤ i → i ≤ r → f i ∈ xs

theorem shrink (ok : Small k f l r) (x : l ≤ i) (y : j ≤ r) : Small k f i j := by
  obtain ⟨xs,short,covers⟩ := ok
  exact ⟨xs,short,fun _ a b => covers _ (Nat.le_trans x a) (Nat.le_trans b y)⟩

theorem least {P : Nat → Prop} (some : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨n,h⟩ := some
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ P j
    · obtain ⟨j,small,p⟩ := earlier
      exact ih j small p
    exact ⟨n,h,fun j p => Nat.le_of_not_gt (fun lt => earlier ⟨j,lt,p⟩)⟩

def Keeps (k : Nat) (f : Nat → A) (p : Nat → Nat) (n c : Nat) :=
  c < k ∧ ∀ i, i < n → Small k f i n → (p i = c ↔ f i = f n)

def Prior (k : Nat) (f : Nat → A) (p : Nat → Nat) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → Small k f i j → (p i = p j ↔ f i = f j)

/-- If every marker were blocked, an undersized interval would
contain k distinct old answers plus a fresh one. -/
theorem room (pos : 0 < k) (old : Prior k f p n) (low : ∀ i, i < n → p i < k) :
    ∃ c, Keeps k f p n c := by
  classical
  have start : ∃ i, i ≤ n ∧ Small k f i n := by
    refine ⟨n,Nat.le_refl _,[f n],by simp;omega,?_⟩
    intro i a b
    simp [Nat.le_antisymm a b]
  obtain ⟨b,⟨bn,xs,short,all⟩,first⟩ := least start
  have win : Small k f b n := ⟨xs,short,all⟩
  have agree : ∀ i j, b ≤ i → i < n → b ≤ j → j < n →
      (p i = p j ↔ f i = f j) := by
    intro i j bi ix bj jx
    rcases Nat.le_total i j with h|h
    · exact old i j h jx (shrink win bi (by omega))
    exact (eq_comm.trans (old j i h ix (shrink win bj (by omega)))).trans eq_comm
  by_cases same : ∃ i, b ≤ i ∧ i < n ∧ f i = f n
  · obtain ⟨i,bi,ix,e⟩ := same
    refine ⟨p i,low i ix,?_⟩
    intro j jx good
    rw [agree j i (first j ⟨by omega,good⟩) jx bi ix,e]
  have free : ∃ c, c < k ∧ ∀ i, b ≤ i → i < n → p i ≠ c := by
    apply Classical.byContradiction
    intro no
    have full : ∀ c, c < k → ∃ i, b ≤ i ∧ i < n ∧ p i = c := by
      intro c lt
      apply Classical.byContradiction
      intro miss
      exact no ⟨c,lt,fun i a d e => miss ⟨i,a,d,e⟩⟩
    let seen := fun a i => b ≤ i ∧ i < n ∧ f i = a
    let assign := fun a => if ex : ∃ i, seen a i then p (Classical.choose ex) else k
    have sub : List.range (k+1) ⊆ xs.map assign := by
      intro c m
      have lt := List.mem_range.mp m
      by_cases h : c = k
      · subst c
        exact List.mem_map.mpr ⟨f n,all n bn (by omega),by
          simp only [assign,seen,dite_eq_right same]⟩
      obtain ⟨i,bi,ix,eq⟩ := full c (by omega)
      have ex : ∃ j, seen (f i) j := ⟨i,bi,ix,rfl⟩
      obtain ⟨bj,jx,e⟩ := Classical.choose_spec ex
      refine List.mem_map.mpr ⟨f i,all i bi (by omega),?_⟩
      simp only [assign,dite_eq_left ex]
      exact ((agree _ _ bj jx bi ix).mpr e).trans eq
    have bad := size List.nodup_range sub
    simp only [List.length_range,List.length_map] at bad
    omega
  obtain ⟨c,lt,fresh⟩ := free
  refine ⟨c,lt,?_⟩
  intro i ix good
  have bi := first i ⟨by omega,good⟩
  exact ⟨fun eq => False.elim (fresh i bi ix eq),fun eq => False.elim (same ⟨i,bi,ix,eq⟩)⟩

open scoped Classical in
/-- The choice is deterministic even for answers without a decidable
equality. A concrete table can pick the least free slot. -/
noncomputable def pickOne (P : Nat → Prop) : Nat :=
  if h : ∃ c, P c then Classical.choose (least h) else 0

noncomputable def choose (k : Nat) (f : Nat → A) (p : Nat → Nat) (n : Nat) : Nat :=
  pickOne (Keeps k f p n)

noncomputable def code (k : Nat) (f : Nat → A) (n : Nat) : Nat :=
  choose k f (fun i => if _h : i < n then code k f i else 0) n
termination_by n

def Canonical (k : Nat) (f : Nat → A) (p : Nat → Nat) :=
  (∀ i, p i < k) ∧ ∀ i j, i ≤ j → Small k f i j → (p i = p j ↔ f i = f j)

theorem online (pos : 0 < k) (f : Nat → A) :
    Canonical k f (code k f) := by
  suffices each : ∀ n, Keeps k f (code k f) n (code k f n) by
    refine ⟨fun i => (each i).1,?_⟩
    intro i j h small
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · simp
    exact (each j).2 i lt small
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let p := fun i => if i < n then code k f i else 0
    have prior : Prior k f p n := by
      intro i j h lt s
      rcases Nat.eq_or_lt_of_le h with rfl|x
      · simp
      simpa only [p,ite_eq_left lt,ite_eq_left (Nat.lt_trans x lt)] using (ih j lt).2 i x s
    have possible := room pos prior (fun i lt => by simpa [p,lt] using (ih i lt).1)
    have pick : Keeps k f p n (choose k f p n) := by
      rw [choose,pickOne,dite_eq_left possible]
      exact (Classical.choose_spec (least possible)).1
    have key : code k f n = choose k f p n := by
      rw [code];simp [p]
    rw [key]
    exact ⟨pick.1,fun i lt h => by simpa [p,lt] using pick.2 i lt h⟩

theorem localPrefix (h : ∀ i, i ≤ n → f i = g i) : code k f n = code k g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    conv => lhs;rw [code]
    conv => rhs;rw [code]
    have prev : (fun i => if _h : i < n then code k f i else 0) =
        (fun i => if _h : i < n then code k g i else 0) := by
      funext i
      split
      · exact ih i (by assumption) (fun j hj => h j (by omega))
      rfl
    rw [prev]
    have same : ∀ i, Small k f i n = Small k g i n := by
      intro i
      apply propext
      constructor
      · exact fun ⟨xs,sz,p⟩ => ⟨xs,sz,fun j a b => by rw [← h j b];exact p j a b⟩
      exact fun ⟨xs,sz,p⟩ => ⟨xs,sz,fun j a b => by rw [h j b];exact p j a b⟩
    have agrees : ∀ q c, Keeps k f q n c = Keeps k g q n c := by
      intro q c
      unfold Keeps
      simp only [same,h n (by omega)]
      exact propext ⟨fun x => ⟨x.1,fun i lt s => by rw [← h i (by omega)];exact x.2 i lt s⟩,
        fun x => ⟨x.1,fun i lt s => by rw [h i (by omega)];exact x.2 i lt s⟩⟩
    unfold choose
    exact congrArg pickOne (funext (agrees _))

abbrev Window (O : Type) := O → Nat → Prop

def Convex (W : Window O) :=
  ∀ o i j, W o i → W o j → ∀ t, i ≤ t → t ≤ j → W o t

def Width (k : Nat) (f : Nat → A) (W : Window O) :=
  ∀ o, ∃ xs : List A, xs.length ≤ k ∧ ∀ i, W o i → f i ∈ xs

def Reads (f : Nat → A) (W : Window O) (p : Nat → Nat) :=
  ∃ decode : O → Nat → A, ∀ o i, W o i → decode o (p i) = f i

def Feasible (k : Nat) (f : Nat → A) (W : Window O) :=
  ∃ p, (∀ i, p i < k) ∧ Reads f W p

variable {W : Window O}

theorem lower (ok : Feasible k f W) : Width k f W := by
  obtain ⟨p,low,d,serves⟩ := ok
  intro o
  refine ⟨(List.range k).map (d o),by simp,?_⟩
  exact fun i m => List.mem_map.mpr ⟨p i,List.mem_range.mpr (low i),serves o i m⟩

theorem decoder : Reads f W p ↔ ∀ o i j, W o i → W o j → p i = p j → f i = f j := by
  classical
  constructor
  · rintro ⟨d,ok⟩ o i j x y same
    rw [← ok o i x,same,ok o j y]
  intro agree
  let atKey := fun o c i => W o i ∧ p i = c
  refine ⟨fun o c => if h : ∃ i, atKey o c i then f (Classical.choose h) else f 0,?_⟩
  intro o i x
  have h : ∃ j, atKey o (p i) j := ⟨i,x,rfl⟩
  obtain ⟨y,eq⟩ := Classical.choose_spec h
  simp only [dite_eq_left h]
  exact agree o _ _ y x eq

theorem universal (ok : Canonical k f p) (cv : Convex W) :
    Feasible k f W ↔ Reads f W p := by
  refine ⟨fun poss => decoder.mpr ?_,fun yes => ⟨p,ok.1,yes⟩⟩
  intro o i j x y same
  obtain ⟨xs,bound,covers⟩ := lower poss o
  rcases Nat.le_total i j with h|h
  · exact (ok.2 i j h ⟨xs,bound,fun t a b => covers t (cv o i j x y t a b)⟩).mp same
  exact ((ok.2 j i h ⟨xs,bound,fun t a b => covers t (cv o j i y x t a b)⟩).mp same.symm).symm

theorem capacity (pos : 0 < k) (cv : Convex W) :
    Width k f W ↔ Feasible k f W := by
  refine ⟨fun wide => ⟨code k f,(online pos f).1,decoder.mpr ?_⟩,lower⟩
  intro o i j a b same
  have go : ∀ u v, u ≤ v → W o u → W o v → code k f u = code k f v → f u = f v := by
    intro u v h x y eq
    obtain ⟨xs,bound,covers⟩ := wide o
    exact ((online pos f).2 u v h ⟨xs,bound,fun t l r => covers t (cv o u v x y t l r)⟩).mp eq
  rcases Nat.le_total i j with h|h
  · exact go i j h a b same
  exact (go j i h b a same.symm).symm

/-- The encoder is independent of the type, number and progress
relations of readers, even those added after the stream starts. -/
theorem link {R : Type} (pos : 0 < k) (families : R → Window O)
    (cv : ∀ r, Convex (families r)) :
    (∀ r, Feasible k f (families r)) ↔
      ∃ p, (∀ i, p i < k) ∧ ∀ r, Reads f (families r) p := by
  exact ⟨fun each => ⟨_,(online pos f).1,fun r => (universal (online pos f) (cv r)).mp (each r)⟩,
    fun ⟨p,low,all⟩ r => ⟨p,low,all r⟩⟩

def Causal (enc : (Nat → A) → Nat → Nat) :=
  ∀ f g n, (∀ i, i ≤ n → f i = g i) → enc f n = enc g n

def Everywhere (k : Nat) (enc : (Nat → A) → Nat → Nat) :=
  ∀ f, (∀ i, enc f i < k) ∧ ∀ i j, i ≤ j → Small k f i j →
    ∀ a b, i ≤ a → a ≤ j → i ≤ b → b ≤ j → enc f a = enc f b → f a = f b

theorem optimal (pos : 0 < k) : Causal (A := A) (code k) ∧ Everywhere (A := A) k (code k) := by
  refine ⟨fun _ _ _ => localPrefix,fun f => ⟨(online pos f).1,?_⟩⟩
  intro i j _ small a b x y u v same
  rcases Nat.le_total a b with h|h
  · exact ((online pos f).2 a b h (shrink small x v)).mp same
  exact (((online pos f).2 b a h (shrink small u y)).mp same.symm).symm

def Supply (A : Type) (k : Nat) := ∀ xs : List A, xs.length < k → ∃ a, a ∉ xs

theorem saturate (supply : Supply A k) {xs : List A} (small : xs.length ≤ k) :
    ∃ ys, List.Nodup ys ∧ xs ⊆ ys ∧ ys.length = k := by
  obtain ⟨ys,nd,mem⟩ := Tether.support xs
  have len := Nat.le_trans (size nd (show ys ⊆ xs from fun {_} m => (mem _).mp m)) small
  suffices more : ∀ n, ∀ u : List A, u.Nodup → u.length + n = k →
      ∃ v, List.Nodup v ∧ u ⊆ v ∧ v.length = k by
    obtain ⟨v,ok,sub,h⟩ := more (k-ys.length) ys nd (by omega)
    exact ⟨v,ok,fun {_} m => sub ((mem _).mpr m),h⟩
  intro n
  induction n with
  | zero => exact fun u ok h => ⟨u,ok,fun {_} m => m,h⟩
  | succ n ih =>
    intro u ok h
    obtain ⟨a,out⟩ := supply u (by omega)
    obtain ⟨v,nv,sub,eq⟩ := ih (a::u) (List.nodup_cons.mpr ⟨out,ok⟩) (by simp;omega)
    exact ⟨v,nv,fun {_} m => sub (List.mem_cons_of_mem _ m),eq⟩

theorem injectiveMap {B : Type} {xs : List A} {q : A → B} (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, q a = q b → a = b) : (xs.map q).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih n (fun b u c v =>
      inj b (List.mem_cons_of_mem _ u) c (List.mem_cons_of_mem _ v))⟩
    intro bad
    obtain ⟨b,m,e⟩ := List.mem_map.mp bad
    exact no (inj b (List.mem_cons_of_mem _ m) a List.mem_cons_self e ▸ m)

/-- On a saturated interval every marker must be used, hence a
repeated answer cannot be assigned two different markers. -/
theorem tight (low : ∀ i, p i < k) (W : Nat → Prop)
    (ok : ∀ i j, W i → W j → p i = p j → f i = f j)
    {xs : List A} (nd : xs.Nodup) (len : xs.length = k)
    (seen : ∀ a ∈ xs, ∃ i, W i ∧ f i = a)
    (x : W i) (y : W j) (eq : f i = f j) : p i = p j := by
  classical
  let hit := fun a n => W n ∧ f n = a
  let atTime := fun a => if h : ∃ n, hit a n then Classical.choose h else 0
  have take : ∀ a ∈ xs, W (atTime a) ∧ f (atTime a) = a := by
    intro a m
    have h : ∃ n, hit a n := seen a m
    simp only [atTime,dite_eq_left h]
    exact Classical.choose_spec h
  let q := fun a => p (atTime a)
  have nodup : (xs.map q).Nodup := by
    apply injectiveMap nd
    intro a ha b hb h
    exact (take a ha).2.symm.trans
      ((ok _ _ (take a ha).1 (take b hb).1 h).trans (take b hb).2)
  have all : ∀ n, W n → q (f n) = p n := by
    intro n w
    have inRange : p n ∈ xs.map q := by
      apply Classical.byContradiction
      intro absent
      have sub : p n :: xs.map q ⊆ List.range k := by
        intro c m
        apply List.mem_range.mpr
        rcases List.mem_cons.mp m with rfl|m
        · exact low _
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
        exact low _
      have bad := size (List.nodup_cons.mpr ⟨absent,nodup⟩) sub
      simp only [List.length_cons,List.length_map,List.length_range] at bad
      omega
    obtain ⟨a,m,h⟩ := List.mem_map.mp inRange
    have e := (ok _ n (take a m).1 w h).symm.trans (take a m).2
    exact (congrArg q e).trans h
  rw [← all i x,← all j y,eq]

/-- Extend the chosen prefix by enough answers to consume all k
markers. Causality pins the two occurrences before that extension. -/
theorem rigidity {enc : (Nat → A) → Nat → Nat} (supply : Supply A k)
    (past : Causal enc) (every : Everywhere k enc) (f : Nat → A) :
    Canonical k f (enc f) := by
  refine ⟨(every f).1,?_⟩
  intro i j le good
  refine ⟨(every f).2 i j le good i j (by omega) le le (by omega),?_⟩
  intro same
  obtain ⟨u,short,covers⟩ := good
  obtain ⟨v,nd,inc,len⟩ := saturate supply short
  let g := fun t => if t ≤ j then f t else v[t-(j+1)]?.getD (f j)
  have agree : ∀ t, t ≤ j → f t = g t := fun t h => by simp [g,h]
  have range : Small k g i (j+k) := by
    refine ⟨v,by omega,?_⟩
    intro t hi hj
    by_cases early : t ≤ j
    · rw [← agree t early]
      exact inc (covers t hi early)
    have a : t-(j+1) < v.length := by omega
    simp [g,early,List.getElem?_eq_getElem a]
  have seen : ∀ a ∈ v, ∃ t, (i ≤ t ∧ t ≤ j+k) ∧ g t = a := by
    intro a m
    obtain ⟨n,h,rfl⟩ := List.mem_iff_getElem.mp m
    refine ⟨j+1+n,by omega,?_⟩
    simp [g,show ¬j+1+n ≤ j by omega,List.getElem?_eq_getElem h]
  rw [past f g i (fun t h => agree t (by omega)),past f g j agree]
  exact tight (every g).1 (fun t => i ≤ t ∧ t ≤ j+k)
    (fun a b x y => (every g).2 i (j+k) (by omega) range a b x.1 x.2 y.1 y.2)
    nd len seen (by omega) (by omega)
    ((agree i le).symm.trans (same.trans (agree j (by omega))))

open Castoff (Order Cut Closed Path back trans principal)
variable {E : Type} {R : Order E} {V B D : Cut E} {a b : Nat → E}

/-- The reader observes a projection of a down-closed cut. Only
positive events are stored. Unseen visible events are absent. -/
def At (R : Order E) (V : Cut E) (a b : Nat → E) : Window (Cut E) :=
  fun B i => ∃ D, Closed R D ∧ D (a i) ∧ ¬ D (b i) ∧ ∀ e, B e ↔ V e ∧ D e

structure Serial (R : Order E) (a b : Nat → E) : Prop where
  possible : ∀ i, ¬Path R (b i) (a i)
  starts : ∀ i j, i ≤ j → Path R (a i) (a j)
  stops : ∀ i j, i ≤ j → Path R (b i) (b j)

def Local (R : Order E) (V B : Cut E) :=
  (∀ e, B e → V e) ∧ ∀ x y, V x → B y → Path R x y → B x

theorem attainable (s : Serial R a b) : At R V a b B i ↔
    Local R V B ∧ (∀ x, V x → Path R x (a i) → B x) ∧
    (∀ x, B x → ¬Path R (b i) x) := by
  constructor
  · rintro ⟨d,ok,enter,away,obs⟩
    refine ⟨⟨fun e m => ((obs e).mp m).1,?_⟩,?_,?_⟩
    · exact fun x y vx byy p => (obs x).mpr ⟨vx,back ok p ((obs y).mp byy).2⟩
    · exact fun x v p => (obs x).mpr ⟨v,back ok p enter⟩
    exact fun x m p => away (back ok p ((obs x).mp m).2)
  rintro ⟨⟨sub,closed⟩,must,avoid⟩
  let d := fun x => Path R x (a i) ∨ ∃ y, B y ∧ Path R x y
  refine ⟨d,?_,.inl .stay,?_,?_⟩
  · rintro x y e (p|⟨z,m,p⟩)
    · exact .inl (.push e p)
    exact .inr ⟨z,m,.push e p⟩
  · rintro (p|⟨z,m,p⟩)
    · exact s.possible i p
    exact avoid z m p
  intro x
  refine ⟨fun m => ⟨sub x m,.inr ⟨x,m,.stay⟩⟩,?_⟩
  rintro ⟨v,p|⟨y,m,p⟩⟩
  · exact must x v p
  exact closed x y v m p

theorem convex (s : Serial R a b) : Convex (At R V a b) := by
  intro o i j u v t x y
  obtain ⟨ok,_,avoid⟩ := (attainable s).mp u
  obtain ⟨_,must,_⟩ := (attainable s).mp v
  exact (attainable s).mpr ⟨ok,fun z vz p => must z vz (trans p (s.starts t j y)),
    fun z bz p => avoid z bz (trans (s.stops i t x) p)⟩

/-- Exact sender-to-observer separation. A visible occurrence has to
follow exit of the old exposure and precede entry of the new one. -/
def Fence (R : Order E) (V : Cut E) (a b : Nat → E) (i j : Nat) :=
  ∃ x, V x ∧ Path R (b i) x ∧ Path R x (a j)

theorem blind (s : Serial R a b) (le : i ≤ j) :
    (∃ o, At R V a b o i ∧ At R V a b o j) ↔ ¬Fence R V a b i j := by
  constructor
  · rintro ⟨o,u,v⟩ ⟨x,seen,left,right⟩
    exact ((attainable s).mp u).2.2 x (((attainable s).mp v).2.1 x seen right) left
  intro no
  let o := fun x => V x ∧ Path R x (a j)
  have localOk : Local R V o := ⟨fun _ h => h.1,fun _ _ h m p => ⟨h,trans p m.2⟩⟩
  refine ⟨o,(attainable s).mpr ⟨localOk,?_,?_⟩,(attainable s).mpr ⟨localOk,?_,?_⟩⟩
  · exact fun _ v p => ⟨v,trans p (s.starts _ _ le)⟩
  · exact fun x h p => no ⟨x,h.1,p,h.2⟩
  · exact fun _ v p => ⟨v,p⟩
  exact fun _ h p => s.possible j (trans p h.2)

theorem causalCapacity (pos : 0 < k) (s : Serial R a b) :
    Feasible k f (At R V a b) ↔ ∀ i j, i ≤ j → ¬Fence R V a b i j → Small k f i j := by
  constructor
  · intro h i j le no
    obtain ⟨o,x,y⟩ := (blind s le).mpr no
    obtain ⟨xs,len,all⟩ := lower h o
    exact ⟨xs,len,fun t u v => all t (convex s o i j x y t u v)⟩
  intro h
  apply (universal (online pos f) (convex s)).mpr
  apply decoder.mpr
  intro o i j x y eq
  rcases Nat.le_total i j with l|l
  · exact ((online pos f).2 i j l (h i j l ((blind s l).mp ⟨o,x,y⟩))).mp eq
  exact (((online pos f).2 j i l (h j i l ((blind s l).mp ⟨o,y,x⟩))).mp eq.symm).symm

/-- Arbitrary unions of groups of cooperating update producers. -/
theorem union {T : Type} {vs : T → Cut E} :
    Fence R (fun x => ∃ u, vs u x) a b i j ↔ ∃ u, Fence R (vs u) a b i j := by
  exact ⟨fun ⟨x,⟨u,h⟩,l,r⟩ => ⟨u,x,h,l,r⟩,fun ⟨u,x,h,l,r⟩ => ⟨x,⟨u,h⟩,l,r⟩⟩

/-! Public progress. A tick t (before visit t) separates exactly
pairs i,j with i < t ≤ j. Obligations can come from any readers. -/
abbrev Demand := Nat → Nat → Prop

def Hits (D : Demand) (ts : List Nat) :=
  ∀ i j, D i j → ∃ t ∈ ts, i < t ∧ t ≤ j

def rest (D : Demand) (t : Nat) : Demand := fun i j => D i j ∧ t ≤ i

inductive Packing : Demand → List Nat → Prop where
  | nil {D : Demand} : Packing D []
  | step {D : Demand} {i j : Nat} {ts : List Nat} : D i j → Packing (rest D j) ts → Packing D (j::ts)

variable {U : Demand} {ts us : List Nat}

theorem packLower (cert : Packing U ts) (works : Hits U us) : ts.length ≤ us.length := by
  induction cert generalizing us with
  | nil => exact Nat.zero_le _
  | @step D i j ts pair _ ih =>
    obtain ⟨t,m,_,lim⟩ := works i j pair
    obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.mp m
    have tail : Hits (rest D j) (xs ++ ys) := by
      rintro u v ⟨h,b⟩
      obtain ⟨x,p,a,c⟩ := works u v h
      refine ⟨x,?_,a,c⟩
      simp only [List.mem_append,List.mem_cons] at p ⊢
      exact p.imp_right (fun w => w.resolve_left (by omega))
    have bound := ih tail
    simp only [List.length_cons,List.length_append] at bound ⊢
    omega

theorem cover (n : Nat) (bounded : ∀ i j, U i j → i < j ∧ j ≤ n) :
    ∃ ts, Hits U ts ∧ Packing U ts := by
  suffices go : ∀ d, ∀ (D : Demand) l, l + d = n →
      (∀ i j, D i j → l ≤ i ∧ i < j ∧ j ≤ n) →
      ∃ ts, Hits D ts ∧ Packing D ts from
    go n U 0 (by omega) (fun i j h => ⟨Nat.zero_le _,bounded i j h⟩)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro D l width every
    by_cases has : ∃ j, ∃ i, D i j
    · obtain ⟨j,⟨i,hit⟩,first⟩ := least has
      obtain ⟨lb,lt,le⟩ := every i j hit
      obtain ⟨ts,ok,pack⟩ := ih (n-j) (by omega) (rest D j) j (by omega)
        (fun x y e => ⟨e.2,(every x y e.1).2⟩)
      refine ⟨j::ts,?_,.step hit pack⟩
      intro x y e
      by_cases h : x < j
      · exact ⟨j,List.mem_cons_self,h,first _ ⟨x,e⟩⟩
      obtain ⟨t,m,a,b⟩ := ok x y ⟨e,by omega⟩
      exact ⟨t,List.mem_cons_of_mem _ m,a,b⟩
    exact ⟨[],fun i j h => False.elim (has ⟨j,i,h⟩),.nil⟩

def Tick (ts : List Nat) (i j : Nat) := ∃ t ∈ ts, i < t ∧ t ≤ j

def refine (W : Window O) (ts : List Nat) (n : Nat) : Window (O × (Nat → Prop)) :=
  fun o i => i ≤ n ∧ W o.1 i ∧ ∀ t ∈ ts, (o.2 t ↔ t ≤ i)

theorem refined (cv : Convex W) : Convex (refine W ts n) := by
  rintro o i j ⟨_,u,x⟩ ⟨b,v,y⟩ t l r
  refine ⟨by omega,cv _ _ _ u v _ l r,?_⟩
  intro z m
  exact ⟨fun p => Nat.le_trans ((x z m).mp p) l,fun p => (y z m).mpr (Nat.le_trans p r)⟩

def conflict (k : Nat) (f : Nat → A) (W : Window O) (n : Nat) : Demand :=
  fun i j => i < j ∧ j ≤ n ∧ (∃ o, W o i ∧ W o j) ∧ ¬Small k f i j

theorem progress (pos : 0 < k) (cv : Convex W) :
    Feasible k f (refine W ts n) ↔ Hits (conflict k f W n) ts := by
  constructor
  · intro feas i j h
    obtain ⟨lt,lim,⟨o,x,y⟩,large⟩ := h
    apply Classical.byContradiction
    intro no
    let v := (o,fun t => t ≤ i)
    obtain ⟨xs,short,all⟩ := lower feas v
    apply large
    refine ⟨xs,short,?_⟩
    intro t l r
    refine all t ⟨by omega,cv o i j x y t l r,?_⟩
    intro u m
    refine ⟨fun e => Nat.le_trans e l,?_⟩
    change u ≤ t → u ≤ i
    intro e
    exact Nat.le_of_not_gt (fun a => no ⟨u,m,a,by omega⟩)
  intro hits
  apply (universal (online pos f) (refined cv)).mpr
  apply decoder.mpr
  have serve : ∀ o i j, i < j → refine W ts n o i → refine W ts n o j →
      code k f i = code k f j → f i = f j := by
    rintro o i j lt ⟨_,x,h⟩ ⟨lim,y,p⟩ eq
    have small : Small k f i j := by
      apply Classical.byContradiction
      intro no
      obtain ⟨u,m,a,b⟩ := hits i j ⟨lt,lim,⟨o.1,x,y⟩,no⟩
      exact Nat.not_le_of_gt a ((h u m).mp ((p u m).mpr b))
    exact ((online pos f).2 i j (by omega) small).mp eq
  intro o i j u v eq
  by_cases h : i = j
  · rw [h]
  rcases Nat.lt_or_gt_of_ne h with x|x
  · exact serve o i j x u v eq
  exact (serve o j i x v u eq.symm).symm

/-- Both witnesses are independent of the competing implementation.
The same marker sequence works for every optimum tick placement. -/
theorem frontier (pos : 0 < k) (cv : Convex W) (n : Nat) (f : Nat → A) :
    ∃ ts, Reads f (refine W ts n) (code k f) ∧ Packing (conflict k f W n) ts ∧
      ∀ us, Feasible k f (refine W us n) → ts.length ≤ us.length := by
  obtain ⟨ts,hit,pack⟩ := cover (U := conflict k f W n) n (fun _ _ h => ⟨h.1,h.2.1⟩)
  exact ⟨ts,(universal (online pos f) (refined cv)).mp ((progress pos cv).mpr hit),pack,
    fun _ good => packLower pack ((progress pos cv).mp good)⟩

end Koto.Pennant
