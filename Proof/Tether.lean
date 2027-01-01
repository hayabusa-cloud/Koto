import Init

/-! Two probes to reach an identity. No itinerary is given to the
reader. It may choose the second address from the first observation.
A marker is distinguishable from every resident, including vacancies. -/
namespace Koto.Tether

abbrev Rule (A : Type) := A → A → Prop
abbrev Frame (A C : Type) := A → Sum A C
abbrev Family (A C : Type) := Frame A C → Prop
variable {A C : Type} {P : Rule A} {F G : Family A C} {p : Frame A C} {a b i j : A}

structure Reader (A C : Type) where
  first : A → A
  next : A → Sum A C → A

def Covers (r : Reader A C) (F : Family A C) :=
  ∀ p, F p → ∀ a i, p i = .inl a →
    r.first a = i ∨ r.next a (p (r.first a)) = i

def Solo (p : Frame A C) := ∀ a i j, p i = .inl a → p j = .inl a → i = j

def home : Frame A C := Sum.inl

open scoped Classical in
noncomputable def pair (a i : A) : Frame A C := fun j =>
  if j = a then .inl i else if j = i then .inl a else .inl j

structure Basis (P : Rule A) (F : Family A C) : Prop where
  init : F home
  offer : ∀ a i, P a i → F (pair a i)
  solo : ∀ p, F p → Solo p
  localSite : ∀ p, F p → ∀ a i, p i = .inl a → P a i

variable {r : Reader A C}

/-- Two alternatives force even an unrestricted adaptive reader
to start at home. Compare identity to the swap it did not probe. -/
theorem first (basis : Basis P F) (ok : Covers r F) (away : P a i) (away' : P a j)
    (x : i ≠ a) (y : j ≠ a) (diff : i ≠ j) : r.first a = a := by
  by_cases h : r.first a = a
  · exact h
  have orig := (ok home basis.init a a rfl).resolve_left h
  have must : ∀ k, P a k → k ≠ a → r.first a = k := by
    intro k edge ne
    apply Classical.byContradiction
    intro miss
    have eq := (ok _ (basis.offer _ _ edge) a k (by simp [pair,ne])).resolve_left miss
    simp [pair,h,miss] at eq
    exact ne (eq.symm.trans orig)
  exact False.elim (diff ((must _ away x).symm.trans (must _ away' y)))

/-- Home is sufficient evidence exactly when its value determines
the address among all frames where service is required. -/
def Determines (F : Family A C) :=
  ∀ p, F p → ∀ q, F q → ∀ a i j,
    p i = .inl a → q j = .inl a → p a = q a → i = j

theorem necessary (basis : Basis P F) (ok : Covers r F) : Determines F := by
  intro p hp q hq a i j hit got same
  by_cases x : i = a
  · subst i
    exact basis.solo q hq a _ _ (same.symm.trans hit) got
  by_cases y : j = a
  · subst j
    exact basis.solo p hp a _ _ hit (same.trans got)
  by_cases diff : i = j
  · exact diff
  have atHome := first basis ok (basis.localSite p hp a i hit) (basis.localSite q hq a j got) x y diff
  have l := ok p hp a i hit
  have u := ok q hq a j got
  rw [atHome,same] at l
  rw [atHome] at u
  exact (l.resolve_left (Ne.symm x)).symm.trans (u.resolve_left (Ne.symm y))

def FromHome (jump : A → Sum A C → A) (F : Family A C) :=
  ∀ p, F p → ∀ a i, p i = .inl a → jump a (p a) = i

theorem decoder (ok : Determines F) : ∃ jump, FromHome jump F := by
  classical
  let witness := fun (a : A) (v : Sum A C) i => ∃ p, F p ∧ p i = .inl a ∧ p a = v
  refine ⟨fun a v => if eq : ∃ i, witness a v i then Classical.choose eq else a,?_⟩
  intro p hp a i hit
  have eq : ∃ j, witness a (p a) j := ⟨i,p,hp,hit,rfl⟩
  simp only [dite_eq_left eq]
  obtain ⟨q,hq,got,same⟩ := Classical.choose_spec eq
  exact ok q hq p hp a _ _ got hit same

theorem exact (basis : Basis P F) : (∃ r, Covers r F) ↔ Determines F := by
  constructor
  · exact fun ⟨_,ok⟩ => necessary basis ok
  intro h
  obtain ⟨jump,reads⟩ := decoder h
  exact ⟨⟨id,jump⟩,fun p hp a i hit => Or.inr (reads p hp a i hit)⟩

def Compatible (F G : Family A C) :=
  ∀ p, F p → ∀ q, G q → ∀ a i j,
    p i = .inl a → q j = .inl a → p a = q a → i = j

theorem link : Determines (fun p => F p ∨ G p) ↔
    Determines F ∧ Determines G ∧ Compatible F G := by
  constructor
  · exact fun ok =>
      ⟨fun p l q r => ok p (.inl l) q (.inl r),
       fun p l q r => ok p (.inr l) q (.inr r),
       fun p l q r => ok p (.inl l) q (.inr r)⟩
  rintro ⟨l,r,both⟩ p (x|x) q (y|y)
  · exact l p x q y
  · exact both p x q y
  · exact fun a i j e f same => (both q y p x a j i f e same.symm).symm
  exact r p x q y

/-- Any shared resident at home names the next site, even at an
intermediate cut. This follows from all the initial swap witnesses. -/
theorem reciprocal (basis : Basis P F) (ok : Determines F) (hp : F p)
    (hit : p i = .inl a) (tag : p a = .inl b) : i = b := by
  have offer := basis.localSite p hp b a tag
  apply ok p hp _ (basis.offer b a offer) a i b hit
  · simp [pair]
  rw [tag]
  by_cases eq : a = b
  · subst b; simp [pair]
  simp [pair,eq]

def Paired (f : A → A) := ∀ a, f (f a) = a

theorem greatest (basis : Basis P F) (full : ∀ p, F p → ∃ f : A → A, p = fun a => .inl (f a)) :
    (∃ r, Covers r F) ↔ ∀ (f : A → A), F (fun a => .inl (f a)) → Paired f := by
  rw [exact basis]
  constructor
  · intro ok f hf a
    exact (reciprocal basis ok hf (i := a) rfl rfl).symm
  intro all p hp q hq a i j hit got same
  obtain ⟨f,rfl⟩ := full p hp
  obtain ⟨g,rfl⟩ := full q hq
  have l := all f hp i
  have u := all g hq j
  rw [Sum.inl.inj hit,Sum.inl.inj same] at l
  rw [Sum.inl.inj got] at u
  exact l.symm.trans u

theorem oneImpossible (basis : Basis P F) (edge : P a i) (ne : i ≠ a) (probe : A → A) :
    ¬∀ p, F p → ∀ a i, p i = .inl a → probe a = i := by
  intro h
  exact ne ((h _ (basis.offer _ _ edge) a i (by simp [pair,ne])).symm.trans (h _ basis.init a a rfl))

/-! A constructive certificate of failure uses a list of requests
and a strictly smaller list of slots containing all their options.
Only the request list is finite. Individual menus need not be. -/

namespace Allocation
variable {E B : Type} {R : E → B → Prop} {xs ys : List E} {slots : List B}
  {f : E → Option B}

def Inside (R : E → B → Prop) (xs : List E) (w : List B) :=
  ∀ x ∈ xs, ∀ y, R x y → y ∈ w

def Enough (R : E → B → Prop) (xs : List E) :=
  ∀ (u : List E) (v : List B), u.Nodup → u ⊆ xs → Inside R u v → u.length ≤ v.length

def Assign (R : E → B → Prop) (xs : List E) (f : E → Option B) :=
  ∀ x ∈ xs, ∃ y, R x y ∧ f x = some y ∧ ∀ z ∈ xs, f z = some y → z = x

theorem size {u v : List E} (nd : u.Nodup) (sub : u ⊆ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have short : xs ⊆ l ++ r := by
      intro j m
      rcases List.mem_append.mp (sub (List.mem_cons_of_mem _ m)) with a|b
      · exact List.mem_append.mpr (.inl a)
      rcases List.mem_cons.mp b with eq|p
      · subst j; contradiction
      exact List.mem_append.mpr (.inr p)
    have bound := ih tail short
    simp only [List.length_append,List.length_cons] at bound ⊢
    omega

theorem distinct (ok : Assign R xs f) (nd : ys.Nodup) (sub : ys ⊆ xs) :
    (ys.map f).Nodup := by
  induction ys with
  | nil => exact .nil
  | cons x ys ih =>
    obtain ⟨y,_,eq,unique⟩ := ok x (sub List.mem_cons_self)
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have rest : ys ⊆ xs := fun {_} m => sub (List.mem_cons_of_mem _ m)
    refine List.nodup_cons.mpr ⟨?_,ih tail rest⟩
    intro bad
    obtain ⟨z,m,e⟩ := List.mem_map.mp bad
    exact off (unique z (rest m) (e.trans eq) ▸ m)

theorem lower (ok : Assign R xs f) : Enough R xs := by
  intro u v nd sub inside
  have small : u.map f ⊆ v.map some := by
    intro y mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨z,r,eq,_⟩ := ok x (sub m)
    exact List.mem_map.mpr ⟨z,inside x m z r,eq.symm⟩
  simpa using size (distinct ok nd sub) small

theorem merge {g : E → Option B} (sep : ∀ x ∈ xs, x ∉ ys)
    (a : Assign R xs f) (pool : Inside R xs slots)
    (b : Assign (fun x y => R x y ∧ y ∉ slots) ys g)
    {all : List E}
    (cover : ∀ x ∈ all, x ∈ xs ∨ x ∈ ys) :
    ∃ h, Assign R all h := by
  classical
  let h := fun x => if x ∈ xs then f x else g x
  refine ⟨h,?_⟩
  intro x m
  rcases cover x m with l|r
  · obtain ⟨y,ok,eq,unique⟩ := a x l
    refine ⟨y,ok,by simp [h,l,eq],?_⟩
    intro z n hit
    by_cases p : z ∈ xs
    · exact unique z p (by simpa [h,p] using hit)
    obtain ⟨u,⟨_,out⟩,same,_⟩ := b z ((cover z n).resolve_left p)
    have e : u = y := Option.some.inj (same.symm.trans (by simpa [h,p] using hit))
    exact False.elim (out (e.symm ▸ pool x l y ok))
  have no : x ∉ xs := fun mem => sep x mem r
  obtain ⟨y,⟨ok,out⟩,eq,unique⟩ := b x r
  refine ⟨y,ok,by simp [h,no,eq],?_⟩
  intro z n hit
  by_cases p : z ∈ xs
  · obtain ⟨u,yes,same,_⟩ := a z p
    have e : u = y := Option.some.inj (same.symm.trans (by simpa [h,p] using hit))
    exact False.elim (out (e ▸ pool z p u yes))
  exact unique z ((cover z n).resolve_left p) (by simpa [h,p] using hit)

theorem hall (nd : xs.Nodup) : Enough R xs ↔ ∃ f, Assign R xs f := by
  classical
  refine ⟨?_,fun ⟨_,h⟩ => lower h⟩
  intro h
  suffices go : ∀ n, ∀ (ys : List E) (M : E → B → Prop), ys.length ≤ n →
      ys.Nodup → Enough M ys → ∃ f, Assign M ys f from go xs.length xs R (by omega) nd h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys M small separate enough
    by_cases tight : ∃ (u : List E) (v : List B), u.Nodup ∧ u ⊆ ys ∧
        0 < u.length ∧ u.length < ys.length ∧ Inside M u v ∧ u.length = v.length
    · obtain ⟨u,v,ndu,sub,pos,lt,inside,len⟩ := tight
      let w := ys.filter (fun x => decide (x ∉ u))
      have mem : ∀ x, x ∈ w ↔ x ∈ ys ∧ x ∉ u := by simp [w]
      have wr : w ⊆ ys := fun {x} m => ((mem x).mp m).1
      have nw : w.Nodup := separate.sublist (List.filter_sublist)
      have together : ∀ (z : List E), z.Nodup → z ⊆ w → (u ++ z).Nodup := by
        intro z nz subz
        refine List.nodup_append.mpr ⟨ndu,nz,?_⟩
        rintro i a j b rfl
        exact ((mem i).mp (subz b)).2 a
      have both : u ++ w ⊆ ys := by
        intro x m
        exact (List.mem_append.mp m).elim (fun e => sub e) (fun e => wr e)
      have bound := size (together w nw (fun _ => id)) both
      rw [List.length_append] at bound
      have left : Enough M u := fun r s e inc => enough r s e (fun {_} a => sub (inc a))
      have right : Enough (fun x y => M x y ∧ y ∉ v) w := by
        intro z q nz sz sat
        have incl : u ++ z ⊆ ys := by
          intro x hx
          exact (List.mem_append.mp hx).elim (fun e => sub e) (fun e => wr (sz e))
        have pool : Inside M (u ++ z) (v ++ q) := by
          intro x m y allowed
          apply List.mem_append.mpr
          rcases List.mem_append.mp m with l|r
          · exact .inl (inside x l y allowed)
          by_cases b : y ∈ v
          · exact .inl b
          exact .inr (sat x r y ⟨allowed,b⟩)
        have eq := enough _ _ (together z nz sz) incl pool
        simp only [List.length_append] at eq
        omega
      obtain ⟨f,ok⟩ := ih u.length (by omega) u M (by omega) ndu left
      obtain ⟨g,good⟩ := ih w.length (by omega) w _ (by omega) nw right
      apply merge (fun x l r => ((mem x).mp r).2 l) ok inside good
      intro x m
      by_cases a : x ∈ u
      · exact .inl a
      exact .inr ((mem _).mpr ⟨m,a⟩)
    cases ys with
    | nil => exact ⟨fun _ => none,by simp [Assign]⟩
    | cons x ys =>
      obtain ⟨off,tail⟩ := List.nodup_cons.mp separate
      have pick : ∃ y, M x y := by
        apply Classical.byContradiction
        intro no
        have impossible := enough [x] [] (by simp) (by simp) (by
          intro i m y yes
          simp at m
          subst i
          exact False.elim (no ⟨y,yes⟩))
        simp at impossible
      obtain ⟨y,pair⟩ := pick
      have left : Enough (fun i j => M i j ∧ j ≠ y) ys := by
        intro u v nu su inside
        by_cases empty : u.length = 0
        · omega
        have incl : u ⊆ x::ys := fun {_} m => List.mem_cons_of_mem _ (su m)
        have all : Inside M u (y::v) := by
          intro i a j work
          by_cases eq : j = y
          · exact List.mem_cons.mpr (.inl eq)
          exact List.mem_cons_of_mem _ (inside i a j ⟨work,eq⟩)
        have more := enough u _ nu incl all
        have lim := size nu su
        have different : u.length ≠ (y::v).length :=
          fun e => tight ⟨u,y::v,nu,incl,by omega,by simp;omega,all,e⟩
        simp only [List.length_cons] at more different
        omega
      simp only [List.length_cons] at small
      obtain ⟨f,ok⟩ := ih ys.length (by omega) ys _ (by omega) tail left
      refine ⟨fun i => if i = x then some y else f i,?_⟩
      intro i m
      rcases List.mem_cons.mp m with eq|a
      · subst i
        refine ⟨y,pair,by simp,?_⟩
        intro j p hit
        by_cases t : j = x
        · exact t
        obtain ⟨k,⟨_,ne⟩,e,_⟩ := ok j ((List.mem_cons.mp p).resolve_left t)
        simp [t,e,ne] at hit
      have ne : i ≠ x := fun e => off (e ▸ a)
      obtain ⟨k,⟨yes,no⟩,eq,unique⟩ := ok i a
      refine ⟨k,yes,by simp [ne,eq],?_⟩
      intro j p hit
      by_cases t : j = x
      · simp [t,Ne.symm no] at hit
      exact unique j ((List.mem_cons.mp p).resolve_left t) (by simpa [t] using hit)

end Allocation

open Allocation

abbrev Edge (A : Type) := A × A

def Ends (e : Edge A) (a : A) := e.1 = a ∨ e.2 = a

def Joins (e : Edge A) (a b : A) := e = (a,b) ∨ e = (b,a)

def Simple (es : List (Edge A)) :=
  ∀ e ∈ es, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ es

def Near (es : List (Edge A)) (a b : A) :=
  a = b ∨ ∃ e ∈ es, Joins e a b

abbrev Code (A C : Type) := Edge A → Option (A × C)

/-- Each resident must have a local route. A held identity has no
service obligation. This is closed under disjoint live exchanges. -/
def Moves (es : List (Edge A)) (f : Code A C) : Family A C := fun p =>
  ∀ a i, p i = .inl a → Near es a i ∧
    (p a = .inl i ∨ ∃ e ∈ es, Joins e a i ∧ ∃ c, f e = some (a,c) ∧ p a = .inr c)

variable {es : List (Edge A)} {f : Code A C} {M : Edge A → A × C → Prop}

theorem basis : Basis (Near es) (fun p => Solo p ∧ Moves es f p) := by
  classical
  refine ⟨⟨fun _ _ _ x y => (Sum.inl.inj x).trans (Sum.inl.inj y).symm,
    fun a i h => ⟨.inl (Sum.inl.inj h).symm,.inl (congrArg Sum.inl (Sum.inl.inj h).symm)⟩⟩,
    ?_,fun _ h => h.1,fun _ h a i hit => (h.2 a i hit).1⟩
  intro a i edge
  have back : Near es i a := by
    rcases edge with eq | ⟨e,m,j⟩
    · exact .inl eq.symm
    exact .inr ⟨e,m,Or.symm j⟩
  have works : ∀ b j, pair (C := C) a i j = .inl b →
      Near es b j ∧ pair (C := C) a i b = .inl j := by
    intro b j hit
    by_cases x : j = a
    · subst j
      simp [pair] at hit
      subst b
      refine ⟨back,?_⟩
      by_cases e : i = a <;> simp [pair,e]
    by_cases y : j = i
    · subst j
      simp [pair,x] at hit
      subst b
      exact ⟨edge,by simp [pair]⟩
    simp [pair,x,y] at hit
    subst b
    exact ⟨.inl rfl,by simp [pair,x,y]⟩
  exact ⟨fun b j k x y => Sum.inl.inj ((works b j x).2.symm.trans (works b k y).2),
    fun b j x => ⟨(works b j x).1,.inl (works b j x).2⟩⟩

/-- The second exchange of an isolated move exposes this cut. -/
theorem signal {e : Edge A} (mem : e ∈ es) (j : Joins e a b) (ne : b ≠ a)
    {c : C} (eq : f e = some (a,c)) :
    ∃ p, (Solo p ∧ Moves es f p) ∧ p b = .inl a ∧ p a = .inr c := by
  classical
  let p : Frame A C := fun i => if i = a then .inr c else pair a b i
  have init := (basis (es := es) (f := f)).offer a b (.inr ⟨e,mem,j⟩)
  have back : ∀ x i, p i = .inl x → pair (C := C) a b i = .inl x := by
    intro x i hit
    simp only [p] at hit
    split at hit
    · contradiction
    exact hit
  refine ⟨p,⟨fun x i k u v => init.1 x i k (back _ _ u) (back _ _ v),?_⟩,
    by simp [p,ne,pair],by simp [p]⟩
  intro x i hit
  obtain ⟨locality,either⟩ := init.2 x i (back _ _ hit)
  refine ⟨locality,?_⟩
  by_cases t : x = a
  · subst x
    have iB := init.1 a i b (back _ _ hit) (by simp [pair,ne])
    subst i
    exact .inr ⟨e,mem,j,c,eq,by simp [p]⟩
  simpa only [p, ite_eq_right t] using either

def Selects (M : Edge A → A × C → Prop) (es : List (Edge A)) (f : Code A C) :=
  ∀ e ∈ es, ∃ s, M e s ∧ f e = some s

theorem forced (simple : Simple es) (ends : ∀ e s, M e s → Ends e s.1)
    (sel : Selects M es f) (ok : Covers r (fun p => Solo p ∧ Moves es f p)) :
    Assign M es f := by
  have det := necessary basis ok
  have use : ∀ e ∈ es, ∀ a c, f e = some (a,c) → ∃ b, Joins e a b ∧ b ≠ a := by
    intro e m a c eq
    obtain ⟨s,yes,same⟩ := sel e m
    have t := Option.some.inj (same.symm.trans eq)
    subst s
    have off := (simple e m).1
    rcases ends _ _ yes with h|h
    · change e.1 = a at h
      subst a
      exact ⟨e.2,.inl rfl,Ne.symm off⟩
    change e.2 = a at h
    subst a
    exact ⟨e.1,.inr rfl,off⟩
  intro e m
  obtain ⟨⟨a,c⟩,yes,eq⟩ := sel e m
  refine ⟨_,yes,eq,?_⟩
  intro g n same
  obtain ⟨i,ei,ne⟩ := use _ m a c eq
  obtain ⟨j,gj,diff⟩ := use _ n a c same
  obtain ⟨p,hp,hit,v⟩ := signal m ei ne eq
  obtain ⟨q,hq,got,w⟩ := signal n gj diff same
  have sameSite := det p hp q hq a i j hit got (v.trans w.symm)
  subst j
  rcases ei with rfl|rfl <;> rcases gj with rfl|rfl
  · rfl
  · exact False.elim ((simple _ m).2 n)
  · exact False.elim ((simple _ m).2 n)
  rfl

theorem sufficient (alloc : Assign M es f) : Determines (fun p => Solo p ∧ Moves es f p) := by
  intro p hp q hq a i j hit got same
  rcases (hp.2 a i hit).2 with h|⟨e,m,l,c,u,v⟩
  · rcases (hq.2 a j got).2 with g|⟨_,_,_,_,_,g⟩
    · exact Sum.inl.inj (h.symm.trans (same.trans g))
    simp [h,g] at same
  rcases (hq.2 a j got).2 with g|⟨b,n,r,d,w,t⟩
  · simp [v,g] at same
  have diff := Sum.inr.inj (v.symm.trans (same.trans t))
  subst d
  obtain ⟨s,_,eq,unique⟩ := alloc e m
  have z := unique b n (w.trans (u.symm.trans eq))
  subst b
  rcases l with rfl|rfl <;> simp [Joins] at r <;> grind

theorem synthesize (nd : es.Nodup) (simple : Simple es) (ends : ∀ e s, M e s → Ends e s.1) :
    Enough M es ↔ ∃ f, Selects M es f ∧ ∃ r, Covers r (fun p => Solo p ∧ Moves es f p) := by
  constructor
  · intro enough
    obtain ⟨f,ok⟩ := (hall nd).mp enough
    refine ⟨f,?_,(exact basis).mpr (sufficient ok)⟩
    intro e m
    obtain ⟨s,y,h,_⟩ := ok e m
    exact ⟨s,y,h⟩
  rintro ⟨_,sel,_,ok⟩
  exact lower (forced simple ends sel ok)

def Palette (cs : List C) (e : Edge A) (s : A × C) :=
  Ends e s.1 ∧ s.2 ∈ cs

def Density (es : List (Edge A)) (k : Nat) :=
  ∀ (u : List (Edge A)) (v : List A), u.Nodup → u ⊆ es →
    (∀ e ∈ u, e.1 ∈ v ∧ e.2 ∈ v) → u.length ≤ v.length * k

def rect (v : List A) (cs : List C) := v.flatMap fun a => cs.map (Prod.mk a)

theorem count (v : List A) (cs : List C) : (rect v cs).length = v.length * cs.length := by
  induction v with
  | nil => simp [rect]
  | cons x v ih => simp [rect,Nat.succ_mul,Nat.add_comm] at ih ⊢; omega

theorem member {v : List A} {cs : List C} {s : A × C} :
    s ∈ rect v cs ↔ s.1 ∈ v ∧ s.2 ∈ cs := by
  cases s
  simp [rect]

theorem rectangle {v : List A} {cs : List C} (nv : v.Nodup) (nc : cs.Nodup) :
    (rect v cs).Nodup := by
  induction v with
  | nil => exact .nil
  | cons x v ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nv
    change (cs.map (Prod.mk x) ++ rect v cs).Nodup
    refine List.nodup_append.mpr ⟨?_,ih n,?_⟩
    · clear ih
      induction cs with
      | nil => exact .nil
      | cons a l hi =>
        obtain ⟨off,tail⟩ := List.nodup_cons.mp nc
        exact List.nodup_cons.mpr ⟨by simpa using off,hi tail⟩
    rintro i p j q rfl
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
    exact out (member.mp q).1

theorem support (v : List A) : ∃ w : List A, w.Nodup ∧ ∀ a, a ∈ w ↔ a ∈ v := by
  induction v with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons x l ih =>
    obtain ⟨w,n,h⟩ := ih
    by_cases m : x ∈ w
    · refine ⟨w,n,?_⟩
      intro a
      rw [List.mem_cons,← h]
      exact ⟨Or.inr,fun o => o.elim (fun e => e.symm ▸ m) id⟩
    exact ⟨x::w,List.nodup_cons.mpr ⟨m,n⟩,by simp [h]⟩

theorem density {cs : List C} (nc : cs.Nodup) :
    Enough (Palette cs) es ↔ Density es cs.length := by
  constructor
  · intro h u v nd sub closed
    rw [← count]
    apply h u _ nd sub
    rintro e m ⟨i,c⟩ ⟨x|y,hc⟩
    · exact member.mpr ⟨x ▸ (closed e m).1,hc⟩
    exact member.mpr ⟨y ▸ (closed e m).2,hc⟩
  intro h u w nd sub inside
  obtain ⟨v,nv,mem⟩ := support (u.map Prod.fst ++ u.map Prod.snd)
  have cover : ∀ e ∈ u, e.1 ∈ v ∧ e.2 ∈ v := by
    intro e m
    exact ⟨(mem _).mpr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,m,rfl⟩))),
      (mem _).mpr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,m,rfl⟩)))⟩
  have small : rect v cs ⊆ w := by
    rintro ⟨i,c⟩ m
    obtain ⟨a,b⟩ := member.mp m
    rcases List.mem_append.mp ((mem i).mp a) with l|r
    · obtain ⟨e,p,eq⟩ := List.mem_map.mp l
      exact inside e p _ ⟨.inl eq,b⟩
    obtain ⟨e,p,eq⟩ := List.mem_map.mp r
    exact inside e p _ ⟨.inr eq,b⟩
  have le := size (rectangle nv nc) small
  rw [count] at le
  exact Nat.le_trans (h u v nd sub cover) le

theorem capacity {cs : List C} (nc : cs.Nodup) (nd : es.Nodup) (simple : Simple es) :
    Density es cs.length ↔ ∃ f, Selects (Palette cs) es f ∧
      ∃ r, Covers r (fun p => Solo p ∧ Moves es f p) :=
  (density nc).symm.trans (synthesize nd simple (fun _ _ h => h.1))

end Koto.Tether
