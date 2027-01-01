import Init

/-! Static cell allocation for partially ordered lifetimes. We prove
the finite chain partition theorem by splitting at a largest antichain.
The ambient types, ranks, supports and number of cells are parameters. -/
namespace Koto.ChainStorage
variable {A : Type} {r : A → A → Prop} {xs ys : List A} {n : Nat} {f : A → Nat}

structure Ranked (r : A → A → Prop) (rank : A → Nat) : Prop where
  lt : ∀ x y, r x y → rank x < rank y
  trans : ∀ x y z, r x y → r y z → r x z

def Before (r : A → A → Prop) (x y : A) := x = y ∨ r x y
def Serial (r : A → A → Prop) (x y : A) := Before r x y ∨ r y x

structure Apart (r : A → A → Prop) (a : List A) : Prop where
  once : a.Nodup
  free : ∀ x ∈ a, ∀ y ∈ a, r x y → False

def Fits (r : A → A → Prop) (xs : List A) (n : Nat) (f : A → Nat) :=
  ∀ x ∈ xs, f x < n ∧ ∀ y ∈ xs, f x = f y → Serial r x y

def WidthLE (r : A → A → Prop) (xs : List A) (n : Nat) :=
  ∀ a : List A, a ⊆ xs → Apart r a → a.length ≤ n

variable {a : List A} {x y z : A} {rank : A → Nat}

private theorem reflS : Serial r x x := .inl (.inl rfl)

private theorem symmS : Serial r x y → Serial r y x := by
  rintro ((e|h)|h)
  · exact .inl (.inl e.symm)
  · exact .inr h
  · exact .inl (.inr h)

private theorem thenB (o : Ranked r rank) (h : Before r x y) (g : Before r y z) :
    Before r x z := by
  rcases h with rfl|h
  · exact g
  rcases g with rfl|g
  · exact .inr h
  exact .inr (o.trans _ _ _ h g)

private theorem unique (dis : Apart r a) (hx : x ∈ a) (hy : y ∈ a)
    (e : Serial r x y) : x = y := by
  rcases e with (eq|e)|e
  · exact eq
  · exact (dis.free _ hx _ hy e).elim
  exact (dis.free _ hy _ hx e).elim

theorem distinct (fit : Fits r xs n f) (sub : a ⊆ xs) (dis : Apart r a) :
    (a.map f).Nodup := by
  induction a with
  | nil => exact .nil
  | cons x a ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp dis.once
    have inc : a ⊆ x::a := fun _ h => List.mem_cons_of_mem _ h
    refine List.nodup_cons.mpr ⟨?_,ih (List.Subset.trans inc sub)
      ⟨nd,fun y h z g => dis.free y (inc h) z (inc g)⟩⟩
    intro m
    obtain ⟨y,h,e⟩ := List.mem_map.mp m
    have first : x ∈ x::a := by simp
    exact no ((unique dis (inc h) first ((fit y (sub (inc h))).2 x (sub first) e)) ▸ h)

private theorem inside (fit : Fits r xs n f) (sub : a ⊆ xs) :
    a.map f ⊆ List.range n := by
  intro k h
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  exact List.mem_range.mpr (fit x (sub m)).1

theorem lower (fit : Fits r xs n f) : WidthLE r xs n := by
  intro a sub dis
  simpa using (distinct fit sub dis).length_le_of_subset (inside fit sub)

theorem full (fit : Fits r xs n f) (sub : a ⊆ xs) (dis : Apart r a) (len : a.length = n)
    {k : Nat} (lt : k < n) : ∃ y ∈ a, f y = k := by
  apply Classical.byContradiction
  intro no
  have fresh : k ∉ a.map f := fun h => no (List.mem_map.mp h)
  have nd := List.nodup_cons.mpr ⟨fresh,distinct fit sub dis⟩
  have inc : k::a.map f ⊆ List.range n := by
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_range.mpr lt
    exact inside fit sub h
  have bad := nd.length_le_of_subset inc
  simp [len] at bad
  omega

private theorem extremum (r : A → A → Prop) (xs : List A) (nonempty : xs ≠ [])
    (cmp : ∀ x y, r x y ∨ r y x) (trans : ∀ x y z, r x y → r y z → r x z) :
    ∃ x ∈ xs, ∀ y ∈ xs, r x y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x,by simp,by simpa using (cmp x x).elim id id⟩
    obtain ⟨y,m,min⟩ := ih h
    rcases cmp x y with e|e
    · refine ⟨x,by simp,?_⟩
      intro z k
      rcases List.mem_cons.mp k with rfl|t
      · exact (cmp _ _).elim id id
      exact trans _ _ _ e (min _ t)
    refine ⟨y,List.mem_cons_of_mem _ m,?_⟩
    intro z k
    rcases List.mem_cons.mp k with rfl|t
    · exact e
    exact min _ t

private def below (r : A → A → Prop) (a : List A) (x : A) := ∃ y ∈ a, Before r x y
private def above (r : A → A → Prop) (a : List A) (x : A) := ∃ y ∈ a, Before r y x

private theorem split (o : Ranked r rank) (wide : WidthLE r xs n) (sub : a ⊆ xs)
    (dis : Apart r a) (len : a.length = n) (hx : x ∈ xs) :
    below r a x ∨ above r a x := by
  apply Classical.byContradiction
  intro no
  have fresh : x ∉ a := fun h => no (.inl ⟨x,h,.inl rfl⟩)
  have longer : Apart r (x::a) := by
    refine ⟨List.nodup_cons.mpr ⟨fresh,dis.once⟩,?_⟩
    intro i h j k e
    rcases List.mem_cons.mp h with hi|hi <;> rcases List.mem_cons.mp k with kj|kj
    · subst i; subst j; exact Nat.lt_irrefl _ (o.lt _ _ e)
    · subst i; exact no (.inl ⟨_,kj,.inr e⟩)
    · subst j; exact no (.inr ⟨_,hi,.inr e⟩)
    exact dis.free _ hi _ kj e
  have bad := wide (x::a) (fun _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ hx) (fun m => sub m)) longer
  simp [len] at bad
  omega

private theorem stitch (o : Ranked r rank) (wide : WidthLE r xs n)
    (sub : a ⊆ xs) (dis : Apart r a) (len : a.length = n)
    {lo hi : List A} (down : ∀ x, x ∈ lo ↔ x ∈ xs ∧ below r a x)
    (up : ∀ x, x ∈ hi ↔ x ∈ xs ∧ above r a x)
    {g : A → Nat} (left : Fits r lo n f) (right : Fits r hi n g) :
    ∃ c, Fits r xs n c := by
  classical
  have al : a ⊆ lo := fun x h => (down x).mpr ⟨sub h,x,h,.inl rfl⟩
  have ah : a ⊆ hi := fun x h => (up x).mpr ⟨sub h,x,h,.inl rfl⟩
  have select (x : A) : ∃ y, x ∈ hi → y ∈ a ∧ g y = g x := by
    by_cases h : x ∈ hi
    · obtain ⟨y,p⟩ := full right ah dis len (right x h).1
      exact ⟨y,fun _ => p⟩
    exact ⟨x,fun m => (h m).elim⟩
  let k := fun x => Classical.choose (select x)
  have key : ∀ x, x ∈ hi → k x ∈ a ∧ g (k x) = g x :=
    fun x => Classical.choose_spec (select x)
  have other : ∀ x ∈ xs, x ∉ lo → x ∈ hi := fun x m h =>
    (up x).mpr ⟨m,(split o wide sub dis len m).resolve_left
      (fun v => h ((down _).mpr ⟨m,v⟩))⟩
  have cross : ∀ x ∈ lo, ∀ y ∈ hi, f x = f (k y) → Serial r x y := by
    intro x p y q same
    obtain ⟨m,e⟩ := key _ q
    have le : Before r x (k y) := by
      rcases (left _ p).2 _ (al m) same with le|rev
      · exact le
      obtain ⟨w,z,b⟩ := ((down x).mp p).2
      have id := unique dis m z (.inl (thenB o (.inr rev) b))
      exact id.symm ▸ b
    have ge : Before r (k y) y := by
      rcases (right _ (ah m)).2 _ q e with le|rev
      · exact le
      obtain ⟨w,z,b⟩ := ((up y).mp q).2
      have id := unique dis z m (.inl (thenB o b (.inr rev)))
      exact id ▸ b
    exact .inl (thenB o le ge)
  refine ⟨fun x => if x ∈ lo then f x else f (k x),?_⟩
  intro x hx
  constructor
  · dsimp only
    split
    · exact (left x ‹_›).1
    exact (left _ (al (key _ (other x hx ‹_›)).1)).1
  intro y hy e
  dsimp only at e
  split at e <;> split at e
  · exact (left x ‹_›).2 _ ‹_› e
  · exact cross x ‹_› y (other y hy ‹_›) e
  · exact symmS (cross y ‹_› x (other x hx ‹_›) e.symm)
  have l := other x hx ‹_›
  have h := other y hy ‹_›
  obtain ⟨p,i⟩ := key x l
  obtain ⟨q,j⟩ := key y h
  have eq := unique dis p q ((left _ (al p)).2 _ (al q) e)
  exact (right x l).2 _ h (i.symm.trans ((congrArg g eq).trans j))

private theorem ends (o : Ranked r rank) (ne : xs ≠ []) :
    ∃ x ∈ xs, ∃ y ∈ xs, Before r x y ∧ (∀ z ∈ xs, ¬r z x) ∧ ∀ z ∈ xs, ¬r y z := by
  classical
  obtain ⟨x,h,min⟩ := extremum (fun x y => rank x ≤ rank y) xs ne
    (fun _ _ => Nat.le_total _ _) (fun _ _ _ => Nat.le_trans)
  let later := xs.filter fun z => decide (Before r x z)
  have m : ∀ z, z ∈ later ↔ z ∈ xs ∧ Before r x z := by simp [later]
  have l : later ≠ [] := List.ne_nil_of_mem ((m x).mpr ⟨h,.inl rfl⟩)
  obtain ⟨y,k,max⟩ := extremum (fun x y => rank y ≤ rank x) later l
    (fun _ _ => Nat.le_total _ _) (fun _ _ _ a b => Nat.le_trans b a)
  obtain ⟨p,q⟩ := (m y).mp k
  refine ⟨x,h,y,p,q,fun z hz e => Nat.not_lt_of_ge (min z hz) (o.lt _ _ e),?_⟩
  intro z hz e
  exact Nat.not_lt_of_ge (max _ ((m z).mpr ⟨hz,thenB o q (.inr e)⟩)) (o.lt _ _ e)

/-- Finite Dilworth in placement form. The support may repeat items.
Only a simultaneous demand has to be duplicate free. -/
theorem allocate (o : Ranked r rank) (wide : WidthLE r xs n) : ∃ f, Fits r xs n f := by
  classical
  suffices aux : ∀ k, ∀ ys : List A, ys.length ≤ k → ∀ w, WidthLE r ys w →
      ∃ f, Fits r ys w f from aux xs.length xs (Nat.le_refl _) n wide
  intro k
  induction k with
  | zero =>
    intro ys h w _
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    exact ⟨fun _ => 0,by simp [e,Fits]⟩
  | succ k ih =>
    intro xs size n wide
    by_cases ne : xs = []
    · exact ⟨fun _ => 0,by simp [ne,Fits]⟩
    obtain ⟨u,p,v,q,uv,least,greatest⟩ := ends o ne
    cases n with
    | zero =>
      have bad := wide [u] (by simpa using p) ⟨by simp,by
        simp only [List.mem_singleton]
        rintro _ rfl _ rfl e
        exact Nat.lt_irrefl _ (o.lt _ _ e)⟩
      contradiction
    | succ n =>
      by_cases middle : ∃ a : List A, a ⊆ xs ∧ Apart r a ∧ a.length = n+1 ∧
          (∃ x ∈ xs, ¬below r a x) ∧ ∃ y ∈ xs, ¬above r a y
      · obtain ⟨a,sub,dis,len,⟨y,my,no⟩,z,mz,none⟩ := middle
        have part (P : A → Prop) (w : ∃ x ∈ xs, ¬P x) :
            ∃ l : List A, (∀ x, x ∈ l ↔ x ∈ xs ∧ P x) ∧ ∃ f, Fits r l (n+1) f := by
          let l := xs.filter (fun x => decide (P x))
          have tight : l.length < xs.length :=
            List.length_filter_lt_length_iff_exists.mpr (by simpa using w)
          have view : ∀ x, x ∈ l ↔ x ∈ xs ∧ P x := by simp [l]
          exact ⟨l,view,ih l (by omega) _ (fun t a =>
            wide t (fun x h => ((view x).mp (a h)).1))⟩
        obtain ⟨lo,d,f,left⟩ := part (below r a) ⟨y,my,no⟩
        obtain ⟨hi,h,g,right⟩ := part (above r a) ⟨z,mz,none⟩
        exact stitch o wide sub dis len d h left right
      let rest := xs.filter fun x => decide (x ≠ u ∧ x ≠ v)
      have view : ∀ x, x ∈ rest ↔ x ∈ xs ∧ x ≠ u ∧ x ≠ v := by simp [rest]
      have tight : rest.length < xs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨u,p,by simp⟩
      have small : WidthLE r rest n := by
        intro a inc dis
        have t := fun x (h : x ∈ a) => (view x).mp (inc h)
        have sub : a ⊆ xs := fun x h => (t x h).1
        have le := wide _ sub dis
        apply Nat.le_of_lt_succ
        apply Nat.lt_of_le_of_ne le
        intro len
        apply middle
        refine ⟨a,sub,dis,len,⟨v,q,?_⟩,u,p,?_⟩
        · rintro ⟨x,h,e|e⟩
          · exact (t x h).2.2 e.symm
          exact greatest _ (sub h) e
        rintro ⟨x,h,e|e⟩
        · exact (t x h).2.1 e
        exact least _ (sub h) e
      obtain ⟨f,ok⟩ := ih rest (by omega) n small
      have side : ∀ x ∈ xs, x ∉ rest → x = u ∨ x = v := by
        intro x hx
        rw [view]
        grind
      refine ⟨fun x => if x ∈ rest then f x else n,?_⟩
      intro x hx
      constructor
      · dsimp only
        split
        · exact Nat.lt_succ_of_lt (ok _ ‹_›).1
        exact Nat.lt_succ_self _
      intro y hy e
      dsimp only at e
      split at e <;> split at e
      · exact (ok x ‹_›).2 y ‹_› e
      · exact (Nat.ne_of_lt (ok x ‹_›).1 e).elim
      · exact (Nat.ne_of_lt (ok y ‹_›).1 e.symm).elim
      rcases side x hx ‹_› with rfl|rfl <;> rcases side y hy ‹_› with rfl|rfl
      · exact reflS
      · exact .inl uv
      · exact symmS (.inl uv)
      exact reflS

theorem width (o : Ranked r rank) : (∃ f, Fits r xs n f) ↔ WidthLE r xs n :=
  ⟨fun ⟨_,h⟩ => lower h,allocate o⟩

variable {I : Type} {plans : I → A → Nat}

/-- A mode can be chosen separately by every writer. -/
def Compatible (r : A → A → Prop) (xs : List A) (n : Nat) (plans : I → A → Nat) :=
  ∀ i x, x ∈ xs → plans i x < n ∧ ∀ j y, y ∈ xs → plans i x = plans j y → Serial r x y

theorem independent : Compatible r xs n plans ↔
    ∀ choose : A → I, Fits r xs n (fun x => plans (choose x) x) := by
  classical
  constructor
  · intro ok c x m
    exact ⟨(ok _ _ m).1,fun y h => (ok _ _ m).2 _ y h⟩
  intro every i x m
  refine ⟨(every (fun _ => i) x m).1,?_⟩
  intro j y h eq
  by_cases e : x = y
  · exact .inl (.inl e)
  let choice := fun z => if z = x then i else j
  exact (every choice x m).2 y h (by simpa [choice,Ne.symm e] using eq)

/-- A fully occupied frontier fixes every one of its writers'
addresses across all independently usable modes. -/
theorem rigid (ok : Compatible r xs n plans) (sub : a ⊆ xs)
    (dis : Apart r a) (len : a.length = n) (m : x ∈ a) (i j : I) :
    plans i x = plans j x := by
  have fit : Fits r xs n (plans j) := independent.mp ok (fun _ => j)
  obtain ⟨y,h,e⟩ := full fit sub dis len (ok i x (sub m)).1
  have same := unique dis m h ((ok i x (sub m)).2 j y (sub h) e.symm)
  exact same.symm ▸ e.symm

/-- The exact set of legal new addresses in the presence of all old
writers, including those suspended in the middle of their work. -/
def Free (r : A → A → Prop) (xs : List A) (plans : I → A → Nat) (x : A) (k : Nat) :=
  ∀ i y, y ∈ xs → k = plans i y → Serial r x y

def extend (plans : I → A → Nat) (g : A → Nat) : Option I → A → Nat
  | none => g
  | some i => plans i

theorem addPlan (ok : Compatible r xs n plans) :
    Compatible r xs n (extend plans f) ↔
      Fits r xs n f ∧ ∀ x ∈ xs, Free r xs plans x (f x) := by
  constructor
  · intro h
    exact ⟨independent.mp h (fun _ => none),fun x m i y => (h none x m).2 (some i) y⟩
  rintro ⟨fit,free⟩ (_|i) x m
  · refine ⟨(fit x m).1,?_⟩
    rintro (_|j) y h e
    · exact (fit x m).2 y h e
    exact free x m j y h e
  refine ⟨(ok i x m).1,?_⟩
  rintro (_|j) y h e
  · exact symmS (free y h i x m e.symm)
  exact (ok i x m).2 j y h e

end Koto.ChainStorage
