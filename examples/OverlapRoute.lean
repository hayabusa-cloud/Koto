import OverlapCommit

/-! A physical slot can change occupants while an old comparison is
still in flight. Paths carry individual operands. A drain cuts only
the paths on which that operand cannot survive. -/
namespace Koto.OverlapRoute

variable {T A B W L : Type}

abbrev Table (B A W : Type) := B → A → W → Prop

structure Network (T A B W : Type) where
  issue : T → Table B A W
  cross : T → T → Table B A W
  live : T → Table B A W

variable (d : Network T A B W) (tag : A → L)

inductive May : T → Table B A W
  | start {t b a w} : d.issue t b a w → May t b a w
  | move {s t b a w} : May s b a w → d.cross s t b a w → May t b a w

def Closed (f : T → Table B A W) :=
  (∀ t b a w, d.issue t b a w → f t b a w) ∧
  ∀ s t b a w, f s b a w → d.cross s t b a w → f t b a w

theorem invariant : Closed d (May d) :=
  ⟨fun _ _ _ _ h => .start h,fun _ _ _ _ _ h k => .move h k⟩

theorem least {f : T → Table B A W} (ok : Closed d f)
    {t b a w} (h : May d t b a w) : f t b a w := by
  induction h with
  | start e => exact ok.1 _ _ _ _ e
  | move _ e ih => exact ok.2 _ _ _ _ _ ih e

def Accepts (f : Table B A W) (v : Table B A W) :=
  ∀ b a x w y, f b a w → v b x y →
    ((tag a,w) = (tag x,y) ↔ a = x ∧ w = y)

def Safe := ∀ t, Accepts tag (May d t) (d.live t)

def Conflict (a x : A) :=
  a ≠ x ∧ ∃ t b w, May d t b a w ∧ d.live t b x w

theorem guards :
    Safe d tag ↔ ∀ a x, Conflict d a x → tag a ≠ tag x := by
  constructor
  · rintro ok a x ⟨ne,t,b,w,y,z⟩ eq
    exact ne (((ok t b a x w w y z).mp (Prod.ext eq rfl)).1)
  intro sep t b a x w y may now
  constructor
  · intro eq
    obtain ⟨e,rfl⟩ := Prod.mk.inj eq
    exact ⟨Classical.byContradiction fun ne => sep a x ⟨ne,t,b,w,may,now⟩ e,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem localProof : Safe d tag ↔
    ∃ f, Closed d f ∧ ∀ t, Accepts tag (f t) (d.live t) := by
  refine ⟨fun ok => ⟨_,invariant d,ok⟩,?_⟩
  rintro ⟨f,closed,ok⟩ t b a x w y old now
  exact ok t b a x w y (least d closed old) now

/-- The two participants must agree on just one boundary predicate.
It can be larger than either participant's private reachability. -/
def Joins (l r : Network T A B W) : Prop :=
  ∀ f, Closed d f ↔ Closed l f ∧ Closed r f

def union (l r : Network T A B W) : Network T A B W :=
  ⟨fun t b a w => l.issue t b a w ∨ r.issue t b a w,
   fun s t b a w => l.cross s t b a w ∨ r.cross s t b a w,
   fun t b a w => l.live t b a w ∨ r.live t b a w⟩

theorem join (l r : Network T A B W) : Joins (union l r) l r := by
  intro f
  constructor
  · intro ok
    exact ⟨⟨fun t b a w e => ok.1 t b a w (.inl e),
      fun s t b a w m e => ok.2 s t b a w m (.inl e)⟩,
      ⟨fun t b a w e => ok.1 t b a w (.inr e),
      fun s t b a w m e => ok.2 s t b a w m (.inr e)⟩⟩
  rintro ⟨a,c⟩
  exact ⟨fun t b x w e => e.elim (a.1 t b x w) (c.1 t b x w),
    fun s t b x w m e => e.elim (a.2 s t b x w m) (c.2 s t b x w m)⟩

def Checks (f : T → Table B A W) := Closed d f ∧ ∀ t, Accepts tag (f t) (d.live t)

theorem composition (l r : Network T A B W) :
    Safe (union l r) tag ↔ ∃ f, Checks l tag f ∧ Checks r tag f := by
  rw [localProof]
  constructor
  · rintro ⟨f,h,ok⟩
    obtain ⟨a,c⟩ := (join l r f).mp h
    exact ⟨f,⟨a,fun t b i x w y m v => ok t b i x w y m (.inl v)⟩,
      c,fun t b i x w y m v => ok t b i x w y m (.inr v)⟩
  rintro ⟨f,⟨a,v⟩,c,u⟩
  exact ⟨f,(join l r f).mpr ⟨a,c⟩,fun t b i x w y m h =>
    h.elim (v t b i x w y m) (u t b i x w y m)⟩

/-- Dual interface of a continuation. A single old operand already
suffices as a witness. Future local sends are checked independently. -/
inductive Bad : T → Table B A W
  | hit {t b a x w} : d.live t b x w → a ≠ x → tag a = tag x → Bad t b a w
  | earlier {s t b a w} : d.cross s t b a w → Bad t b a w → Bad s b a w

theorem backwards : Safe d tag ↔
    ∀ t b a w, d.issue t b a w → ¬ Bad d tag t b a w := by
  constructor
  · intro safe t b a w issued bad
    have old : May d t b a w := .start issued
    clear issued
    induction bad with
    | hit v ne eq => exact (guards d tag).mp safe _ _ ⟨ne,_,_,_,old,v⟩ eq
    | earlier e _ ih => exact ih (.move old e)
  intro ok
  apply (guards d tag).mpr
  rintro a x ⟨ne,t,b,w,m,v⟩ eq
  have bad : Bad d tag t b a w := .hit v ne eq
  clear v ne eq
  induction m with
  | start e => exact ok _ _ _ _ e bad
  | move _ e ih => exact ih (.earlier e bad)

def attach (t : T) (f : Table B A W) : Network T A B W :=
  { d with issue := fun s b a w => d.issue s b a w ∨ s = t ∧ f b a w }

theorem stable (t : T) (f : Table B A W) {s b a w} :
    Bad (attach d t f) tag s b a w ↔ Bad d tag s b a w := by
  constructor <;> intro m <;> induction m with
  | hit v ne eq => exact .hit v ne eq
  | earlier e _ ih => exact .earlier e ih

theorem boundary (t : T) (f : Table B A W) :
    Safe (attach d t f) tag ↔ Safe d tag ∧ ∀ b a w, f b a w → ¬ Bad d tag t b a w := by
  rw [backwards,backwards]
  constructor
  · intro h
    exact ⟨fun s b a w m v => h s b a w (.inl m) ((stable d tag t f).mpr v),
      fun b a w m v => h t b a w (.inr ⟨rfl,m⟩) ((stable d tag t f).mpr v)⟩
  rintro ⟨left,right⟩ s b a w m v
  have bad := (stable d tag t f).mp v
  rcases m with z|⟨rfl,z⟩
  · exact left _ _ _ _ z bad
  exact right _ _ _ z bad

def retain (t : T) (f : Table B A W) : Table B A W :=
  fun b a w => f b a w ∧ ¬ Bad d tag t b a w

theorem greatest (valid : Safe d tag) (t : T) (f g : Table B A W) :
    ((∀ b a w, g b a w → f b a w) ∧ Safe (attach d t g) tag) ↔
    ∀ b a w, g b a w → retain d tag t f b a w := by
  rw [boundary]
  exact ⟨fun h b a w m => ⟨h.1 b a w m,h.2.2 b a w m⟩,
    fun h => ⟨fun b a w m => (h b a w m).1,valid,fun b a w m => (h b a w m).2⟩⟩

/-- Future safety tests by incoming operands recover the whole
backward interface. Thus every distinction it makes is necessary. -/
theorem complete (left right : Network T A B W) (t u : T)
    (l : Safe left tag) (r : Safe right tag) :
    (∀ f, Safe (attach left t f) tag ↔ Safe (attach right u f) tag) ↔
      Bad left tag t = Bad right tag u := by
  constructor
  · intro obs
    funext b a w
    apply propext
    have h := obs (fun x y z => x = b ∧ y = a ∧ z = w)
    rw [boundary,boundary] at h
    constructor
    · intro yes
      apply Classical.byContradiction
      intro no
      exact (h.mpr ⟨r,by rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact no⟩).2 b a w ⟨rfl,rfl,rfl⟩ yes
    intro yes
    apply Classical.byContradiction
    intro no
    exact (h.mp ⟨l,by rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact no⟩).2 b a w ⟨rfl,rfl,rfl⟩ yes
  intro eq f
  rw [boundary,boundary,eq]
  exact ⟨fun h => ⟨r,h.2⟩,fun h => ⟨l,h.2⟩⟩

end Koto.OverlapRoute
