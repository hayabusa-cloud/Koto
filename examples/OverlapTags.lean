import Init

/-! Conditional updates with an arbitrarily delayed operand. A version
is local to a field. The payload may change in a version without a new
tag, subject to the declared support. -/
namespace Koto.OverlapTags

variable {P V L G : Type} (delay : P → P → Prop) (possible : P → V → Prop)

def Collision (i j : P) :=
  i ≠ j ∧ (delay i j ∨ delay j i) ∧ ∃ v, possible i v ∧ possible j v

def Proper (tag : P → L) :=
  ∀ i j, Collision delay possible i j → tag i ≠ tag j

/-- The held request at i can be tested in place or after a delay.
No identifier of the current version is supplied to the receiver. -/
def Detects (tag : P → L) :=
  ∃ accept : P → V → L → Prop, ∀ i j v, i = j ∨ delay i j → possible j v →
    (accept i v (tag j) ↔ i = j)

theorem exact (tag : P → L) : Detects delay possible tag ↔ Proper delay possible tag := by
  constructor
  · rintro ⟨accept,ok⟩ i j ⟨ne,d,v,x,y⟩ eq
    rcases d with d|d
    · have t := (ok i i v (.inl rfl) x).mpr rfl
      rw [eq] at t
      exact ne ((ok i j v (.inr d) y).mp t)
    have t := (ok j j v (.inl rfl) y).mpr rfl
    rw [← eq] at t
    exact ne ((ok j i v (.inr d) x).mp t).symm
  intro proper
  refine ⟨fun i v l => possible i v ∧ tag i = l,?_⟩
  intro i j v d y
  constructor
  · rintro ⟨x,eq⟩
    rcases d with e|e
    · exact e
    exact Classical.byContradiction fun ne => proper i j ⟨ne,.inl e,v,x,y⟩ eq
  rintro rfl
  exact ⟨y,rfl⟩

/-- If the comparator is a plain equality CAS on the word read earlier,
the same bound applies, conditional on that payload still matching. -/
def StaleFree (tag : P → L) :=
  ∀ i j, delay i j → ∀ x y, possible i x → possible j y →
    (tag i,x) = (tag j,y) → i = j

theorem raw (tag : P → L) : StaleFree delay possible tag ↔ Proper delay possible tag := by
  constructor
  · rintro ok i j ⟨ne,d,v,x,y⟩ eq
    rcases d with d|d
    · exact ne (ok i j d v v x y (Prod.ext eq rfl))
    exact ne (ok j i d v v y x (Prod.ext eq.symm rfl)).symm
  rintro ok i j d x y a b eq
  have he := Prod.mk.inj eq
  obtain ⟨m,rfl⟩ := he
  exact Classical.byContradiction fun ne => ok i j ⟨ne,.inl d,x,a,b⟩ m

def Keyed (key : P → G) := ∀ i j, i ≠ j →
  (Collision delay possible i j ↔ key i = key j)

def InjectiveOn (key : P → G) (tag : P → L) :=
  ∀ i j, key i = key j → tag i = tag j → i = j

theorem partition {key : P → G} (h : Keyed delay possible key) (tag : P → L) :
    Detects delay possible tag ↔ InjectiveOn key tag := by
  rw [exact]
  constructor
  · exact fun ok i j e m => Classical.byContradiction fun ne => ok i j ((h i j ne).mpr e) m
  exact fun ok i j bad eq => bad.1 (ok i j ((h i j bad.1).mp bad) eq)

theorem capacity {key : P → G} (h : Keyed delay possible key) (L : Type) :
    (∃ tag : P → L, Detects delay possible tag) ↔
    ∀ g, ∃ f : {i // key i = g} → L, ∀ i j, f i = f j → i = j := by
  constructor
  · rintro ⟨tag,ok⟩ g
    exact ⟨fun i => tag i.val,fun i j eq => Subtype.ext
      ((partition _ _ h tag).mp ok _ _ (i.property.trans j.property.symm) eq)⟩
  intro fits
  let f := fun g => Classical.choose (fits g)
  refine ⟨fun i => f (key i) ⟨i,rfl⟩,(partition _ _ h _).mpr ?_⟩
  intro i j e
  let lift : (g : G) → key i = g → L := fun g eq => f g ⟨i,eq⟩
  have move : lift (key i) rfl = lift (key j) e :=
    (show ∀ g (q : key i = g), lift (key i) rfl = lift g q from by rintro _ rfl; rfl) _ e
  intro same
  exact congrArg Subtype.val (Classical.choose_spec (fits (key j)) ⟨i,e⟩ ⟨j,rfl⟩
    (move.symm.trans same))

/-- Full delay at each address and disjoint, inhabited payload classes
make the address and class together the exact key. -/
theorem classes {A : Type} (loc : P → A) (kind : P → G)
    (serial : ∀ i j, (delay i j ∨ delay j i) ↔ loc i = loc j)
    (observable : ∀ i j, (∃ v, possible i v ∧ possible j v) ↔ kind i = kind j) :
    Keyed delay possible (fun i => (loc i,kind i)) := by
  intro i j ne
  simp [Collision,ne,serial,observable]

end Koto.OverlapTags
