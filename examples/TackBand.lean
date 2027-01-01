import TackLaw

/-! Exact joint alphabet when pending words must be reused across
two different encoders. Profiles describe within-mode distinctions.
A demand edge requires one old symbol to equal one new symbol. -/
namespace Koto.TackBand
open Function
variable {X Y U V W P : Type}

def Rest (f : X → U) (a : P → U) :=
  { u : U // (∃ x, f x = u) ∧ ∀ p, a p ≠ u }

def Reserve (tag : P → W) (S : Type) :=
  ∃ h : S → W, Injective h ∧ ∀ p s, tag p ≠ h s

def Distinguishes (f : X → U) (send : X → W) :=
  ∀ x y, send x = send y → f x = f y

theorem outside (f : X → U) (a : P → U) (send : X → W) (tag : P → W)
    (ok : Distinguishes f send) (used : ∀ p, ∃ x, f x = a p ∧ send x = tag p) :
    Reserve tag (Rest f a) := by
  let get := fun s : Rest f a => s.property.1.choose
  have val (s : Rest f a) : f (get s) = s.val := s.property.1.choose_spec
  refine ⟨fun s => send (get s),?_,?_⟩
  · intro s t h
    exact Subtype.ext ((val s).symm.trans ((ok _ _ h).trans (val t)))
  intro p s h
  obtain ⟨x,hx,hs⟩ := used p
  exact s.property.2 p (hx.symm.trans ((ok x _ (hs.trans h)).trans (val s)))

/-- Totalize a partially prescribed encoder. An unconstrained input
may reuse any occupied tag with its profile, or the corresponding spare. -/
theorem allocate (f : X → U) (a : P → U) (tag : P → W)
    (inj : Injective tag) (reserve : Reserve tag (Rest f a))
    (need : X → P → Prop)
    (fits : ∀ x p, need x p → f x = a p)
    (one : ∀ x p q, need x p → need x q → p = q) :
    ∃ send : X → W, Distinguishes f send ∧ ∀ x p, need x p → send x = tag p := by
  classical
  obtain ⟨spare,exactSpare,apart⟩ := reserve
  let matchWord := fun x w =>
    (∃ p, a p = f x ∧ tag p = w) ∨
    (∃ s : Rest f a, s.val = f x ∧ spare s = w)
  have pick (x : X) : ∃ w, matchWord x w ∧ ∀ p, need x p → w = tag p := by
    by_cases active : ∃ p, need x p
    · obtain ⟨p,h⟩ := active
      exact ⟨tag p,.inl ⟨p,(fits x p h).symm,rfl⟩,fun q g => congrArg tag (one x p q h g)⟩
    have none (w : W) : ∀ p, need x p → w = tag p := fun p m => False.elim (active ⟨p,m⟩)
    by_cases held : ∃ p, a p = f x
    · obtain ⟨p,h⟩ := held
      exact ⟨tag p,.inl ⟨p,h,rfl⟩,none _⟩
    let s : Rest f a := ⟨f x,⟨x,rfl⟩,fun p h => held ⟨p,h⟩⟩
    exact ⟨spare s,.inr ⟨s,rfl,rfl⟩,none _⟩
  refine ⟨fun x => (pick x).choose,?_,fun x => (pick x).choose_spec.2⟩
  intro x y h
  rcases (pick x).choose_spec.1 with ⟨p,xp,hp⟩|⟨s,xs,hs⟩ <;>
    rcases (pick y).choose_spec.1 with ⟨q,yq,hq⟩|⟨t,yt,ht⟩
  · exact xp.symm.trans ((congrArg a (inj (hp.trans (h.trans hq.symm)))).trans yq)
  · exact False.elim (apart p t (hp.trans (h.trans ht.symm)))
  · exact False.elim (apart q s (hq.trans (h.symm.trans hs.symm)))
  exact xs.symm.trans ((congrArg Subtype.val (exactSpare (hs.trans (h.trans ht.symm)))).trans yt)

variable (f : X → U) (g : Y → V) (d : X → Y → Prop)

def Pairs := { uv : U × V // ∃ x y, d x y ∧ f x = uv.1 ∧ g y = uv.2 }
def left (p : Pairs f g d) := p.val.1
def right (p : Pairs f g d) := p.val.2
def pair (x y) (h : d x y) : Pairs f g d := ⟨(f x,g y),x,y,h,rfl,rfl⟩

def Consistent :=
  (∀ x y z, d x y → d x z → g y = g z) ∧
  (∀ x y z, d y x → d z x → f y = f z)

/-- The two reserves may overlap arbitrarily. -/
def Capacity (W : Type) :=
  ∃ tag : Pairs f g d → W, Injective tag ∧
    Reserve tag (Rest f (left f g d)) ∧ Reserve tag (Rest g (right f g d))

def Code (W : Type) :=
  ∃ (u : X → W) (v : Y → W), Distinguishes f u ∧ Distinguishes g v ∧
    ∀ x y, d x y → u x = v y

theorem lower (ok : Code f g d W) : Consistent f g d ∧ Capacity f g d W := by
  obtain ⟨u,v,h,k,both⟩ := ok
  refine ⟨⟨fun x y z a b => k y z ((both x y a).symm.trans (both x z b)),
    fun x y z a b => h y z ((both y x a).trans (both z x b).symm)⟩,?_⟩
  have edge (p : Pairs f g d) :
      ∃ w, (∃ x, f x = left f g d p ∧ u x = w) ∧
        (∃ y, g y = right f g d p ∧ v y = w) := by
    obtain ⟨x,y,a,b,c⟩ := p.property
    exact ⟨u x,⟨x,b,rfl⟩,⟨y,c,(both x y a).symm⟩⟩
  let tag := fun p => (edge p).choose
  refine ⟨tag,?_,outside f _ u tag h (fun p => (edge p).choose_spec.1),
    outside g _ v tag k (fun p => (edge p).choose_spec.2)⟩
  intro p q eq
  obtain ⟨⟨x,a,b⟩,⟨y,c,e⟩⟩ := (edge p).choose_spec
  obtain ⟨⟨z,m,n⟩,⟨t,r,s⟩⟩ := (edge q).choose_spec
  exact Subtype.ext (Prod.ext (a.symm.trans ((h x z (b.trans (eq.trans n.symm))).trans m))
    (c.symm.trans ((k y t (e.trans (eq.trans s.symm))).trans r)))

theorem exact : Code f g d W ↔ Consistent f g d ∧ Capacity f g d W := by
  refine ⟨lower _ _ _,?_⟩
  rintro ⟨ok,tag,inj,l,r⟩
  obtain ⟨u,h,a⟩ := allocate f (left f g d) tag inj l
    (fun x p => ∃ y, ∃ h : d x y, pair f g d x y h = p)
    (by rintro x _ ⟨y,h,rfl⟩; rfl)
    (by
      rintro x _ _ ⟨y,h,rfl⟩ ⟨z,k,rfl⟩
      exact Subtype.ext (Prod.ext rfl (ok.1 x y z h k)))
  obtain ⟨v,k,b⟩ := allocate g (right f g d) tag inj r
    (fun y p => ∃ x, ∃ h : d x y, pair f g d x y h = p)
    (by rintro y _ ⟨x,h,rfl⟩; rfl)
    (by
      rintro y _ _ ⟨x,h,rfl⟩ ⟨z,k,rfl⟩
      exact Subtype.ext (Prod.ext (ok.2 y x z h k) rfl))
  exact ⟨u,v,h,k,fun x y m =>
    (a x _ ⟨y,m,rfl⟩).trans (b y _ ⟨x,m,rfl⟩).symm⟩


/-- A common pool of spare words. These two injective maps can
overlap. Taking the larger residual type recovers the finite maximum. -/
theorem upper {T : Type}
    (a : Rest f (left f g d) → T) (b : Rest g (right f g d) → T)
    (ha : Injective a) (hb : Injective b) (ok : Consistent f g d) :
    Code f g d (Pairs f g d ⊕ T) :=
  (exact _ _ _).mpr ⟨ok,Sum.inl,fun _ _ h => Sum.inl.inj h,
    ⟨fun s => Sum.inr (a s),fun _ _ h => ha (Sum.inr.inj h),fun _ _ h => by contradiction⟩,
    ⟨fun s => Sum.inr (b s),fun _ _ h => hb (Sum.inr.inj h),fun _ _ h => by contradiction⟩⟩

theorem pack {S : Type} (tag : P → W) (h : Injective tag) (r : Reserve tag S) :
    ∃ f : P ⊕ S → W, Injective f := by
  obtain ⟨a,k,ne⟩ := r
  refine ⟨Sum.elim tag a,?_⟩
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (h eq)
  · exact False.elim (ne _ _ eq)
  · exact False.elim (ne _ _ eq.symm)
  exact congrArg Sum.inr (k eq)

theorem tight (ok : Code f g d W) :
    (∃ a : Pairs f g d ⊕ Rest f (left f g d) → W, Injective a) ∧
    (∃ b : Pairs f g d ⊕ Rest g (right f g d) → W, Injective b) := by
  obtain ⟨tag,h,l,r⟩ := (lower _ _ _ ok).2
  exact ⟨pack tag h l,pack tag h r⟩

/-- A change can require strictly finer coding than equality of
profiles in the old deployment. -/
theorem split {u : X → W} {v : Y → W} (k : Distinguishes g v)
    (both : ∀ x y, d x y → u x = v y)
    {x z y t} (a : d x y) (b : d z t) (h : g y ≠ g t) : u x ≠ u z :=
  fun eq => h (k y t ((both x y a).symm.trans (eq.trans (both z t b))))

end Koto.TackBand
