import TackRelay

/-! The coarsest common serializer for both argument positions of a
family of binary observations. Only reachable codes require a decoder. -/
namespace Koto.TackLaw

variable {A X Y W : Type} (f : A → X → X → Y)

def Interchange (x y : X) := ∀ i z, f i x z = f i y z ∧ f i z x = f i z y

structure Codec (W : Type) where
  send : X → W
  read : A → W → W → Y
  law : ∀ i x y, read i (send x) (send y) = f i x y

def profile (x : X) (i : A) (z : X) := (f i x z,f i z x)
def Class := { v : A → X → Y × Y // ∃ x, profile f x = v }

def tag (x : X) : Class f := ⟨profile f x,x,rfl⟩

theorem equal (x y) : tag f x = tag f y ↔ Interchange f x y := by
  constructor
  · intro h i z
    have a := congrFun (congrFun (congrArg Subtype.val h) i) z
    exact Prod.mk.inj a
  intro h
  exact Subtype.ext (funext fun i => funext fun z => Prod.ext (h i z).1 (h i z).2)

theorem necessary (c : Codec f W) {x y} (h : c.send x = c.send y) :
    Interchange f x y := by
  intro i z
  rw [← c.law,← c.law,← c.law,← c.law,h]
  exact ⟨rfl,rfl⟩

noncomputable def canonical : Codec f (Class f) where
  send := tag f
  read i a b := f i a.property.choose b.property.choose
  law i x y := by
    have rep (z) := (equal f (tag f z).property.choose z).mp
      (Subtype.ext (tag f z).property.choose_spec)
    exact ((rep x i _).1).trans (rep y i x).2

/-- Unique factorization on the used alphabet. -/
def Used (c : Codec f W) := { v : W // ∃ x, c.send x = v }

def code (c : Codec f W) (x : X) : Used f c := ⟨c.send x,x,rfl⟩

theorem factor (c : Codec f W) :
    ∃ h : Used f c → Class f, (∀ x, h (code f c x) = tag f x) ∧
      (∀ y, ∃ w, h w = y) ∧
      ∀ g, (∀ x, g (code f c x) = tag f x) → g = h := by
  let h := fun w : Used f c => tag f w.property.choose
  have spec (x : X) : h (code f c x) = tag f x :=
    (equal f _ _).mpr (necessary f c (code f c x).property.choose_spec)
  refine ⟨h,spec,?_,?_⟩
  · rintro ⟨_,x,rfl⟩
    exact ⟨code f c x,spec x⟩
  intro g ok
  funext w
  obtain ⟨_,x,rfl⟩ := w
  exact (ok x).trans (spec x).symm

end Koto.TackLaw
