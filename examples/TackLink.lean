import TackBand

/-! One word at the old receiver supplies the second argument.
At the other placement a word supplies the first. The two serializers
can differ and each receiver retains its full local argument. -/
namespace Koto.TackLink
open TackBand
variable {A X R W : Type} (f : A → X → X → R)

def col (y : X) (i : A) (x : X) := f i x y
def row (x : X) (i : A) (y : X) := f i x y

structure Pair (W : Type) where
  old : X → W
  new : X → W
  atLeft : A → X → W → R
  atRight : A → X → W → R
  left : ∀ i x y, atLeft i x (old y) = f i x y
  right : ∀ i x y, atRight i y (new x) = f i x y

theorem distinguish (c : Pair f W) :
    Distinguishes (col f) c.old ∧ Distinguishes (row f) c.new := by
  constructor
  · intro x y h
    funext i z
    rw [col,col,← c.left,← c.left,h]
  intro x y h
  funext i z
  rw [row,row,← c.right,← c.right,h]

noncomputable def build (u v : X → W)
    (a : Distinguishes (col f) u) (b : Distinguishes (row f) v) : Pair f W := by
  classical
  let decode (send : X → W) (w : W) (fallback : X) :=
    if h : ∃ x, send x = w then h.choose else fallback
  have ok (send : X → W) (x z) : send (decode send (send x) z) = send x := by
    have h : ∃ y, send y = send x := ⟨x,rfl⟩
    simp only [decode,dite_eq_left h]
    exact h.choose_spec
  exact ⟨u,v,fun i x w => f i x (decode u w x),fun i y w => f i (decode v w y) y,
    fun i x y => congrFun (congrFun (a _ _ (ok u y x)) i) x,
    fun i x y => congrFun (congrFun (b _ _ (ok v x y)) i) y⟩

theorem synthesis (d : X → X → Prop) :
    (∃ c : Pair f W, ∀ x y, d x y → c.old x = c.new y) ↔
      Consistent (col f) (row f) d ∧ Capacity (col f) (row f) d W := by
  rw [← TackBand.exact]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c.old,c.new,(distinguish f c).1,(distinguish f c).2,h⟩
  rintro ⟨u,v,a,b,h⟩
  exact ⟨build f u v a b,h⟩

/-- A separation for arbitrary products. Static observers need only
one projection each. Supporting all diagonal identifications forces
the whole product to be recoverable from a single old word. -/
def cross {I J : Type} (_ : Unit) (x y : I × J) := (x.1,y.2)

theorem projections (I J : Type) :
    Distinguishes (col (@cross I J)) Prod.snd ∧
    Distinguishes (row (@cross I J)) Prod.fst := by
  constructor
  · intro x y h
    funext i z
    exact Prod.ext rfl h
  intro x y h
  funext i z
  exact Prod.ext h rfl

theorem product {I J : Type} (c : Pair (@cross I J) W)
    (same : ∀ x, c.old x = c.new x) :
    Function.Injective c.old := by
  intro x y h
  have a := (distinguish _ c).1 x y h
  have b := (distinguish _ c).2 x y ((same x).symm.trans (h.trans (same y)))
  have fst := congrArg Prod.fst (congrFun (congrFun b ()) y)
  have snd := congrArg Prod.snd (congrFun (congrFun a ()) x)
  exact Prod.ext fst snd

theorem attained (I J : Type) :
    ∃ c : Pair (@cross I J) (I × J), ∀ x, c.old x = c.new x :=
  ⟨⟨id,id,cross,fun i y x => cross i x y,fun _ _ _ => rfl,fun _ _ _ => rfl⟩,fun _ => rfl⟩

end Koto.TackLink
