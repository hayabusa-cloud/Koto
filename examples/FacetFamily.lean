import FacetWidth
import BraidPlace

namespace Koto.Facet
open Braid
variable {T I J H X : Type} {F : I → Bag T} {D : J → Bag T} {B : H → Bag T}
  {x y z : Bag T}

def Minimal (F : I → Bag T) (i : I) :=
  ∀ j, part (F j) (F i) → part (F i) (F j)

def basis (F : I → Bag T) (i : {i // Minimal F i}) := F i.val

theorem reducedBasis (F : I → Bag T) : Reduced (basis F) :=
  fun i j sub => j.property i.val sub

theorem partChain (h : part x y) (k : part y z) : part x z := fun t a => k _ (h t a)

theorem descend (F : I → Bag T) (i : I) (xs : List I) :
    ∃ j, part (F j) (F i) ∧ ∀ k, k ∈ xs → part (F k) (F j) → part (F j) (F k) := by
  induction xs with
  | nil => exact ⟨i,fun _ a => a,by simp⟩
  | cons k xs ih =>
    obtain ⟨j,t,m⟩ := ih
    by_cases e : part (F k) (F j)
    · refine ⟨k,partChain e t,?_⟩
      intro l p a
      rcases List.mem_cons.mp p with rfl|p
      · exact fun _ h => h
      exact partChain e (m l p (partChain a e))
    refine ⟨j,t,?_⟩
    intro l p a
    rcases List.mem_cons.mp p with rfl|p
    · exact (e a).elim
    exact m l p a

theorem compact (d : Cover I) : wins (basis F) x ↔ wins F x := by
  constructor
  · intro h i
    obtain ⟨j,t,p⟩ := descend F i d.items
    obtain ⟨w,k,l⟩ := h ⟨j,fun a => p a (d.full a)⟩
    exact ⟨w,t w k,l⟩
  exact fun h i => h i.val

/-- The residual for all future joins gives a lower bound even when
the presentation includes arbitrary redundant observations. -/
theorem irreducible (d : Cover I) :
    Residual F x = Residual F y ↔ status (basis F) x = status (basis F) y := by
  have same (w : Bag T) : Residual (basis F) w = Residual F w :=
    funext fun _ => propext (compact d)
  rw [← same x,← same y,exactMemory (reducedBasis F)]

variable {Q E S A V U W : Type} {G : Graph Q E}
  {M : World S A V} {N : World U A W} {s : S} {u : U}
  {P : Labels E A V} {out : E → W} {row : Q → S} {other : Q → U}

def link (P : Labels E A V) (out : E → W) : Labels E A (V × W) :=
  ⟨P.op,fun e => (P.emit e,out e)⟩

def rows (row : Q → S) (other : Q → U) (q : Q) := (row q,other q)

theorem pairModel (l : Model M s G P row) (r : Model N u G ⟨P.op,out⟩ other) :
    Model (product M N) (s,u) G (link P out) (rows row other) := by
  refine ⟨pairedSame.mpr ⟨l.start,r.start⟩,?_⟩
  intro p e q a b
  have i := l.move a b
  have j := r.move a b
  exact ⟨Prod.ext i.1 j.1,pairedSame.mpr ⟨i.2,j.2⟩⟩

theorem goodPair {b : A} {v : V} {w : W} {q : Q} :
    Good (product M N) G (link P out) (rows row other) b (v,w) q ↔
    Good M G P row b v q ∧ Good N G ⟨P.op,out⟩ other b w q := by
  constructor
  · intro h
    refine ⟨⟨congrArg Prod.fst h.1,?_⟩,⟨congrArg Prod.snd h.1,?_⟩⟩
    · intro e r a
      have k := h.2 e r a
      exact ⟨congrArg Prod.fst k.1,(pairedSame.mp k.2).1⟩
    · intro e r a
      have k := h.2 e r a
      exact ⟨congrArg Prod.snd k.1,(pairedSame.mp k.2).2⟩
  rintro ⟨h,k⟩
  refine ⟨Prod.ext h.1 k.1,?_⟩
  intro e r a
  have i := h.2 e r a
  have j := k.2 e r a
  exact ⟨Prod.ext i.1 j.1,pairedSame.mpr ⟨i.2,j.2⟩⟩

theorem gatePair {b : A} {v : V} {w : W} {q : Q} {seen : Q → Bag T} :
    gate G (Good (product M N) G (link P out) (rows row other) b (v,w)) seen q ↔
    gate G (Good M G P row b v) seen q ∧ gate G (Good N G ⟨P.op,out⟩ other b w) seen q := by
  unfold gate
  rw [blocksDefects,blocksDefects,blocksDefects]
  exact ⟨fun h => ⟨fun a l p => (goodPair.mp (h a l p)).1,
    fun a l p => (goodPair.mp (h a l p)).2⟩,
    fun h a l p => goodPair.mpr ⟨h.1 a l p,h.2 a l p⟩⟩

end Koto.Facet
