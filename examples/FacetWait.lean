import FacetInsert

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

abbrev Bag (T : Type) := T → Prop

variable {T I : Type}

def part (x y : Bag T) := ∀ t, x t → y t
def add (x y : Bag T) : Bag T := fun t => x t ∨ y t
def empty : Bag T := fun _ => False
def one (t : T) : Bag T := fun i => i = t
def hit (f x : Bag T) := ∃ t, f t ∧ x t
def wins (F : I → Bag T) (x : Bag T) := ∀ i, hit (F i) x

theorem hitMore {f x y : Bag T} (h : part x y) (p : hit f x) : hit f y := by
  obtain ⟨t,j,k⟩ := p
  exact ⟨t,j,h _ k⟩

theorem hitAdd {f x y : Bag T} : hit f (add x y) ↔ hit f x ∨ hit f y := by
  constructor
  · rintro ⟨t,j,k|k⟩
    · exact .inl ⟨t,j,k⟩
    · exact .inr ⟨t,j,k⟩
  rintro (⟨t,j,k⟩|⟨t,j,k⟩)
  · exact ⟨t,j,.inl k⟩
  · exact ⟨t,j,.inr k⟩

variable {M : World S A V} {a b : A} {G : Graph Q E} {s : S}
  {row : Q → S} {p q r : Q} {u w : List E} {e : E}

variable {P : Labels E A V} {v : V} {g : Q → Prop}

def stable (G : Graph Q E) (good : Q → Prop) (q : Q) :=
  ∀ r, Later G q r → good r

theorem always (good : Q → Prop) : Persistent G (stable G good) := by
  intro q e r _ a p i z
  obtain ⟨w,y⟩ := z
  exact p i ⟨[e]++w,(Walk.nil.step a).chain y⟩

theorem future (a : Persistent G g) (l : Live G q) (t : g q) (d : Later G q r) : g r := by
  obtain ⟨_,x⟩ := d
  induction x with
  | nil => exact t
  | step x h ih => exact a (l.later ⟨_,x⟩) h ih

theorem widest (m : Model M s G P row) (a : Persistent G g) :
    Contract M s (insert G g) (attach P b v) ↔
    ∀ q, Live G q → g q → stable G (Good M G P row b v) q := by
  rw [insertion m a]
  exact ⟨fun h _ l t _ f => h _ (l.later f) (future a l t f),
    fun h _ l t => h _ l t _ ⟨[],.nil⟩⟩

def Grows (G : Graph Q E) (seen : Q → Bag T) :=
  ∀ {q e r}, Live G q → G.arc q e r → part (seen q) (seen r)

def waitFor (seen : Q → Bag T) (x : Bag T) (q : Q) := part x (seen q)

variable {seen : Q → Bag T} {x : Bag T}
theorem growsWait (h : Grows G seen) (x : Bag T) : Persistent G (waitFor seen x) :=
  fun l a p i k => h l a i (p _ k)

abbrev Defect (G : Graph Q E) (good : Q → Prop) := {q // Live G q ∧ ¬ good q}

def missing (G : Graph Q E) (good : Q → Prop) (seen : Q → Bag T) :
    Defect G good → Bag T := fun i t => ¬ seen i.val t

/-- All fixed bundles which force the one-step checks. -/
theorem blocksDefects {good : Q → Prop} :
    wins (missing G good seen) x ↔ ∀ q, Live G q → waitFor seen x q → good q := by
  classical
  constructor
  · intro h q l p
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,u,v⟩ := h ⟨q,l,bad⟩
    exact u (p _ v)
  intro h i
  apply Classical.byContradiction
  intro bad
  exact i.property.2 (h _ i.property.1 (fun t k =>
    Classical.byContradiction (fun u => bad ⟨t,u,k⟩)))

theorem exactWait (m : Model M s G P row) (h : Grows G seen) :
    Contract M s (insert G (waitFor seen x)) (attach P b v) ↔
      wins (missing G (Good M G P row b v) seen) x :=
  (insertion m (growsWait h x)).trans blocksDefects.symm

def gate (G : Graph Q E) (good : Q → Prop) (seen : Q → Bag T) :=
  fun q => wins (missing G good seen) (seen q)

theorem growsGate {good : Q → Prop} (h : Grows G seen) :
    Persistent G (gate G good seen) :=
  fun l e a i => hitMore (h l e) (a i)

/-- Pulling all safe bundles back to the actual observation realizes
the greatest upward policy that can use only this vocabulary. -/
theorem inference (m : Model M s G P row) (h : Grows G seen)
    {permit : Bag T → Prop} (up : ∀ x y, part x y → permit x → permit y) :
    Contract M s (insert G (fun q => permit (seen q))) (attach P b v) ↔
      ∀ q, Live G q → permit (seen q) → gate G (Good M G P row b v) seen q := by
  have a : Persistent G (fun q => permit (seen q)) := fun l e => up _ _ (h l e)
  rw [insertion m a]
  constructor
  · intro t q _ u
    exact blocksDefects.mpr (fun i l k => t _ l (up _ _ k u))
  intro t q l u
  exact blocksDefects.mp (t _ l u) _ l (fun _ p => p)

theorem certified (m : Model M s G P row) (h : Grows G seen) (b : A) (v : V) :
    Model M s (insert G (gate G (Good M G P row b v) seen)) (attach P b v)
      (lifted M row b) :=
  promote m (growsGate h) (fun _ l t => blocksDefects.mp t _ l (fun _ p => p))

end Koto.Facet
