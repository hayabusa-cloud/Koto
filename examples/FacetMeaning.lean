import FacetSites

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {U T R K : Type} {I H : U → Type}
  {tag : (i : U) → Bag T → Bag (I i)}

def Deploys (tag : (i : U) → Bag T → Bag (I i)) (view : (U → Bag T) → V)
    (H : U → Type) :=
  ∃ extra : (i : U) → Bag T → Bag (H i),
    (∀ i, Merges (extra i)) ∧ Joint (fun i => augmented (tag i) (extra i)) view

variable [DecidableEq U]

theorem distribute (sites : Cover U) (m : ∀ i, Merges (tag i)) (view : (U → Bag T) → V) :
    Deploys tag view H ↔ ∀ i, Coloring (tag i) (localView view i) (H i) := by
  constructor
  · rintro ⟨extra,j,k⟩ i
    exact (chromatic (m i)).mp ⟨extra i,j i,(locality sites).mp k i⟩
  intro c
  have localCodes := fun i => (chromatic (m i)).mpr (c i)
  refine ⟨fun i => Classical.choose (localCodes i),?_,(locality sites).mpr ?_⟩
  · exact fun i => (Classical.choose_spec (localCodes i)).1
  exact fun i => (Classical.choose_spec (localCodes i)).2

variable {M : World S A V} {G : Graph Q E} {s : S} {row : Q → S}
  {P : Labels E A V} {seen : Q → Bag R}

def requests (M : World S A V) (s : S) (G : Graph Q E) (P : Labels E A V)
    (seen : Q → Bag R) (realize : (U → Bag T) → Bag R) (op : K → A) (answer : K → V)
    (packets : U → Bag T) (k : K) (later : Bag R) :=
  Contract M s (insert G (waitFor seen (add (realize packets) later)))
    (attach P (op k) (answer k))

def tests (M : World S A V) (G : Graph Q E) (P : Labels E A V)
    (row : Q → S) (seen : Q → Bag R) (realize : (U → Bag T) → Bag R)
    (op : K → A) (answer : K → V) (packets : U → Bag T) (k : K) (later : Bag R) :=
  wins (missing G (Good M G P row (op k) (answer k)) seen) (add (realize packets) later)

/-- Each site sees its own batch and gets its own budget. One
decoder must work for all clients, candidates and future receipts.
The graph on the right needs only local edge checks in the old world. -/
theorem architecture (sites : Cover U) (m : ∀ i, Merges (tag i))
    (a : Model M s G P row) (g : Grows G seen)
    (realize : (U → Bag T) → Bag R) (op : K → A) (answer : K → V) :
    Deploys tag (requests M s G P seen realize op answer) H ↔
      ∀ i, Coloring (tag i)
        (localView (tests M G P row seen realize op answer) i) (H i) := by
  have e : requests M s G P seen realize op answer =
      tests M G P row seen realize op answer := by
    funext packets k later
    exact propext (exactWait a g)
  rw [e]
  exact distribute sites m _

end Koto.Facet
