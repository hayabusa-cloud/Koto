import MosaicMachine

/-! A fresh-site decoder has no side information. The entire phase
table is a minimum alphabet of continuations, for any request horizon. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

variable {S C : Type} {n : Nat} {f : Move S n} {b : Block S n}
    {domain : List S} {a : Fin n} {q r : S}

def Adequate (b : Block S n) (domain : List S) (send : S → C) :=
  ∀ q, q ∈ domain → ∀ r, r ∈ domain → send q = send r → Agree b q r

theorem decoder (send : S → C) :
    Adequate b domain send ↔ ∃ recv : C → List (Fin n) → List Bool,
      ∀ q, q ∈ domain → ∀ xs, recv (send q) xs = play b q xs := by
  classical
  constructor
  · intro h
    let valid := fun c => ∃ s, s ∈ domain ∧ send s = c
    refine ⟨fun c => if k : valid c then play b (Classical.choose k) else fun _ => [],?_⟩
    intro q m xs
    have k : valid (send q) := ⟨q,m,rfl⟩
    simp only [dite_eq_left k]
    exact h _ (Classical.choose_spec k).1 q m (Classical.choose_spec k).2 xs
  rintro ⟨recv,ok⟩ q m r d e xs
  exact (ok q m xs).symm.trans (by rw [e,ok r d])

variable [BEq S] [LawfulBEq S]

theorem label_iff (m : q ∈ domain) (d : r ∈ domain) :
    (build b domain).label q = (build b domain).label r ↔ Agree b q r := by
  constructor
  · intro h word
    rw [← correct m,← correct d,h]
  intro h
  induction b generalizing q r domain with
  | nil => rfl
  | cons f b ih =>
    let tag := (build b (next f domain)).label
    have rowEq : row f tag q = row f tag r := by
      unfold row
      apply congrArg List.ofFn
      funext i
      have k := split.mp h i
      exact Prod.ext k.1 (ih (advance m) (advance d) k.2)
    simp only [build]
    exact congrArg (fun x => number x (rows domain f tag)) rowEq

theorem labelSound : Adequate b domain (build b domain).label :=
  fun _ a _ d => (label_iff a d).mp

def alphabet [BEq S] (domain : List S) (f : Move S n) (b : Block S n) :=
  rows domain f (build b (next f domain)).label

theorem key_iff (m : q ∈ domain) (d : r ∈ domain) :
    let tag := (build b (next f domain)).label
    row f tag q = row f tag r ↔ Agree (f::b) q r := by
  let tag := (build b (next f domain)).label
  rw [← label_iff m d]
  constructor
  · intro e
    exact congrArg (fun x => number x (rows domain f tag)) e
  intro e
  have h := present (f:=f) m tag
  have k := present (f:=f) d tag
  change number (row f tag q) (rows domain f tag) =
    number (row f tag r) (rows domain f tag) at e
  rw [e,k] at h
  exact (Option.some.inj h).symm

theorem leastAlphabet {send : S → C} {letters : List C}
    (ok : Adequate (f::b) domain send) (codes : ∀ q, q ∈ domain → send q ∈ letters) :
    (alphabet domain f b).length ≤ letters.length := by
  classical
  let tag := (build b (next f domain)).label
  let valid := fun c => ∃ s, s ∈ domain ∧ send s = c
  let back := fun c => if k : valid c then row f tag (Classical.choose k) else []
  have sub : alphabet domain f b ⊆ letters.map back := by
    intro x m
    obtain ⟨s,a,rfl⟩ := List.mem_map.mp (member.mp m)
    refine List.mem_map.mpr ⟨send s,codes s a,?_⟩
    have k : valid (send s) := ⟨s,a,rfl⟩
    dsimp [back]
    rw [dite_eq_left k]
    have c := Classical.choose_spec k
    exact (key_iff c.1 a).mpr (ok _ c.1 _ a c.2)
  simpa only [List.length_map,alphabet,rows] using (distinct _).length_le_of_subset sub

omit [LawfulBEq S] in
theorem labelBound (m : q ∈ domain) :
    (build (f::b) domain).label q < (alphabet domain f b).length := by
  have h := present (f:=f) m (build b (next f domain)).label
  exact List.getElem?_eq_some_iff.mp h |>.choose

theorem noWire :
    Adequate (f::b) domain (fun _ => ()) ↔ (alphabet domain f b).length ≤ 1 := by
  constructor
  · intro h
    exact leastAlphabet (letters:=[()]) h (fun _ _ => List.mem_cons_self)
  intro h q m r d _
  apply (label_iff m d).mp
  have a := labelBound (f:=f) (b:=b) m
  have c := labelBound (f:=f) (b:=b) d
  omega

end Koto.Mosaic
