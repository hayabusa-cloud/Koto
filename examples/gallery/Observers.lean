import Proof.DiscoveryPlacement

/-! Independent galleries. The owner may ask for one fixed Boolean
    after receiving every first message. -/
namespace Koto.Gallery.Observers

open Discovery Discovery.Placement
variable {ι : Type} {t : ι → Table} {n : ι → Nat}
  {f : (i : ι) → Nat → Fin (n i)} {answer : (ι → Nat) → Bool}

def InRange (t : ι → Table) (x : ι → Nat) := ∀ i, x i < (t i).keys

def Recovers (t : ι → Table) (f : (i : ι) → Nat → Fin (n i))
    (answer : (ι → Nat) → Bool) :=
  ∀ x y, InRange t x → InRange t y → (∀ i, f i (x i) = f i (y i)) →
    answer x = answer y → ∀ i, x i = y i

private theorem zero (checks : ∀ i, (t i).check = true) (i : ι) : 0 < (t i).keys :=
  List.mem_range.mp (List.mem_filter.mp (Table.counts (checks i)).1).1

variable [DecidableEq ι]

/-- Hold every other report at the empty key. Even a joint answer
    cannot allow collisions at both of the remaining sites. -/
theorem pair (checks : ∀ i, (t i).check = true) (ok : Recovers t f answer)
    {i j : ι} (ne : i ≠ j) : Faithful (t i) (f i) ∨ Faithful (t j) (f j) := by
  let atPair (x y : Nat) (s : ι) := if s = i then x else if s = j then y else 0
  have range (x y) (hx : x < (t i).keys) (hy : y < (t j).keys) :
      InRange t (atPair x y) := by
    intro s
    unfold atPair
    split
    · subst s; exact hx
    split
    · subst s; exact hy
    exact zero checks s
  apply rectangle (tell := fun x y => answer (atPair x y))
  intro x hx y hy u hu v hv e d bit
  have agree := ok _ _ (range x y hx hy) (range u v hu hv) (by
    intro s
    by_cases h : s = i
    · subst s; simpa [atPair] using e
    by_cases k : s = j
    · subst s; simpa [atPair,h] using d
    simp [atPair,h,k]) bit
  exact ⟨by simpa [atPair] using agree i, by simpa [atPair,Ne.symm ne] using agree j⟩

def count (t : ι → Table) (keep i : ι) := width (t i) (i != keep)

/-- For every competitor one choice of the answering site is no larger
    at *any* coordinate. No bound on the number of observers is needed. -/
theorem dominates (checks : ∀ i, (t i).check = true) (ok : Recovers t f answer)
    (old : ∀ i, Respects (t i) (f i)) (start : ι) :
    ∃ keep, ∀ i, count t keep i ≤ n i := by
  have choice : ∃ keep, ∀ i, i ≠ keep → Faithful (t i) (f i) := by
    by_cases some : ∃ j, ¬ Faithful (t j) (f j)
    · obtain ⟨j,h⟩ := some
      exact ⟨j,fun _ ne => (pair checks ok ne).resolve_right h⟩
    exact ⟨start, fun i _ => Classical.byContradiction fun h => some ⟨i,h⟩⟩
  obtain ⟨keep,others⟩ := choice
  refine ⟨keep,fun i => ?_⟩
  by_cases h : i = keep
  · subst i
    let one (x : Nat) (s : ι) := if s = keep then x else 0
    have range x (hx : x < (t keep).keys) : InRange t (one x) := by
      intro s
      by_cases hs : s = keep
      · subst s; simpa [one] using hx
      simpa [one,hs] using zero checks s
    have bound := Pairing.capacity (code := fun x => (f keep x,answer (one x)))
      (List.nodup_range (n := (t keep).keys))
      (show (t keep).isolated.Nodup from List.nodup_range.filter _)
      (by
        simp only [List.mem_range,Prod.mk.injEq]
        intro x hx y hy eq
        have same := ok _ _ (range x hx) (range y hy) (by
          intro s
          by_cases hs : s = keep
          · subst s; simpa [one] using eq.1
          simp [one,hs]) eq.2 keep
        simpa [one] using same)
      (fun _ hx => (List.mem_filter.mp hx).1)
      (fun x hx y hy => old keep x hx y (List.mem_range.mp hy))
    rw [List.length_range] at bound
    obtain ⟨_,_,_⟩ := Table.counts (checks keep)
    simp only [count,width,bne_self_eq_false,Bool.false_eq_true,ite_false]
    omega
  have distinct := List.nodup_range (n := (t i).keys)
  have bound := Pairing.capacity (code := fun x => (f i x,false)) distinct distinct
    (fun x hx y hy eq => others i h x (List.mem_range.mp hx) y (List.mem_range.mp hy)
      (congrArg Prod.fst eq)) (fun _ hx => hx)
    (fun x hx y hy => others i h x (List.mem_range.mp hx) y (List.mem_range.mp hy))
  rw [List.length_range] at bound
  simp [count,width,h]
  omega

/-- Each site can project the original label before receiving anything
    else. The designated site's bit suffices for the entire family. -/
theorem realize (checks : ∀ i, (t i).check = true) (keep : ι)
    {x} (hx : InRange t x) (i : ι) :
    let m := emit (t i) (i != keep) (x i)
    m < count t keep i ∧ original (t i) (i != keep) m = (t i).first (x i) ∧
    restore (t i) (i != keep) m ((t keep).bit (x keep)) = x i := by
  by_cases h : i = keep
  · subst i; exact sender (checks keep) (hx keep) _
  simpa [count,emit,width,original,restore,h] using hx i

abbrev prefer (t : ι → Table) (i j : ι) :=
  (t i).size * (t j).keys ≤ (t j).size * (t i).keys

def choose (t : ι → Table) (start : ι) (xs : List ι) :=
  xs.foldl (fun i j => if prefer t j i then j else i) start

omit [DecidableEq ι] in
theorem least (checks : ∀ i, (t i).check = true) (start : ι) (xs : List ι) :
    ∀ i ∈ start :: xs, prefer t (choose t start xs) i := by
  have trans {i j k} (a : prefer t i j) (b : prefer t j k) : prefer t i k := by
    apply Nat.le_of_mul_le_mul_right _ (zero checks j)
    calc
      _ = (t i).size * (t j).keys * (t k).keys := by ac_rfl
      _ ≤ (t j).size * (t i).keys * (t k).keys := Nat.mul_le_mul_right _ a
      _ = (t j).size * (t k).keys * (t i).keys := by ac_rfl
      _ ≤ (t k).size * (t j).keys * (t i).keys := Nat.mul_le_mul_right _ b
      _ = _ := by ac_rfl
  induction xs generalizing start with
  | nil =>
    intro i h
    cases List.mem_singleton.mp h
    exact Nat.le_refl _
  | cons j xs ih =>
    intro i h
    simp only [choose,List.foldl_cons]
    split
    next hji =>
      rcases List.mem_cons.mp h with rfl|inside
      · exact trans (ih j j (by simp)) hji
      exact ih j i inside
    next hji =>
      rcases List.mem_cons.mp h with rfl|inside
      · exact ih _ _ (by simp)
      rcases List.mem_cons.mp inside with rfl|here
      · exact trans (ih start start (by simp)) (Nat.le_of_not_ge hji)
      exact ih start i (List.mem_cons_of_mem _ here)

def space (widths : ι → Nat) (sites : List ι) := (sites.map widths).prod

theorem scale {sites : List ι} (t : ι → Table) (distinct : sites.Nodup)
    {j : ι} (inside : j ∈ sites) :
    space (count t j) sites * (t j).keys =
      space (fun i => (t i).keys) sites * (t j).size := by
  induction sites with
  | nil => contradiction
  | cons i xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp distinct
    simp only [space,List.map_cons,List.prod_cons] at *
    rcases List.mem_cons.mp inside with rfl|later
    · have same : xs.map (count t j) = xs.map (fun i => (t i).keys) := by
        apply List.map_congr_left
        intro s hs
        have h : s ≠ j := fun eq => out (eq ▸ hs)
        simp [count,width,h]
      rw [same]
      have h : count t j j = (t j).size := by simp [count,width]
      rw [h]
      ac_rfl
    have diff : i ≠ j := fun eq => out (eq.symm ▸ later)
    have h : count t j i = (t i).keys := by simp [count,width,diff]
    rw [h,Nat.mul_assoc,ih rest later,Nat.mul_assoc]

omit [DecidableEq ι] in
private theorem mono {p q : ι → Nat} (le : ∀ i, p i ≤ q i) (xs : List ι) :
    space p xs ≤ space q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [space,List.map_cons,List.prod_cons] at *
    exact Nat.mul_le_mul (le i) ih

/-- One scan using just the local counts minimizes the first alphabet
    over all independent encoders and arbitrary joint Boolean answers. -/
theorem minimum (checks : ∀ i, (t i).check = true) (ok : Recovers t f answer)
    (old : ∀ i, Respects (t i) (f i)) {start : ι} {xs : List ι}
    (distinct : (start :: xs).Nodup) (all : ∀ i, i ∈ start :: xs) :
    space (count t (choose t start xs)) (start :: xs) ≤ space n (start :: xs) := by
  obtain ⟨j,le⟩ := dominates checks ok old start
  let i := choose t start xs
  apply Nat.le_trans _ (mono le _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (zero checks i) (zero checks j))
  let raw := space (fun k => (t k).keys) (start :: xs)
  calc
    _ = raw * ((t i).size * (t j).keys) := by
      rw [← Nat.mul_assoc,scale t distinct (all i),Nat.mul_assoc]
    _ ≤ raw * ((t j).size * (t i).keys) :=
      Nat.mul_le_mul_left _ (least checks start xs j (all j))
    _ = _ := by
      symm
      rw [Nat.mul_comm (t i).keys (t j).keys,← Nat.mul_assoc,scale t distinct (all j),
        Nat.mul_assoc]

#print axioms pair
#print axioms dominates
#print axioms realize
#print axioms least
#print axioms minimum
end Koto.Gallery.Observers
