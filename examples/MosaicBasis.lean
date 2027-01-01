import PrismPlace

/-! A support denotes its downward closure. A list of supports denotes
the possible upper bounds of a hidden observation. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

abbrev Support (E : Type) := List E
abbrev Basis (E : Type) := List (Support E)

def cone (p : Order E) (x : Support E) : World E :=
  fun i => ∃ j, j ∈ x ∧ p.rel i j

def Holds (x : Support E) (w : World E) := ∀ i, i ∈ x → w i

def Allows (s : Basis E) (w : World E) := ∃ x, x ∈ s ∧ Holds x w

def Covers (p : Order E) (s t : Basis E) :=
  ∀ x, x ∈ s → ∃ y, y ∈ t ∧ Holds y (cone p x)

theorem closed (p : Order E) (x : Support E) : p.Cut (cone p x) := by
  rintro i j r ⟨k,m,d⟩
  exact ⟨k,m,p.trans r d⟩

theorem generates (p : Order E) (x : Support E) : Holds x (cone p x) :=
  fun i m => ⟨i,m,p.refl i⟩

theorem Holds.more (a : Holds x u) (b : u ⊑ₚ v) : Holds x v :=
  fun i m => b i (a i m)

theorem Holds.least (a : Holds x u) (c : p.Cut u) : cone p x ⊑ₚ u := by
  rintro i ⟨j,m,d⟩
  exact c d (a j m)

theorem together : Holds (x ++ y) w ↔ Holds x w ∧ Holds y w := by
  simp only [Holds,List.mem_append]
  exact ⟨fun a => ⟨fun i h => a i (.inl h),fun i h => a i (.inr h)⟩,
    fun ⟨a,b⟩ i h => h.elim (a i) (b i)⟩

theorem Allows.more (a : Allows s u) (b : u ⊑ₚ v) : Allows s v := by
  obtain ⟨x,m,k⟩ := a
  exact ⟨x,m,k.more b⟩

theorem cover : Covers p s t ↔ ∀ w, p.Cut w → Allows s w → Allows t w := by
  constructor
  · rintro a w c ⟨x,m,b⟩
    exact Allows.more (a _ m) (b.least c)
  intro f x m
  exact f _ (closed p x) ⟨x,m,generates p x⟩

theorem singleton : Holds y (cone p x) ↔ cone p y ⊑ₚ cone p x :=
  ⟨fun b => b.least (closed ..),fun b => (generates p y).more b⟩

def Subsumes (p : Order E) (x y : Support E) := Holds x (cone p y)

theorem Subsumes.refl (p : Order E) (x : Support E) : Subsumes p x x := generates p x

theorem Subsumes.trans (a : Subsumes p x y) (b : Subsumes p y z) : Subsumes p x z :=
  Holds.more a (singleton.mp b)

variable [DecidableRel p.rel]

def contains (p : Order E) [DecidableRel p.rel] (x : Support E) (i : E) :=
  x.any fun j => decide (p.rel i j)

def subsumes (p : Order E) [DecidableRel p.rel] (x y : Support E) :=
  x.all (contains p y)

theorem contains_iff : contains p x i = true ↔ cone p x i := by
  simp [contains,cone]

theorem subsumes_iff : subsumes p x y = true ↔ Subsumes p x y := by
  simp [subsumes,Subsumes,Holds,contains_iff]

def insert (p : Order E) [DecidableRel p.rel] (x : Support E) (s : Basis E) : Basis E :=
  if s.any (fun y => subsumes p y x) then s
  else x :: s.filter (fun y => !(subsumes p x y))

def reduce (p : Order E) [DecidableRel p.rel] : Basis E → Basis E
  | [] => []
  | a::b => insert p a (reduce p b)

omit [DecidableRel p.rel] in
theorem allows_cons : Allows (x::s) w ↔ Holds x w ∨ Allows s w := by
  simp [Allows,or_and_right,exists_or]

theorem insert_iff (c : p.Cut w) : Allows (insert p x s) w ↔ Allows (x::s) w := by
  rw [insert,allows_cons]
  split
  next e =>
    obtain ⟨y,m,k⟩ := List.any_eq_true.mp e
    exact ⟨Or.inr,fun a => a.elim (fun b =>
      ⟨y,m,Holds.more (subsumes_iff.mp k) (b.least c)⟩) id⟩
  rw [allows_cons]
  constructor
  · rintro (b|⟨y,m,k⟩)
    · exact .inl b
    exact .inr ⟨y,(List.mem_filter.mp m).1,k⟩
  rintro (b|⟨y,m,k⟩)
  · exact .inl b
  cases e : subsumes p x y with
  | false => exact .inr ⟨y,List.mem_filter.mpr ⟨m,by simp [e]⟩,k⟩
  | true => exact .inl (Holds.more (subsumes_iff.mp e) (k.least c))

theorem reduce_iff (c : p.Cut w) : Allows (reduce p s) w ↔ Allows s w := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [reduce,insert_iff c]
    rw [allows_cons,allows_cons,ih]

end Koto.Mosaic
