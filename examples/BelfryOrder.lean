import BelfryLanguage
import BraidGraph

namespace Koto.Belfry
open Braid
variable {E F : Type}

/-- Event y may fire only after the events in prior y. A request
names a finite positive and negative observation of a consistent cut. -/
structure Window (E : Type) where
  seen : List E
  future : List E

def Ideal (prior : E → List E) (d : E → Prop) :=
  ∀ y, d y → ∀ x ∈ prior y, d x

def Window.atCut (w : Window E) (prior : E → List E) (d : E → Prop) :=
  Ideal prior d ∧ (∀ i ∈ w.seen, d i) ∧ ∀ j ∈ w.future, ¬d j

theorem inherited {prior : E → List E} {d : E → Prop} (u : Ideal prior d)
    {i j : E} (h : Arrives prior i j) (e : d i) : d j := by
  induction h with
  | start => exact e
  | more _ k ih => exact u _ ih _ k

theorem possible (w : Window E) (prior : E → List E) :
    (∃ d, w.atCut prior d) ↔
      ∀ i ∈ w.seen, ∀ j ∈ w.future, ¬Arrives prior i j := by
  constructor
  · rintro ⟨_,u,h,k⟩ i a j b p
    exact k j b (inherited u p (h i a))
  intro h
  refine ⟨fun x => ∃ i ∈ w.seen, Arrives prior i x,?_,
    fun i a => ⟨i,a,.start⟩,?_⟩
  · rintro y ⟨i,a,p⟩ x u
    exact ⟨i,a,.more p u⟩
  rintro j b ⟨i,a,p⟩
  exact h i a j b p

def enabled [DecidableEq E] (ce : Cover E) (prior : E → List E) (w : Window E) :=
  w.seen.all fun i => w.future.all fun j => decide (j ∉ search ce prior i)

theorem decideCut [DecidableEq E] (ce : Cover E) (prior : E → List E) (w : Window E) :
    enabled ce prior w = true ↔ ∃ d, w.atCut prior d := by
  simp only [possible,enabled,List.all_eq_true,decide_eq_true_eq,searched]

/-- Expand a cut into its actual violations when the proposed orders
are optional. A single policy must work across all allowed cuts. -/
structure Orders (F E : Type) where
  base : E → List E
  need : F → E → List E

namespace Orders
variable (o : Orders F E)

def permitted (p : Policy F) (d : E → Prop) :=
  Ideal o.base d ∧ ∀ a, p a → Ideal (o.need a) d

noncomputable def violations (cf : Cover F) (d : E → Prop) : List F := by
  classical
  exact cf.items.filter fun a => decide (¬Ideal (o.need a) d)

theorem incidence (cf : Cover F) (d : E → Prop) (p : Policy F) :
    o.permitted p d ↔ Ideal o.base d ∧ misses p (o.violations cf d) := by
  classical
  simp only [permitted,misses,violations,List.mem_filter,cf.full,true_and,decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun h a n u => n (h a u),
    fun h a u => Classical.byContradiction (fun n => h a n u)⟩

def compile (as : List F) (y : E) :=
  o.base y ++ as.flatMap (fun a => o.need a y)

theorem ordered (as : List F) (d : E → Prop) :
    Ideal (o.compile as) d ↔ o.permitted (· ∈ as) d := by
  constructor
  · intro h
    exact ⟨fun y u x v => h y u x (List.mem_append_left _ v),
      fun a i y u x v => h y u x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,i,v⟩))⟩
  rintro ⟨h,k⟩ y u x v
  rcases List.mem_append.mp v with m | m
  · exact h _ u _ m
  obtain ⟨a,i,v⟩ := List.mem_flatMap.mp m
  exact k a i _ u _ v

/-- Exclusively forward optional prerequisites cannot manufacture
an order cycle. Every incomplete cut has some enabled event. -/
theorem progress (prior : E → List E) (rank : E → Nat)
    (h : ∀ y x, x ∈ prior y → rank x < rank y)
    (d : E → Prop) (e : E) (u : ¬d e) :
    ∃ i, ¬d i ∧ ∀ j ∈ prior i, d j := by
  classical
  suffices ∀ n y, rank y < n → ¬d y → ∃ i, ¬d i ∧ ∀ j ∈ prior i, d j from
    this _ e (Nat.lt_succ_self _) u
  intro n
  induction n with
  | zero => intro y t; omega
  | succ n ih =>
    intro y t v
    by_cases b : ∃ x ∈ prior y, ¬d x
    · obtain ⟨x,m,a⟩ := b
      exact ih x (by have k := h _ _ m; omega) a
    exact ⟨y,v,fun x m => Classical.byContradiction (fun a => b ⟨x,m,a⟩)⟩

end Orders
end Koto.Belfry
