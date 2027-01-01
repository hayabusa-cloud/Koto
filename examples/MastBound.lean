import MastRun

/-! Cost in successful directed sends. Any link can have its own price.
The direct specification asks what a receiver can decide given its whole
region. The compiled schedule consults a single report register. -/
namespace Koto.MastBound
open MastCut MastGate MastFold MastLower MastRun

variable {A W : Type} [DecidableEq A] [DecidableEq W] (want : W → Bool)
  (x : A → W) (t : Shape A) (alt : ∀ w : W, ∃ v, w ≠ v)

/-- Endpoint code for a sender and receiver that both see the same
forward report. Include every permitted refinement of that report. -/
def Required (r : Shape A) :=
  ∀ (U : Type) (u : (A → W) → U), Out (ask want r) u → ¬ CanSkip (ask want r) u (u x)

include alt in
omit [DecidableEq A] in
theorem need (r : Shape A) : Required want x r ↔ (key want r x).isSome := by
  rw [Option.isSome_iff_ne_none]
  constructor
  · intro h off
    have ok := (sufficient want r).1
    exact h _ _ ok ((knowledge _ _ (x (host r)) _).mpr ((skip _ _ _ alt _ ok).mpr off))
  intro live _ u ok s
  exact live ((skip _ _ _ alt u ok).mp ((knowledge _ _ (x (host r)) _).mp s))

include alt in
theorem exact (u : Unique t) (i j) (m : (i,j) ∈ edges t) :
    ∃ r, Region t i j r ∧
      ((i,j) ∈ replies (cache want x t) t ↔ Required want x r) := by
  obtain ⟨r,z,_,_,eq⟩ := saved want x t u _ (fun _ _ => rfl) i j m
  refine ⟨r,z,?_⟩
  simp only [replies,List.mem_filter,List.mem_reverse,m,true_and,cache,eq,need want x alt]

def bill (price : A → A → Nat) (es : List (A × A)) :=
  (es.map fun e => price e.1 e.2).sum

variable (up down : A → A → Nat)

def cost := bill up (edges t) + bill down (replies (cache want x t) t)

def full (s : Shape A) (p q : A → A → Nat) := bill p (edges s) + bill q (edges s).reverse

omit [DecidableEq A] in
theorem cheaper (p : A × A → Bool) (l : List (A × A)) :
    bill up (l.filter p) ≤ bill up l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    unfold bill at *
    cases h : p e <;> simp [List.filter,h] <;> omega

theorem upper : cost want x t up down ≤ full t up down :=
  Nat.add_le_add_left (cheaper down _ _) _

theorem attain (u : Unique t) (w : W) (ok : want w) :
    cost want (fun _ => w) t up down = full t up down := by
  unfold cost full replies
  congr 2
  apply List.filter_eq_self.mpr
  rintro ⟨i,j⟩ m
  obtain ⟨r,_,_,_,eq⟩ := saved want (fun _ => w) t u _ (fun _ _ => rfl) i j
    (List.mem_reverse.mp m)
  exact Option.isSome_iff_exists.mpr ⟨w,eq.trans
    ((uniform _ _ _ _).mpr ⟨ok,fun _ _ => rfl⟩)⟩

/-- Eliminate the universal quantifier over the data for placement.
The same constant input witnesses the peak on every legal tree. -/
theorem placement (admit : Shape A → Prop) (good : ∀ s, admit s → Unique s)
    (w : W) (ok : want w) (limit : Nat) :
    (∃ s, admit s ∧ ∀ v, cost want v s up down ≤ limit) ↔
      ∃ s, admit s ∧ full s up down ≤ limit := by
  constructor
  · rintro ⟨s,h,paid⟩
    exact ⟨s,h,(attain want s up down (good s h) w ok) ▸ paid (fun _ => w)⟩
  rintro ⟨s,h,paid⟩
  exact ⟨s,h,fun _ => Nat.le_trans (upper _ _ _ _ _) paid⟩

end Koto.MastBound
