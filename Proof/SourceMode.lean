import Proof.SourceGuard

/-! The formation result distinguishes value usage from computation and
    family formation. Only names of already checked rows occur here.
    Satisfying a family when applying a term is a separate judgment. -/
namespace Koto.SourceType
open RecursiveFunctions (under)
open RecursiveFunctions.Usage (Mode common common_iff extend)
open RecursiveFunctions.Usage.Mode

inductive Class where
  | value (use : Mode)
  | computation
  | family
  deriving DecidableEq

open Class
abbrev Context := Nat → Option Class
abbrev Rows := Nat → Bool

def join : Mode → Mode → Mode
  | .linear, _ | _, .linear => .linear
  | .affine, _ | _, .affine => .affine
  | _, _ => .unrestricted

def number : Mode → Nat
  | .unrestricted => 0
  | .affine => 1
  | .linear => 2

theorem join_max (a b : Mode) : number (join a b) = max (number a) (number b) := by
  cases a <;> cases b <;> rfl

def Base.sort : Base → Class
  | .resource _ => .value .linear
  | .ambient | .focus | .unbounded => .family
  | _ => .value .unrestricted

def Unary.form : Unary → Class → Option Class
  | .resumed, .value u => some (.value u)
  | .eff, .value _ | .expr, .value _ => some .computation
  | .dispatcher, .value _ | .backend, .value _ => some .family
  | _, .value .unrestricted => some (.value .unrestricted)
  | _, _ => none

def Binary.form (rows : Rows) : Binary → Class → Class → Option Class
  | .prod, .value u, .value v | .sum, .value u, .value v => some (.value (join u v))
  | .arrow, .value _, .value _ => some (.value .unrestricted)
  | .cont, .value _, .value _ => some .computation
  | .effectful d, .value _, .value _ | .effectful d, .value _, .computation =>
      if rows d then some (.value .unrestricted) else none
  | .affine d, .value _, .value _ | .affine d, .value _, .computation =>
      if rows d then some (.value .affine) else none
  | .operation, .value _, .value _ | .handler, .value _, .value _ => some .family
  | .policyFrontier, .value u, .value .unrestricted => some (.value u)
  | .relation, .value .unrestricted, .value _ => some (.value .unrestricted)
  | .suspension _ d, .value .unrestricted, .value _ =>
      if rows d then some (.value .affine) else none
  | .frontier _ d, .value .unrestricted, .value v =>
      if rows d then some (.value (join .affine v)) else none
  | .view, .value .unrestricted, .value v | .indexedView, .value .unrestricted, .value v
  | .checked, .value .unrestricted, .value v | .checkedExpr, .value .unrestricted, .value v
  | .guarded, .value .unrestricted, .value v | .guardedExpr, .value .unrestricted, .value v =>
      some (.value v)
  | _, _, _ => none

def usage : Option Class → Option Mode
  | some (.value u) => some u
  | _ => none

theorem usage_iff : usage k = some u ↔ k = some (.value u) := by
  cases k with
  | none => simp [usage]
  | some c => cases c <;> simp [usage]

def least (f : Mode → Option Class) : Option Class :=
  if f unrestricted = some (value unrestricted) then some (value unrestricted)
  else if f affine = some (value affine) then some (value affine)
  else if f linear = some (value linear) then some (value linear)
  else none

def Fixed (f : Mode → Option Class) (u : Mode) := f u = some (.value u)

theorem least_iff (f : Mode → Option Class) (u : Mode) :
    least f = some (.value u) ↔ Fixed f u ∧ ∀ v, Fixed f v → number u ≤ number v := by
  have casesMode (p : Mode → Prop) : (∀ v, p v) ↔ p unrestricted ∧ p affine ∧ p linear :=
    ⟨fun h => ⟨h _,h _,h _⟩,fun h v => by cases v; exact h.1; exact h.2.1; exact h.2.2⟩
  rw [casesMode]
  cases u <;> simp only [least,Fixed,number] <;> (repeat' split) <;> simp_all

def candidate (F B : Mode → Option Class) (u : Mode) : Option Mode :=
  if F u = some .family then usage (B u) else none

def quantify (F B : Mode → Option Class) := (common (candidate F B)).map value

theorem candidate_iff (F B : Mode → Option Class) (u v : Mode) :
    candidate F B u = some v ↔ F u = some .family ∧ B u = some (.value v) := by
  by_cases h : F u = some .family <;> simp [candidate,h,usage_iff]

theorem quantify_iff (F B : Mode → Option Class) (g : Mode) :
    quantify F B = some (.value g) ↔
      (∃ u, F u = some .family ∧ B u = some (.value g)) ∧
      ∀ u v, F u = some .family → B u = some (.value v) → v = g := by
  have eq : quantify F B = some (.value g) ↔ common (candidate F B) = some g := by
    simp [quantify,Option.map_eq_some_iff]
  simp only [eq,common_iff,candidate_iff,and_imp]

def push (u : Mode) (Ξ : Context) := extend (some (value u)) Ξ

def classify (rows : Rows) : Ty → Context → Option Class
  | .var i, Ξ => Ξ i
  | .base b, _ => some b.sort
  | .one op a, Ξ => (classify rows a Ξ).bind op.form
  | .two op a b, Ξ => do
    let c ← classify rows a Ξ
    let d ← classify rows b Ξ
    op.form rows c d
  | .quant f b, Ξ => quantify (fun u => classify rows f (push u Ξ))
      (fun u => classify rows b (push u Ξ))
  | .mu b, Ξ => if b.guarded then least (fun u => classify rows b (push u Ξ)) else none

def pull (rows : Rows) (σ : Nat → Ty) (Ξ : Context) := fun i => classify rows (σ i) Ξ

theorem rename (rows : Rows) (t : Ty) (r : Nat → Nat) (Ξ : Context) :
    classify rows (t.rename r) Ξ = classify rows t (Ξ ∘ r) := by
  have lift (Ξ : Context) (r : Nat → Nat) (u : Mode) :
      push u Ξ ∘ under r = push u (Ξ ∘ r) := by funext i; cases i <;> rfl
  induction t generalizing r Ξ <;> simp_all only [classify,Ty.rename,Function.comp_apply,guard_rename]

theorem shift (rows : Rows) (t : Ty) (Ξ : Context) (u : Mode) :
    classify rows (t.rename Nat.succ) (push u Ξ) = classify rows t Ξ :=
  rename rows t Nat.succ (push u Ξ)

theorem pull_up (rows : Rows) (σ : Nat → Ty) (Ξ : Context) (u : Mode) :
    pull rows (Ty.up σ) (push u Ξ) = push u (pull rows σ Ξ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact shift rows (σ i) Ξ u

theorem substitution (rows : Rows) (t : Ty) (σ : Nat → Ty) (Ξ : Context) :
    classify rows (t.sub σ) Ξ = classify rows t (pull rows σ Ξ) := by
  induction t generalizing σ Ξ <;> simp_all only [classify,Ty.sub,guard_sub,pull_up]
  rfl

theorem instantiate (t : Ty) (ok : classify rows a Ξ = some (value u)) :
    classify rows (t.inst a) Ξ = classify rows t (push u Ξ) := by
  rw [Ty.inst,substitution]
  congr 1
  funext i
  cases i with
  | zero => exact ok
  | succ => rfl

theorem unfold (ok : classify rows (.mu b) Ξ = some (.value u)) :
    classify rows (b.inst (.mu b)) Ξ = some (.value u) := by
  rw [instantiate b ok]
  rw [classify] at ok
  split at ok
  · exact ((least_iff ..).mp ok).1
  contradiction

end Koto.SourceType
