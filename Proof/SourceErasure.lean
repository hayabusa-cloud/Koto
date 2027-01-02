import Proof.SourceFormation

/-! The pure machine observes calls and type instantiations. It never
    eliminates opaque data. Projecting its types retains exactly that
    structure. A recursive occurrence under a suspension is invisible
    to this projection, even when the enclosing type is callable. -/
namespace Koto.SourceType
open RecursiveFunctions (under)
open RecursiveFunctions.Usage.Mode

namespace Ty
abbrev Shape := RecursiveFunctions.Ty

def shape : Ty → Shape
  | .var i => .var i
  | .two op a b => if op = .arrow then .arr a.shape b.shape else .unit
  | .quant _ b => .all b.shape
  | .mu b => b.shape.inst .unit
  | _ => .unit

private theorem rename_unit (b : Shape) (r : Nat → Nat) :
    (b.inst .unit).rename r = (b.rename (under r)).inst .unit := by
  simp only [RecursiveFunctions.Ty.inst,RecursiveFunctions.Ty.rename_sub,
    RecursiveFunctions.Ty.sub_rename]
  congr 1
  funext i; cases i <;> rfl

theorem shape_rename (t : Ty) (r : Nat → Nat) :
    (t.rename r).shape = t.shape.rename r := by
  induction t generalizing r with
  | two op a b l r' =>
    by_cases eq : op = .arrow <;> simp [shape,rename,eq,l,r',RecursiveFunctions.Ty.rename]
  | mu b ih => simp only [rename,shape,ih,rename_unit]
  | quant _ _ _ ih => simp only [rename,shape,ih,RecursiveFunctions.Ty.rename]
  | _ => rfl

theorem shape_sub (t : Ty) (σ : Nat → Ty) :
    (t.sub σ).shape = t.shape.sub (shape ∘ σ) := by
  have lift (σ : Nat → Ty) :
      shape ∘ up σ = RecursiveFunctions.Ty.liftSub (shape ∘ σ) := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact shape_rename _ _
  induction t generalizing σ with
  | two op a b l r =>
    by_cases eq : op = .arrow <;> simp [shape,sub,eq,l,r,RecursiveFunctions.Ty.sub]
  | mu b ih => simp only [sub,shape,ih,lift,RecursiveFunctions.Ty.sub_inst,RecursiveFunctions.Ty.sub]
  | quant _ _ _ ih => simp only [sub,shape,ih,lift,RecursiveFunctions.Ty.sub]
  | _ => rfl

theorem shape_inst (b a : Ty) : (b.inst a).shape = b.shape.inst a.shape := by
  have h : shape ∘ head a = RecursiveFunctions.Ty.head a.shape := by
    funext i; cases i <;> rfl
  rw [inst,shape_sub,h]; rfl

theorem shape_agrees (b : Ty) (σ τ : Nat → Shape) {p : Path} (hp : p ≠ .guarded)
    (eq : ∀ i q, Occurs b p i q → q ≠ .guarded → σ i = τ i) :
    b.shape.sub σ = b.shape.sub τ := by
  induction b generalizing σ τ p with
  | var i => exact eq i _ .var hp
  | two op a b l r =>
    by_cases h : op = .arrow
    · subst op
      simp only [shape,ite_true,RecursiveFunctions.Ty.sub]
      rw [l σ τ (p := .forbidden) (by decide) (fun i q o => eq i q (.left o)),
        r σ τ hp (fun i q o => eq i q (.right o))]
    · simp [shape,h,RecursiveFunctions.Ty.sub]
  | quant f b _ ih =>
    simp only [shape,RecursiveFunctions.Ty.sub]
    apply congrArg RecursiveFunctions.Ty.all
    apply ih _ _ hp
    intro i q occ neq
    cases i with
    | zero => rfl
    | succ i => exact congrArg (RecursiveFunctions.Ty.rename Nat.succ) (eq i q (.body occ) neq)
  | mu b ih =>
    simp only [shape,RecursiveFunctions.Ty.sub_inst]
    apply congrArg (fun t : Shape => t.inst .unit)
    apply ih _ _ hp
    intro i q occ neq
    cases i with
    | zero => rfl
    | succ i => exact congrArg (RecursiveFunctions.Ty.rename Nat.succ) (eq i q (.mu occ) neq)
  | _ => rfl

theorem shape_unfold {b : Ty} (ok : b.guarded = true) :
    (.mu b : Ty).shape = (b.inst (.mu b)).shape := by
  rw [shape_inst]
  apply shape_agrees b _ _ (p := .outside) (by decide)
  intro i q occ neq
  cases i with
  | zero => exact (neq ((guarded_iff b).mp ok _ occ)).elim
  | succ => rfl

end Ty

theorem Convert.shape (conv : Convert rows Ξ a b) : a.shape = b.shape := by
  induction conv with
  | refl | one => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | expand d =>
    rw [Forms] at d
    exact Ty.shape_unfold ((guarded_iff _).mpr d.1)
  | two _ _ l r => simp only [Ty.shape,l,r]
  | quant _ _ _ r | mu _ _ r => simp only [Ty.shape,r unrestricted]

end Koto.SourceType
