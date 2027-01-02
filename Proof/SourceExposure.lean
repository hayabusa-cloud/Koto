import Proof.SourceFormation

/-! Looking through a recursive type does not require enumerating its
    unfoldings. Follow only the leading binders, then substitute the
    original types back into the fields of the exposed constructor. -/
namespace Koto.SourceType
open RecursiveFunctions (under)
open RecursiveFunctions.Usage (Mode)

namespace Ty
theorem rename_eq (a : Ty) (r : Nat → Nat) : a.rename r = a.sub (var ∘ r) := by
  rw [← sub_id (a.rename r),sub_rename]

theorem rename_inst (a b : Ty) (r : Nat → Nat) :
    (a.inst b).rename r = (a.rename (under r)).inst (b.rename r) := by
  simp only [inst,rename_sub,sub_rename]
  congr 1; funext i; cases i <;> rfl

theorem lift_shift (a : Ty) (σ : Nat → Ty) :
    (a.rename Nat.succ).sub (up σ) = (a.sub σ).rename Nat.succ := by
  rw [sub_rename,rename_sub]; rfl

def expose : Ty → Ty
  | .mu b => b.expose.inst (.mu b)
  | t => t

theorem expose_rename (a : Ty) (r : Nat → Nat) :
    (a.rename r).expose = a.expose.rename r := by
  induction a generalizing r with
  | mu b ih => simp only [rename,expose,rename_inst,ih]
  | _ => rfl

theorem expose_sub (t : Ty) (σ : Nat → Ty)
    (h : ∀ i, Occurs t .outside i .outside → (σ i).expose = σ i) :
    (t.sub σ).expose = t.expose.sub σ := by
  induction t generalizing σ with
  | var i => exact h _ .var
  | mu b ih =>
    simp only [sub,expose,sub_inst]
    rw [ih]
    intro i oc; cases i with
    | zero => rfl
    | succ i => rw [up,expose_rename,h i (.mu oc)]
  | _ => rfl

theorem expose_unfold {b : Ty} (ok : b.guarded = true) :
    (b.inst (.mu b)).expose = (.mu b : Ty).expose := by
  apply expose_sub
  intro i oc; cases i with
  | zero => cases (guarded_iff _).mp ok _ oc
  | succ => rfl

end Ty

section
variable {rows : Rows} {Ξ : Context} {σ τ : Nat → Ty} {a b c d : Ty} {u : Mode}

theorem pull_head (formedArg : Forms rows Ξ a (.value u)) :
    pull rows (Ty.head a) Ξ = push u Ξ := by
  funext i; cases i with
  | zero => exact (formed ..).mpr formedArg
  | succ => rfl

theorem Convert.weaken (h : Convert rows Ξ a b) (u : Mode) :
    Convert rows (push u Ξ) (a.rename Nat.succ) (b.rename Nat.succ) := by
  rw [Ty.rename_eq,Ty.rename_eq]
  exact Convert.sub _ h

theorem Convert.compat (t : Ty) (eq : ∀ i, Convert rows Ξ (σ i) (τ i)) :
    Convert rows Ξ (t.sub σ) (t.sub τ) := by
  have lift {Ξ : Context} {σ τ : Nat → Ty} (eq : ∀ i, Convert rows Ξ (σ i) (τ i)) (u : Mode) :
      ∀ i, Convert rows (push u Ξ) (Ty.up σ i) (Ty.up τ i)
    | 0 => .refl
    | i+1 => (eq i).weaken u
  induction t generalizing σ τ Ξ with
  | var i => exact eq i
  | base => exact .refl
  | one _ _ ih => exact .one (ih eq)
  | two _ _ _ l r => exact .two (l eq) (r eq)
  | quant _ _ l r => exact .quant (fun u => l (lift eq u)) fun u => r (lift eq u)
  | mu _ ih => exact .mu (by rw [guard_sub,guard_sub]) fun u => ih (lift eq u)

theorem Convert.inst (arg : Forms rows Ξ c (.value u)) (p : Convert rows (push u Ξ) a b)
    (q : Convert rows Ξ c d) : Convert rows Ξ (a.inst c) (b.inst d) := by
  rw [← pull_head arg] at p
  refine (p.sub _).trans (Convert.compat _ ?_)
  intro i; cases i with
  | zero => exact q
  | succ => exact .refl

end

/-- A single outer constructor with convertible fields. -/
inductive Aligned (rows : Rows) (Ξ : Context) : Ty → Ty → Prop where
  | var : Aligned rows Ξ (.var i) (.var i)
  | base : Aligned rows Ξ (.base k) (.base k)
  | one : Convert rows Ξ a b → Aligned rows Ξ (.one op a) (.one op b)
  | two : Convert rows Ξ a b → Convert rows Ξ c d →
      Aligned rows Ξ (.two op a c) (.two op b d)
  | quant : (∀ v, Convert rows (push v Ξ) a b) → (∀ v, Convert rows (push v Ξ) c d) →
      Aligned rows Ξ (.quant a c) (.quant b d)
  | mu : Aligned rows Ξ (.mu a) (.mu b)

variable {rows : Rows} {Ξ : Context} {a b c d : Ty} {u : Mode}

namespace Aligned

theorem refl (a : Ty) : Aligned rows Ξ a a := by
  cases a with
  | var => exact .var
  | base => exact .base
  | one => exact .one .refl
  | two => exact .two .refl .refl
  | quant => exact .quant (fun _ => .refl) fun _ => .refl
  | mu => exact .mu

theorem symm (h : Aligned rows Ξ a b) : Aligned rows Ξ b a := by
  cases h with
  | var => exact .var
  | base => exact .base
  | one l => exact .one l.symm
  | two l r => exact .two l.symm r.symm
  | quant l r => exact .quant (fun v => (l v).symm) fun v => (r v).symm
  | mu => exact .mu

theorem trans (h : Aligned rows Ξ a b) (k : Aligned rows Ξ b c) : Aligned rows Ξ a c := by
  cases h <;> cases k
  · exact .var
  · exact .base
  · exact .one (.trans ‹_› ‹_›)
  · rename_i l r _ _ l' r'
    exact .two (l.trans l') (r.trans r')
  · rename_i l r _ _ l' r'
    exact .quant (fun v => (l v).trans (l' v)) fun v => (r v).trans (r' v)
  · exact .mu

theorem roll (arg : Forms rows Ξ (.mu c) (.value u)) (p : Aligned rows (push u Ξ) a b)
    (q : Convert rows Ξ (.mu c) (.mu d)) :
    Aligned rows Ξ (a.inst (.mu c)) (b.inst (.mu d)) := by
  cases p with
  | @var i => cases i with
    | zero => exact .mu
    | succ => exact .var
  | base => exact .base
  | one l => exact .one (.inst arg l q)
  | two l r => exact .two (.inst arg l q) (.inst arg r q)
  | quant l r =>
    have lifted (v : Mode) {x y : Ty} (h : Convert rows (push v (push u Ξ)) x y) :
        Convert rows (push v Ξ) (x.sub (Ty.up (Ty.head (.mu c)))) (y.sub (Ty.up (Ty.head (.mu d)))) := by
      rw [← pull_head arg,← pull_up] at h
      refine (h.sub _).trans (Convert.compat _ ?_)
      intro i; cases i with
      | zero => exact .refl
      | succ j => cases j with
        | zero => exact q.weaken v
        | succ => exact .refl
    exact .quant (fun v => lifted v (l v)) fun v => lifted v (r v)
  | mu => exact .mu

end Aligned

theorem Convert.expose {kind : Class} (conv : Convert rows Ξ a b) (ok : Forms rows Ξ a kind) :
    Aligned rows Ξ a.expose b.expose := by
  induction conv generalizing kind with
  | refl => exact .refl _
  | symm h ih => exact (ih (h.preserves.mpr ok)).symm
  | trans h _ l r => exact (l ok).trans (r (h.preserves.mp ok))
  | expand d =>
    rw [Forms] at d
    rw [Ty.expose_unfold ((guarded_iff _).mpr d.1)]
    exact .refl _
  | one l => exact .one l
  | two l r => exact .two l r
  | quant l r => exact .quant l r
  | mu eq h ih =>
    cases kind with
    | value u =>
      have opened := ok
      rw [Forms] at opened
      exact .roll ok (ih u opened.2.1) (.mu eq h)
    | _ => simp [Forms] at ok

theorem Convert.arrow (h : Convert rows Ξ (.arrow a b) (.arrow c d))
    (ok : Forms rows Ξ (.arrow a b) (.value u)) :
    Convert rows Ξ a c ∧ Convert rows Ξ b d := by
  cases h.expose ok with
  | two l r => exact ⟨l,r⟩

theorem Convert.poly (h : Convert rows Ξ (.quant a b) (.quant c d))
    (ok : Forms rows Ξ (.quant a b) (.value u)) :
    (∀ v, Convert rows (push v Ξ) a c) ∧ (∀ v, Convert rows (push v Ξ) b d) := by
  cases h.expose ok with
  | quant l r => exact ⟨l,r⟩

end Koto.SourceType
