import Proof.SourceSyntax
import Proof.SourceErasure
import Proof.PureRelation

/-! The pure fragment uses the source rules for variables, unit,
    functions, recursive functions, bounded polymorphism and conversion.
    Lambda annotations, family bounds and type applications are explicit.
    The derivation supplies the evidence for each family. Free resources are
    checked separately, once for the whole term. -/
namespace Koto.SourceType
open RecursiveFunctions (Typed)
open RecursiveFunctions.Usage (Mode demand mark)
open RecursiveFunctions.Usage.Mode

def raise (Γ : List Ty) := Γ.map (Ty.rename Nat.succ)
def Parameter (u : Mode) (e : Expr) := u ≠ unrestricted → demand e.raw (mark 0) = .once

inductive Has (rows : Rows) : Context → Facts → List Ty → Expr → Ty → Prop where
  | var : Γ[i]? = some a → Forms rows Ξ a (.value u) → Has rows Ξ δ Γ (.var i) a
  | unit : Has rows Ξ δ Γ .unit (.base .unit)
  | lam : Forms rows Ξ a (.value u) → Parameter u e →
      Has rows Ξ δ (a::Γ) e b → Has rows Ξ δ Γ (.lam a e) (.arrow a b)
  | recFun : Forms rows Ξ a (.value u) → Parameter u e →
      Has rows Ξ δ (a::.arrow a b::Γ) e b → Has rows Ξ δ Γ (.recFun a e) (.arrow a b)
  | app : Has rows Ξ δ Γ f (.arrow a b) → Has rows Ξ δ Γ x a → Has rows Ξ δ Γ (.app f x) b
  | tabs : Val e → Forms rows Ξ (.quant f b) (.value g) →
      (∀ u, Admits rows Ξ f b u → Has rows (push u Ξ) (δ.enter f) (raise Γ) e b) →
      Has rows Ξ δ Γ (.tabs f e) (.quant f b)
  | inst : Has rows Ξ δ Γ e (.quant f b) → Forms rows Ξ a (.value u) →
      Admits rows Ξ f b u → Meets rows Ξ δ a (f.inst a) →
      Has rows Ξ δ Γ (.inst e a) (b.inst a)
  | conv : Has rows Ξ δ Γ e a → Convert rows Ξ a b → Has rows Ξ δ Γ e b

variable {rows : Rows} {Ξ : Context} {Γ : List Ty} {δ ε : Facts} {a b f t : Ty}
  {e : Expr} {u v : Mode}

theorem Forms.arr (p : Forms rows Ξ a (.value u)) (q : Forms rows Ξ b (.value v)) :
    Forms rows Ξ (.arrow a b) (.value unrestricted) := ⟨_,_,p,q,rfl⟩

theorem Forms.split (h : Forms rows Ξ (.arrow a b) (.value u)) :
    ∃ x y, Forms rows Ξ a (.value x) ∧ Forms rows Ξ b (.value y) := by
  obtain ⟨c,d,x,y,e⟩ := h
  cases c <;> cases d <;> try cases e
  exact ⟨_,_,x,y⟩

theorem Has.forms (d : Has rows Ξ δ Γ e t) : ∃ u, Forms rows Ξ t (.value u) := by
  induction d with
  | var _ h | tabs _ h _ => exact ⟨_,h⟩
  | unit => exact ⟨unrestricted,rfl⟩
  | lam h _ _ ih | recFun h _ _ ih => exact ⟨_,h.arr ih.choose_spec⟩
  | app _ _ ih _ =>
    obtain ⟨_,_,_,h⟩ := ih.choose_spec.split
    exact ⟨_,h⟩
  | inst _ arg ok _ ih => exact ⟨_,((admitted ih.choose_spec arg).mp ok).2⟩
  | conv _ h ih => exact ⟨_,h.preserves.mp ih.choose_spec⟩

theorem Has.typed (d : Has rows Ξ δ Γ e t) : Typed (Γ.map Ty.shape) e.raw t.shape := by
  induction d with
  | var hit _ => exact .var (by simp [List.getElem?_map,hit])
  | unit => exact .unit
  | lam _ _ _ ih => exact .lam ih
  | recFun _ _ _ ih => exact .recFun ih
  | app _ _ l r => exact .app l r
  | tabs val ok _ ih =>
    rw [Forms] at ok
    obtain ⟨u,p,q⟩ := ok.1
    apply Typed.tabs val
    simpa only [raise,RecursiveFunctions.shift,List.map_map,Function.comp_def,Ty.shape_rename]
      using ih u ⟨p,_,q⟩
  | inst _ _ _ _ ih => rw [Ty.shape_inst]; exact .inst ih _
  | conv _ h ih => rw [← h.shape]; exact ih

theorem Parameter.types (p : Parameter u e) (σ : Nat → Ty) :
    Parameter u (e.types σ) := by simpa only [Parameter,Expr.raw_types] using p

theorem Has.types {σ : Nat → Ty} (d : Has rows (pull rows σ Ξ) δ Γ e t)
    (env : Supplies rows Ξ δ ε σ) : Has rows Ξ ε (Γ.map (Ty.sub σ)) (e.types σ) (t.sub σ) := by
  generalize eq : pull rows σ Ξ = κ at d
  induction d generalizing Ξ ε σ with
  | var hit ok => subst_vars; exact .var (by simp [List.getElem?_map,hit]) ((forms_sub _).mpr ok)
  | unit => exact .unit
  | lam arg p _ ih => subst_vars; exact .lam ((forms_sub _).mpr arg) (p.types _) (ih env rfl)
  | recFun arg p _ ih => subst_vars; exact .recFun ((forms_sub _).mpr arg) (p.types _) (ih env rfl)
  | app _ _ l r => exact .app (l env eq) (r env eq)
  | tabs val ok _ ih =>
    subst_vars
    refine .tabs (by simpa only [Val,Expr.raw_types] using val) ((forms_sub _).mpr ok) ?_
    intro u adm
    simpa only [raise,List.map_map,Function.comp_def,Ty.lift_shift] using
      ih u ((admits_sub σ).mp adm) (env.lift u _) (pull_up ..)
  | inst _ arg ok sat ih =>
    subst_vars
    rw [Ty.sub_inst]
    refine .inst (ih env rfl) ((forms_sub _).mpr arg) ((admits_sub σ).mpr ok) ?_
    rw [← Ty.sub_inst]; exact sat.sub env
  | conv _ h ih => subst_vars; exact .conv (ih env rfl) (h.sub _)

theorem Has.specialize (d : Has rows (push u Ξ) (δ.enter f) (raise Γ) e b)
    (arg : Forms rows Ξ a (.value u)) (sat : Meets rows Ξ δ a (f.inst a)) :
    Has rows Ξ δ Γ (e.types (Ty.head a)) (b.inst a) := by
  rw [← pull_head arg] at d
  have cancel : Ty.sub (Ty.head a) ∘ Ty.rename Nat.succ = id :=
    funext fun t => Ty.inst_shift t a
  simpa only [raise,List.map_map,cancel,List.map_id_fun,id_eq,Ty.inst] using d.types (.enter sat)

end Koto.SourceType
