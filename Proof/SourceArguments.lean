import Proof.SourceFunctionSoundness
import Proof.SourceSoundness

/-! Elaboration into the existing administrative runner. The pure
    evaluator uses ordinary inputs. Its projections must supply values
    at the source types before the call shapes can be erased. -/
namespace Koto.SourceType
open RecursiveFunctions (Term Value Step)
open Kernel (Interface Arguments Assign Port Atom)
open SourceEntry (Body Derive Contract Definitions Wrapper surround)
open RecursiveFunctions.Usage.Mode

inductive Actual (rows : Rows) (Ξ : Context) (δ : Facts) (Γ : Kernel.Context V) :
    Arguments V → List Ty → Prop where
  | nil : Actual rows Ξ δ Γ .nil []
  | cons : Kernel.Has Γ a A → Forms rows Ξ t (.value unrestricted) →
      (∀ x, A x → ∃ w : Expr, w.raw = f x ∧ Val w ∧ Has rows Ξ δ [] w t) →
      Actual rows Ξ δ Γ xs Δ → Actual rows Ξ δ Γ (.cons a f xs) (t::Δ)

variable {V : Type} {rows : Rows} {Ξ : Context} {δ : Facts} {Γ Ψ : Kernel.Context V}
  {Δ : List Ty} {e z : Expr} {t : Ty} {xs : Arguments V} {I : Interface V}

theorem Actual.fits (h : Actual rows Ξ δ Γ xs Δ) :
    Arguments.Fits Γ xs (Δ.map Ty.shape) := by
  induction h with
  | nil => exact .nil
  | cons atom _ val _ ih =>
    refine .cons atom ?_ ih
    intro x hx
    obtain ⟨w,eq,v,d⟩ := val x hx
    rw [← eq]; exact ⟨v,d.typed⟩

theorem Actual.sub (h : Actual rows Ξ δ Γ xs Δ) (env : Assign Γ Ψ σ) :
    Actual rows Ξ δ Ψ (xs.sub σ) Δ := by
  induction h with
  | nil => exact .nil
  | cons atom form val _ ih => exact .cons (atom.sub env) form val ih

theorem Actual.ordinary (h : Actual rows Ξ δ Γ xs Δ) :
    ∀ i, ¬ Owner rows Ξ Δ i := by
  induction h with
  | nil => rintro i ⟨_,_,hit,_⟩; simp at hit
  | cons atom arg val rest ih =>
    rintro (_ | i) ⟨t,u,hit,formed,neq⟩
    · cases Option.some.inj hit
      cases formed.unique arg
      exact neq rfl
    · exact ih i ⟨t,u,hit,formed,neq⟩

theorem Actual.read (h : Actual rows Ξ δ [] xs Δ) :
    ∃ s, xs.read = some (Expr.raw ∘ s) ∧ (∀ i, Val (s i)) ∧ Values rows Ξ δ Δ [] s := by
  induction h with
  | nil => exact ⟨Expr.var,rfl,fun _ => .var,Values.id _⟩
  | cons atom _ val _ ih =>
    obtain ⟨x,read,ok⟩ := atom.closed
    obtain ⟨s,r,vs,env⟩ := ih
    obtain ⟨w,eq,v,d⟩ := val x ok
    exact ⟨_,by simp only [Arguments.read,read,r,Option.bind_some,Option.map_some,Expr.raw_push,eq],
      push_values v vs,env.cons d⟩

theorem Actual.close (h : Actual rows Ξ δ [] xs Δ) (d : Has rows Ξ δ Δ e t) :
    ∃ z : Expr, xs.close e.raw = some z.raw ∧ Has rows Ξ δ [] z t := by
  obtain ⟨σ,read,v,env⟩ := h.read
  cases h with
  | nil => exact ⟨_,rfl,d⟩
  | cons => exact ⟨_,by simp only [Arguments.close,read,Option.map_some,Expr.raw_sub],d.values v env⟩

theorem Actual.elaborate (h : Actual rows Ξ δ Γ xs Δ) (d : Has rows Ξ δ Δ e t) :
    Derive I Γ s (.eval e.raw xs t.shape) ⟨SourceEntry.empty,I.eval t.shape,s⟩ :=
  .eval d.typed h.fits

/-- A step in the actual administrative semantics has a source-typed
    residual or delivers an unrestricted source value to the host. -/
theorem Actual.contract (h : Actual rows Ξ δ [] xs Δ) (d : Has rows Ξ δ Δ e t)
    (I : Interface V) (D : Definitions V) :
    ∃ z : Expr, xs.close e.raw = some z.raw ∧ Has rows Ξ δ [] z t ∧
      (∃ q, Contract I D (.eval e.raw xs t.shape) q) ∧
      ∀ q, Contract I D (.eval e.raw xs t.shape) q ↔
        (∃ w, Reduces z w ∧ Has rows Ξ δ [] w t ∧ q = .eval w.raw .nil t.shape) ∨
        (Val z ∧ Forms rows Ξ t (.value unrestricted) ∧
          q = .pure (.lit (D.pureValue z.raw)) (I.eval t.shape)) := by
  obtain ⟨z,read,typed⟩ := h.close d
  refine ⟨z,read,typed,?_,?_⟩
  · rcases typed.progress with val | ⟨w,step⟩
    · exact ⟨_,.result read val⟩
    · exact ⟨_,.eval read step.lower⟩
  · intro q
    constructor
    · intro k
      cases k with
      | eval r step =>
        cases Option.some.inj (r.symm.trans read)
        obtain ⟨w,s,rfl⟩ := z.reflect step
        exact Or.inl ⟨_,s,(typed.step s).1,rfl⟩
      | result r val =>
        cases Option.some.inj (r.symm.trans read)
        exact Or.inr ⟨val,typed.no_fabrication .nil val,rfl⟩
    · rintro (⟨w,step,_,rfl⟩ | ⟨val,_,rfl⟩)
      · exact .eval read step.lower
      · exact .result read val

end Koto.SourceType
