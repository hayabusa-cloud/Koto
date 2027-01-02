import Proof.SourcePreservation

/-! Safety for arbitrary terms and every finite prefix. The call
    count refers to the recursive function machine. A call can diverge.
    The unit projection cannot supply a closed value at an owned type. -/
namespace Koto.SourceType
open RecursiveFunctions (Term Value Step SourceRun TargetRun erase)
open RecursiveFunctions.Usage (Mode demand mark Demand sealed_empty add_left_clear add_right_clear)
open RecursiveFunctions.Usage.Mode
open RecursiveFunctions.Relation (Environment Computes interp Cost)

variable {Γ : List Ty} {rows : Rows} {Ξ : Context} {δ : Facts}
  {t : Ty} {e z : Expr} {u : Mode}

theorem Has.empty (d : Has rows Ξ δ [] e t) : Checked rows Ξ δ [] e t :=
  ⟨d,by rintro i ⟨a,b,h,_⟩; simp at h⟩

theorem Has.progress (d : Has rows Ξ δ [] e t) : Val e ∨ ∃ z, Reduces e z := by
  rcases RecursiveFunctions.progress d.typed with val | ⟨_,step⟩
  · exact .inl val
  · obtain ⟨_,s,_⟩ := e.reflect step
    exact .inr ⟨_,s⟩

private theorem unrestricted_result (d : Has rows Ξ δ Γ e t) (v : Val e) (eq : Γ = []) :
    Forms rows Ξ t (.value unrestricted) := by
  induction d with
  | var hit _ => simp [eq] at hit
  | unit => rfl
  | lam arg _ b | recFun arg _ b => exact arg.arr b.forms.choose_spec
  | app | inst => cases v
  | conv _ h ih => exact h.preserves.mp (ih v eq)
  | tabs _ all _ ih =>
    cases v with
    | tabs val =>
      have form := all
      rw [Forms] at form
      obtain ⟨u,p,q⟩ := form.1
      have h := ih u ⟨p,_,q⟩ val (by simp [eq,raise])
      cases q.unique h
      exact all

theorem Has.no_fabrication (d : Has rows Ξ δ [] e t) (run : PathOf n e z) (v : Val z) :
    Forms rows Ξ t (.value unrestricted) :=
  unrestricted_result (d.empty.run run).1.derivation v rfl

theorem erase_demand (e : Term) (ρ : Nat → Demand) (room : demand e ρ ≠ .shared) :
    demand (erase e) ρ = demand e ρ := by
  induction e generalizing ρ with
  | var | unit => rfl
  | app _ _ l r => simp only [erase,demand,l _ (add_left_clear room),r _ (add_right_clear room)]
  | inst _ ih => exact ih _ room
  | lam _ ih | recFun _ ih | tabs _ ih =>
    have zero := sealed_empty room
    have free := ih _ (by rw [zero]; decide)
    simp only [erase,demand,free,zero,Demand.mul_zero]

/-- Related substitutions at every index. This compares the pure
    function projection. Data eliminators require their own relation. -/
theorem Checked.fundamental (d : Checked rows Ξ δ Γ e t) (P : Cost)
    (env : Environment P ρ (Γ.map Ty.shape) n l r) :
    Computes P (interp P t.shape ρ) n (e.raw.sub l) (e.raw.sub r) :=
  RecursiveFunctions.Relation.fundamental P d.derivation.typed env

theorem Checked.exact (d : Checked rows Ξ δ Γ e t) (run : PathOf n e z) :
    Checked rows Ξ δ Γ z t ∧ TargetRun n (erase e.raw) (erase z.raw) ∧
      ∀ i, Owner rows Ξ Γ i → demand (erase z.raw) (mark i) = demand e.raw (mark i) := by
  obtain ⟨typed,same⟩ := d.run run
  exact ⟨typed,((path_iff.mpr ⟨_,run,rfl⟩).erase_exact),fun i owns =>
    (erase_demand z.raw _ (typed.room _ owns)).trans (same i owns)⟩

/-- Every finite target execution is accounted for, even if it stops
    between calls. Produced source residuals still have the full type. -/
theorem Has.sound (d : Has rows Ξ δ [] e t) :
    TargetRun n (erase e.raw) y ↔
    ∃ z, PathOf n e z ∧ erase z.raw = y ∧ Has rows Ξ δ [] z t ∧
      ((Val z ∧ Forms rows Ξ t (.value unrestricted)) ∨ ∃ w, Reduces z w) := by
  constructor
  · intro run
    obtain ⟨_,raw,rfl⟩ := (RecursiveFunctions.cost_exact d.typed).mp run
    obtain ⟨z,steps,rfl⟩ := path_iff.mp raw
    have typed := (d.empty.run steps).1.derivation
    exact ⟨z,steps,rfl,typed,typed.progress.imp_left (fun v => ⟨v,d.no_fabrication steps v⟩)⟩
  · rintro ⟨z,steps,rfl,_⟩
    exact (path_iff.mpr ⟨_,steps,rfl⟩).erase_exact

end Koto.SourceType
