import Proof.SourceFunctionSoundness

/-! Relational substitution with the actual instantiations on both
    sides. The observation is the pure function relation, indexed by
    remaining calls. The returned values retain their source types. -/
namespace Koto.SourceType
open RecursiveFunctions (Term)
open RecursiveFunctions.Usage (mark demand Mode)
open RecursiveFunctions.Relation (Candidate Cost Environment Related interp)

structure Closing (rows : Rows) (Ξ : Context) (δ : Facts) (Γ : List Ty) where
  context : Context
  facts : Facts
  args : Nat → Ty
  values : Nat → Expr
  kinds : pull rows args context = Ξ
  bounds : Supplies rows context δ facts args
  pure : ∀ i, Val (values i)
  fits : Values rows context facts (Γ.map (Ty.sub args)) [] values

variable {rows : Rows} {Ξ : Context} {δ ε : Facts} {Γ : List Ty} {e : Expr}
  {a t : Ty} {σ : Nat → Ty} {P : Cost} {ρ : Nat → Candidate}

private theorem no_step (h : Val e) (s : Reduces e z) : False := h.no_step s.lower

theorem Reduces.deterministic (h : Reduces e x) (k : Reduces e y) : x = y := by
  have lam (a : Ty) (b : Expr) : Val (.lam a b) := .lam
  have recFun (a : Ty) (b : Expr) : Val (.recFun a b) := .recFun
  have tabs (f : Ty) (b : Expr) (v : Val b) : Val (.tabs f b) := .tabs v
  induction h generalizing y <;> cases k <;>
    first | rfl | solve_by_elim [False.elim,no_step,lam,recFun,tabs]
          | congr 1 <;> solve_by_elim

theorem Reduces.counted (step : Reduces e z) : ∃ n, PathOf n e z := by
  obtain ⟨c,m⟩ := step.lower.label
  exact ⟨_,.cons step m .nil⟩

theorem owner_sub : Owner rows Ξ (Γ.map (Ty.sub σ)) i ↔ Owner rows (pull rows σ Ξ) Γ i := by
  simp only [Owner,List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,u,⟨t,look,rfl⟩,form,need⟩
    exact ⟨t,u,look,(forms_sub σ).mp form,need⟩
  · rintro ⟨t,u,look,form,need⟩
    exact ⟨_,u,⟨t,look,rfl⟩,(forms_sub σ).mpr form,need⟩

theorem Checked.types (d : Checked rows (pull rows σ Ξ) δ Γ e t)
    (facts : Supplies rows Ξ δ ε σ) :
    Checked rows Ξ ε (Γ.map (Ty.sub σ)) (e.types σ) (t.sub σ) := by
  refine ⟨d.derivation.types facts,?_⟩
  intro i own
  rw [Expr.raw_types]
  exact d.room i (owner_sub.mp own)

def Closing.apply (c : Closing rows Ξ δ Γ) (e : Expr) := (e.types c.args).sub c.values

theorem Closing.typed (c : Closing rows Ξ δ Γ) (d : Checked rows Ξ δ Γ e t) :
    Checked rows c.context c.facts [] (c.apply e) (t.sub c.args) := by
  have checked : Checked rows (pull rows c.args c.context) δ Γ e t := by rw [c.kinds]; exact d
  exact ((checked.types c.bounds).derivation.values c.pure c.fits).empty

theorem Closing.raw (c : Closing rows Ξ δ Γ) (e : Expr) :
    (c.apply e).raw = e.raw.sub (Expr.raw ∘ c.values) := by
  rw [apply,Expr.raw_sub,Expr.raw_types]

def Coupled (P : Cost) (ρ : Nat → Candidate) (n : Nat) (l r : Closing rows Ξ δ Γ) :=
  ∀ (i : Nat) (t : Ty), Γ[i]? = some t → Related (interp P t.shape ρ) n (l.values i).raw (r.values i).raw

theorem environment {l r : Closing rows Ξ δ Γ} (h : Coupled P ρ n l r) :
    Environment P ρ (Γ.map Ty.shape) n (Expr.raw ∘ l.values) (Expr.raw ∘ r.values) := by
  refine ⟨l.pure,r.pure,?_⟩
  intro i a hit
  rw [List.getElem?_map,Option.map_eq_some_iff] at hit
  obtain ⟨t,p,rfl⟩ := hit
  exact h i t p

/-- The right-hand execution and its call count are conclusions.
    No result or termination assumption is needed on that side. -/
theorem Checked.related (d : Checked rows Ξ δ Γ e t) {l r : Closing rows Ξ δ Γ}
    (env : Coupled P ρ n l r) (le : k ≤ n) (steps : PathOf k (l.apply e) v) (val : Val v) :
    Checked rows l.context l.facts [] v (t.sub l.args) ∧
      ∃ j w, PathOf j (r.apply e) w ∧ Val w ∧ Checked rows r.context r.facts [] w (t.sub r.args) ∧
        P.accepts k j ∧ Related (interp P t.shape ρ) (n-k) v.raw w.raw := by
  have left := path_iff.mpr ⟨_,steps,rfl⟩
  rw [l.raw] at left
  obtain ⟨j,y,run,cost,rel⟩ := d.fundamental P (environment env) le left val
  rw [← r.raw] at run
  obtain ⟨w,path,rfl⟩ := path_iff.mp run
  exact ⟨((l.typed d).run steps).1,j,w,path,rel.right,((r.typed d).run path).1,cost,rel⟩

end Koto.SourceType
