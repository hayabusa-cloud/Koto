import Proof.SourceInversion

/-! Pure reduction preserves the source type, including recursive
    conversion and family membership, and the exact demand on every
    outside affine or linear name. -/
namespace Koto.SourceType
open RecursiveFunctions (Term SourceRun)
open RecursiveFunctions.Usage (Mode Demand mark demand extend sealed_empty add_left_clear
  add_right_clear open_body head_use substitute)
open RecursiveFunctions.Usage.Mode

private theorem raw_var : Expr.raw ∘ Expr.var = Term.var := rfl

def Owner (rows : Rows) (Ξ : Context) (Γ : List Ty) (i : Nat) :=
  ∃ t u, Γ[i]? = some t ∧ Forms rows Ξ t (.value u) ∧ u ≠ unrestricted

def Room (rows : Rows) (Ξ : Context) (Γ : List Ty) (e : Expr) :=
  ∀ i, Owner rows Ξ Γ i → demand e.raw (mark i) ≠ .shared

def Same (rows : Rows) (Ξ : Context) (Γ : List Ty) (e z : Expr) :=
  ∀ i, Owner rows Ξ Γ i → demand e.raw (mark i) ≠ .shared → demand z.raw (mark i) = demand e.raw (mark i)

structure Checked (rows : Rows) (Ξ : Context) (δ : Facts) (Γ : List Ty) (e : Expr) (t : Ty) : Prop where
  derivation : Has rows Ξ δ Γ e t
  room : Room rows Ξ Γ e

variable {Γ : List Ty} {rows : Rows} {Ξ : Context} {δ : Facts}
  {a b t : Ty} {e z x : Expr} {u : Mode} {i : Nat}

private theorem empty_of_sealed (h : Demand.mul .shared w ≠ .shared) :
    Demand.mul .shared w = .absent := by rw [sealed_empty h,Demand.mul_zero]

theorem Has.no_capture (d : Has rows Ξ δ Γ e t) (v : Val e)
    (un : Forms rows Ξ t (.value unrestricted)) (own : Owner rows Ξ Γ i)
    (ok : demand e.raw (mark i) ≠ .shared) : demand e.raw (mark i) = .absent := by
  induction d with
  | @var _ j _ _ _ _ hit arg =>
    by_cases eq : i = j
    · subst j
      obtain ⟨_,_,look,form,neq⟩ := own
      cases Option.some.inj (look.symm.trans hit)
      cases form.unique un
      exact (neq rfl).elim
    · simp [Expr.raw,demand,mark,eq]
  | unit => rfl
  | lam | recFun | tabs => exact empty_of_sealed ok
  | app | inst => cases v
  | conv _ h ih => exact ih v (h.preserves.mpr un) own ok

theorem Parameter.supplied (p : Parameter u e) (arg : Forms rows Ξ a (.value u))
    (d : Has rows Ξ δ Γ x a) (v : Val x) (own : Owner rows Ξ Γ i)
    (ok : demand x.raw (mark i) ≠ .shared) :
    (demand x.raw (mark i)).mul (demand e.raw (mark 0)) = demand x.raw (mark i) := by
  by_cases un : u = unrestricted
  · subst u; simp [d.no_capture v arg own ok]
  · simp [p un]

theorem Has.cut (d : Has rows Ξ δ (a::Γ) e b) (arg : Forms rows Ξ a (.value u))
    (p : Parameter u e) (xarg : Checked rows Ξ δ Γ x a) (v : Val x) :
    Checked rows Ξ δ Γ (e.sub (Expr.push x Expr.var)) b ↔
      ∀ i, Owner rows Ξ Γ i →
        (demand e.raw (extend .absent (mark i))).add (demand x.raw (mark i)) ≠ .shared := by
  have eq (i) (own : Owner rows Ξ Γ i) :
      demand (e.sub (Expr.push x Expr.var)).raw (mark i) =
      (demand e.raw (extend .absent (mark i))).add (demand x.raw (mark i)) := by
    rw [Expr.raw_sub,Expr.raw_push,raw_var,open_body,p.supplied arg xarg.derivation v own (xarg.room i own)]
  constructor
  · intro valid i own; rw [← eq i own]; exact valid.room i own
  · intro h
    refine ⟨d.values (push_values v fun _ => .var) ((Values.id _).cons xarg.derivation),?_⟩
    intro i own; rw [eq i own]; exact h i own

private theorem calls (v f : Term) (ρ : Nat → Demand) :
    (fun i => demand (Term.push v (Term.push f Term.var) i) ρ) =
      extend (demand v ρ) (extend (demand f ρ) ρ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem Has.step (d : Has rows Ξ δ Γ e t) (step : Reduces e z) :
    Has rows Ξ δ Γ z t ∧ Same rows Ξ Γ e z := by
  induction d generalizing z with
  | var | unit | lam | recFun | tabs => cases step
  | conv _ h ih =>
    obtain ⟨d',same⟩ := ih step
    exact ⟨.conv d' h,same⟩
  | app fn x l r =>
    cases step with
    | fn s =>
      obtain ⟨d',same⟩ := l s
      refine ⟨.app d' x,?_⟩
      intro i own clear
      simp only [Expr.raw,demand,same i own (add_left_clear clear)]
    | arg _ s =>
      obtain ⟨d',same⟩ := r s
      refine ⟨.app fn d',?_⟩
      intro i own clear
      simp only [Expr.raw,demand,same i own (add_right_clear clear)]
    | beta v =>
      obtain ⟨d',_,h,p⟩ := fn.beta x v
      refine ⟨d',?_⟩
      intro i own clear
      have zero := sealed_empty (add_left_clear clear)
      rw [Expr.raw_sub,Expr.raw_push,raw_var,open_body,p.supplied h x v own (add_right_clear clear)]
      simp only [Expr.raw,demand,zero,Demand.mul_zero]
    | call v =>
      obtain ⟨d',_,h,p⟩ := fn.call x v
      refine ⟨d',?_⟩
      intro i own clear
      have zero := sealed_empty (add_left_clear clear)
      rw [Expr.raw_sub,Expr.raw_push,Expr.raw_push,raw_var,substitute,calls]
      simp only [Expr.raw,demand,zero,Demand.mul_zero]
      rw [head_use,zero,p.supplied h x v own (add_right_clear clear)]
  | inst poly arg adm sat ih =>
    cases step with
    | typeFn s =>
      obtain ⟨d',same⟩ := ih s
      exact ⟨.inst d' arg adm sat,same⟩
    | typeBeta v =>
      refine ⟨poly.instantiate arg adm sat,?_⟩
      intro i own clear
      simp only [Expr.raw_types,Expr.raw,demand,sealed_empty clear,Demand.mul_zero]

/-- Count the calls in the annotated source using the labels of
    the corresponding raw reductions. Intermediate annotations remain
    available at every step. -/
inductive PathOf : Nat → Expr → Expr → Prop where
  | nil : PathOf 0 p p
  | cons : Reduces p q → RecursiveFunctions.Move c p.raw q.raw → PathOf n q r → PathOf (c+n) p r

theorem path_iff : SourceRun n e.raw w ↔ ∃ z : Expr, PathOf n e z ∧ z.raw = w := by
  constructor
  · intro steps
    generalize eq : e.raw = p at steps
    induction steps generalizing e with
    | nil => exact ⟨_,.nil,eq⟩
    | cons move _ ih =>
      subst_vars
      obtain ⟨_,step,rfl⟩ := e.reflect move.step
      obtain ⟨_,tail,out⟩ := ih rfl
      exact ⟨_,.cons step move tail,out⟩
  · rintro ⟨z,run,rfl⟩
    induction run with
    | nil => exact .nil
    | cons _ move _ ih => exact .cons move ih

theorem Checked.run (d : Checked rows Ξ δ Γ e t) (steps : PathOf n e z) :
    Checked rows Ξ δ Γ z t ∧ ∀ i, Owner rows Ξ Γ i → demand z.raw (mark i) = demand e.raw (mark i) := by
  induction steps with
  | nil => exact ⟨d,fun _ _ => rfl⟩
  | cons step _ _ ih =>
    obtain ⟨typed,same⟩ := d.derivation.step step
    obtain ⟨ok,later⟩ := ih ⟨typed,fun i own => by
      rw [same i own (d.room i own)]; exact d.room i own⟩
    exact ⟨ok,fun i own => (later i own).trans (same i own (d.room i own))⟩

end Koto.SourceType
