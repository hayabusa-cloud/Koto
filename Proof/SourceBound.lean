import Proof.SourceExposure

/-! Family membership is a named assumption. Taking a type argument
    must discharge it at the substituted Self. Facts can be weakened,
    specialized or transported by conversion. Merely forming the family
    never supplies membership. -/
namespace Koto.SourceType
open RecursiveFunctions.Usage (Mode)

abbrev Facts := List (Ty × Ty)

def Facts.raise (δ : Facts) := δ.map fun (a,f) => (a.rename Nat.succ,f.rename Nat.succ)
def Facts.enter (δ : Facts) (f : Ty) : Facts := (.var 0,f) :: δ.raise

inductive Meets (rows : Rows) (Ξ : Context) (δ : Facts) : Ty → Ty → Prop where
  | any : Meets rows Ξ δ a (.base .unbounded)
  | given : (a,f) ∈ δ → Meets rows Ξ δ a f
  | via : Meets rows Ξ δ a f → Convert rows Ξ a b → Convert rows Ξ f g → Meets rows Ξ δ b g

def Supplies (rows : Rows) (Ξ : Context) (δ ε : Facts) (σ : Nat → Ty) :=
  ∀ a f, (a,f) ∈ δ → Meets rows Ξ ε (a.sub σ) (f.sub σ)

variable {rows : Rows} {Ξ : Context} {δ ε : Facts} {σ : Nat → Ty} {a b f g : Ty} {u : Mode}

theorem Meets.raise (h : Meets rows Ξ δ a f) (u : Mode) (g : Ty) :
    Meets rows (push u Ξ) (δ.enter g) (a.rename Nat.succ) (f.rename Nat.succ) := by
  induction h with
  | any => exact .any
  | @given x y mem =>
    exact .given (.tail _ (List.mem_map.mpr ⟨(x,y),mem,rfl⟩))
  | via _ p q ih => exact .via ih (p.weaken u) (q.weaken u)

theorem Meets.empty_iff : Meets rows Ξ [] a f ↔ Convert rows Ξ (.base .unbounded) f := by
  constructor
  · intro h
    induction h with
    | any => exact .refl
    | given mem => cases mem
    | via _ _ g ih => exact ih.trans g
  · intro h
    exact .via .any .refl h

theorem Meets.requires_fact (eq : f.expose ≠ .base .unbounded) : ¬ Meets rows Ξ [] a f := by
  intro h
  have align := (empty_iff.mp h).expose (kind := .family) rfl
  change Aligned rows Ξ (.base .unbounded) f.expose at align
  cases e : f.expose <;> rw [e] at align <;> cases align
  exact eq e

theorem Meets.sub (h : Meets rows (pull rows σ Ξ) δ a f) (s : Supplies rows Ξ δ ε σ) :
    Meets rows Ξ ε (a.sub σ) (f.sub σ) := by
  induction h with
  | any => exact .any
  | given mem => exact s _ _ mem
  | via _ p q ih => exact .via ih (p.sub _) (q.sub _)

theorem Supplies.lift (s : Supplies rows Ξ δ ε σ) (u : Mode) (f : Ty) :
    Supplies rows (push u Ξ) (δ.enter f) (ε.enter (f.sub (Ty.up σ))) (Ty.up σ) := by
  intro x y mem
  cases mem with
  | head => exact .given (.head _)
  | tail _ m =>
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp m
    cases eq
    rw [Ty.lift_shift,Ty.lift_shift]
    exact (s a b mem).raise _ _

theorem Supplies.enter (h : Meets rows Ξ δ a (f.inst a)) :
    Supplies rows Ξ (δ.enter f) δ (Ty.head a) := by
  intro x y mem
  cases mem with
  | head => exact h
  | tail _ m =>
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp m
    cases eq
    change Meets _ _ _ ((a.rename Nat.succ).inst _) ((b.rename Nat.succ).inst _)
    rw [Ty.inst_shift,Ty.inst_shift]
    exact .given mem

/-- Passing a term beneath a type binder extends the available facts. -/
theorem Supplies.weaken (δ : Facts) (u : Mode) (g : Ty) :
    Supplies rows (push u Ξ) δ (δ.enter g) (Ty.var ∘ Nat.succ) := by
  intro x y mem
  rw [← Ty.rename_eq,← Ty.rename_eq]
  exact (Meets.given mem).raise _ _

theorem admits_sub (σ : Nat → Ty) :
    Admits rows Ξ (f.sub (Ty.up σ)) (b.sub (Ty.up σ)) u ↔
      Admits rows (pull rows σ Ξ) f b u := by
  simp only [Admits,forms_sub,pull_up]

end Koto.SourceType
