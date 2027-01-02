import Proof.SourceMode

/-! Declarative formation, instantiation and recursive conversion.
    The formation rules for the binders quantify over derivations,
    independently of the checker's choice of a mode. -/
namespace Koto.SourceType
open RecursiveFunctions.Usage (Mode)
open Class

def Forms (rows : Rows) : Context → Ty → Class → Prop
  | Ξ, .var i, c => Ξ i = some c
  | _, .base b, c => b.sort = c
  | Ξ, .one op a, d => ∃ c, Forms rows Ξ a c ∧ op.form c = some d
  | Ξ, .two op a b, k =>
      ∃ c d, Forms rows Ξ a c ∧ Forms rows Ξ b d ∧ op.form rows c d = some k
  | Ξ, .quant f b, .value g =>
      (∃ u, Forms rows (push u Ξ) f .family ∧ Forms rows (push u Ξ) b (.value g)) ∧
      ∀ v w, Forms rows (push v Ξ) f .family → Forms rows (push v Ξ) b (.value w) → w = g
  | Ξ, .mu b, .value u =>
      (∀ q, Occurs b .outside 0 q → q = .guarded) ∧
      Forms rows (push u Ξ) b (.value u) ∧
      ∀ v, Forms rows (push v Ξ) b (.value v) → number u ≤ number v
  | _, _, _ => False

section
variable {rows : Rows} {Ξ : Context} {f a b t : Ty} {u g : Mode}

theorem formed (rows : Rows) (t : Ty) (Ξ : Context) (c : Class) :
    classify rows t Ξ = some c ↔ Forms rows Ξ t c := by
  induction t generalizing Ξ c with
  | var i => rfl
  | base b => simp [classify,Forms]
  | one op a ih => simp only [classify,Forms,Option.bind_eq_some_iff,ih]
  | two op a b l r =>
    change ((classify rows a Ξ).bind fun x =>
      (classify rows b Ξ).bind (op.form rows x)) = some c ↔ _
    simp only [Option.bind_eq_some_iff,Forms,l,r]
    exact ⟨fun ⟨x,p,y,q,e⟩ => ⟨x,y,p,q,e⟩,fun ⟨x,y,p,q,e⟩ => ⟨x,p,y,q,e⟩⟩
  | quant f b l r =>
    cases c with
    | value g => simp only [classify,quantify_iff,Forms,l,r]
    | _ => simp [classify,Forms,quantify,Option.map_eq_some_iff]
  | mu b ih =>
    cases c with
    | value u =>
      rw [Forms,classify]
      split
      · simp [least_iff,Fixed,← guarded_iff, *]
      · simp [← guarded_iff, *]
    | _ =>
      simp only [classify,Forms,least]
      (repeat' split) <;> simp

theorem Forms.unique (a : Forms rows Ξ t c) (b : Forms rows Ξ t d) : c = d :=
  Option.some.inj (((formed ..).mpr a).symm.trans ((formed ..).mpr b))

theorem forms_sub (σ : Nat → Ty) :
    Forms rows Ξ (t.sub σ) c ↔ Forms rows (pull rows σ Ξ) t c := by
  rw [← formed,← formed,substitution]

theorem forms_inst (ok : Forms rows Ξ a (.value u)) :
    Forms rows Ξ (b.inst a) c ↔ Forms rows (push u Ξ) b c := by
  rw [← formed,← formed,instantiate b ((formed ..).mpr ok)]

def Admits (rows : Rows) (Ξ : Context) (f b : Ty) (u : Mode) :=
  Forms rows (push u Ξ) f .family ∧ ∃ v, Forms rows (push u Ξ) b (.value v)

theorem admitted (all : Forms rows Ξ (.quant f b) (.value g))
    (arg : Forms rows Ξ a (.value u)) :
    Admits rows Ξ f b u ↔
      Forms rows Ξ (f.inst a) .family ∧ Forms rows Ξ (b.inst a) (.value g) := by
  rw [forms_inst arg,forms_inst arg]
  rw [Forms] at all
  constructor
  · rintro ⟨bound,v,body⟩
    obtain rfl := all.2 u v bound body
    exact ⟨bound,body⟩
  · exact fun h => ⟨h.1,_,h.2⟩

end

/-- A conversion can be used under any constructor. The binder cases
    compare the bodies at every mode, including modes rejected by both.
    A recursive congruence preserves the guard verdict. -/
inductive Convert (rows : Rows) : Context → Ty → Ty → Prop where
  | refl : Convert rows Ξ a a
  | symm : Convert rows Ξ a b → Convert rows Ξ b a
  | trans : Convert rows Ξ a b → Convert rows Ξ b c → Convert rows Ξ a c
  | expand : Forms rows Ξ (.mu b) (.value u) → Convert rows Ξ (.mu b) (b.inst (.mu b))
  | one : Convert rows Ξ a b → Convert rows Ξ (.one op a) (.one op b)
  | two : Convert rows Ξ a b → Convert rows Ξ c d →
      Convert rows Ξ (.two op a c) (.two op b d)
  | quant : (∀ u, Convert rows (push u Ξ) a b) → (∀ u, Convert rows (push u Ξ) c d) →
      Convert rows Ξ (.quant a c) (.quant b d)
  | mu : a.guarded = b.guarded → (∀ u, Convert rows (push u Ξ) a b) →
      Convert rows Ξ (.mu a) (.mu b)

variable {rows : Rows} {Ξ : Context} {a b : Ty}

theorem Convert.same (h : Convert rows Ξ a b) : classify rows a Ξ = classify rows b Ξ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | expand ty => exact ((formed ..).mpr ty).trans (unfold ((formed ..).mpr ty)).symm
  | one _ ih => rw [classify,classify,ih]
  | two _ _ l r => rw [classify,classify,l,r]
  | quant _ _ l r => simp only [classify,l,r]
  | mu p _ ih => simp only [classify,p,ih]

theorem Convert.preserves (h : Convert rows Ξ a b) :
    Forms rows Ξ a c ↔ Forms rows Ξ b c := by
  rw [← formed,← formed,h.same]

theorem Convert.sub (σ : Nat → Ty) (conv : Convert rows (pull rows σ Ξ) a b) :
    Convert rows Ξ (a.sub σ) (b.sub σ) := by
  generalize eq : pull rows σ Ξ = κ at conv
  induction conv generalizing σ Ξ with
  | refl => exact .refl
  | symm _ ih => exact (ih σ eq).symm
  | trans _ _ l r => exact (l σ eq).trans (r σ eq)
  | expand d =>
    subst_vars
    rw [Ty.sub_inst]
    exact .expand ((forms_sub _).mpr d)
  | one _ ih => exact .one (ih σ eq)
  | two _ _ l r => exact .two (l σ eq) (r σ eq)
  | quant _ _ l r =>
    exact .quant (fun u => l u _ ((pull_up ..).trans (congrArg (push u) eq)))
      (fun u => r u _ ((pull_up ..).trans (congrArg (push u) eq)))
  | mu p _ ih =>
    exact .mu (by rw [guard_sub,guard_sub,p])
      fun u => ih u _ ((pull_up ..).trans (congrArg (push u) eq))

end Koto.SourceType
