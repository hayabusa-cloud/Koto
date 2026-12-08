import Std

/-! Value-only type abstraction and substitution in the unrestricted source
    fragment. Type binders are vacuous here and every instantiation is at Unit. -/
namespace Koto.RecursiveSubstitution

inductive Ty where
  | bool
  | all (body : Ty)

/-- Raw terms include ill-formed type abstractions, so closure can be tested. -/
inductive Raw where
  | var (index : Nat)
  | lit (value : Bool)
  | tabs (body : Raw)
  | inst (fn : Raw)
  | fixp (body : Raw)
  deriving DecidableEq

inductive Value : Raw → Prop where
  | var : Value (.var i)
  | lit : Value (.lit b)
  | tabs : Value t → Value (.tabs t)

/-- Substitution of a closed term for a term binder. Type binders do not
    change term indices. Removing a term binder lowers all higher indices. -/
def substClosed (replacement : Raw) (depth : Nat) : Raw → Raw
  | .var i => if i = depth then replacement else .var (if depth < i then i - 1 else i)
  | .lit b => .lit b
  | .tabs t => .tabs (substClosed replacement depth t)
  | .inst t => .inst (substClosed replacement depth t)
  | .fixp t => .fixp (substClosed replacement (depth + 1) t)

theorem value_substitution (hv : Value v) (ht : Value t) (depth : Nat) :
    Value (substClosed v depth t) := by
  induction ht with
  | var => simp only [substClosed]; split <;> first | exact hv | exact .var
  | lit => exact .lit
  | tabs _ ih => exact .tabs ih

/-- The unrestricted variable, Boolean, vacuous T-TABS, Unit T-TAPP and
    general T-FIX rules, with empty authority and effect rows. -/
inductive Typed : List Ty → Raw → Ty → Prop where
  | var : ctx[i]? = some t → Typed ctx (.var i) t
  | lit : Typed ctx (.lit b) .bool
  | tabs : Value e → Typed ctx e t → Typed ctx (.tabs e) (.all t)
  | inst : Typed ctx e (.all t) → Typed ctx (.inst e) t
  | fixp : Typed (t :: ctx) e t → Typed ctx (.fixp e) t

inductive Unfold : Raw → Raw → Prop where
  | fixp : Unfold (.fixp e) (substClosed (.fixp e) 0 e)

def body : Raw := .inst (.tabs (.var 0))

/-- The raw reduct of a closed Boolean term violates E-TABS. No result type
    for the reduct can repair this formation failure. -/
theorem general_fix_counterexample :
    Typed [] (.fixp body) .bool ∧
    Unfold (.fixp body) (.inst (.tabs (.fixp body))) ∧
    (∀ t, ¬ Typed [] (.inst (.tabs (.fixp body))) t) := by
  refine ⟨.fixp (.inst (.tabs .var (.var rfl))), .fixp, ?_⟩
  intro t h
  cases h with
  | inst h =>
    cases h with
    | tabs v _ => cases v

end Koto.RecursiveSubstitution
