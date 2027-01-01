import Proof.RecursiveFunctions
import Proof.Core

/-! A source evaluation context can demand an observation before the runner
    has a slab. The observation is a boundary, even when its result will be
    part of a larger value. Closed pure subterms may diverge. -/
namespace Koto.RunnerBoundary

namespace Pure
export Koto.RecursiveFunctions (Term Ty Typed Step Value progress preservation)
end Pure

inductive Ty where
  | handle (kind : Sequence.Kind)
  | pure (type : Pure.Ty)
  | frontier
  | pair (left right : Ty)

def unrestricted : Ty → Prop
  | .handle _ => False
  | .pure _ => True
  | .frontier => False
  | .pair a b => unrestricted a ∧ unrestricted b

/-- `observe` is stepObserve((), ExprEffect(cove::Ask[Unit], ())). -/
inductive Term where
  | handle (resource : Sequence.Resource)
  | pure (body : Pure.Term)
  | observe
  | pair (left right : Term)
  | fst (arg : Term)
  | snd (arg : Term)

inductive Typed : Term → Ty → Prop where
  | handle : Typed (.handle r) (.handle r.kind)
  | pure : Pure.Typed [] e t → Typed (.pure e) (.pure t)
  | observe : Typed .observe .frontier
  | pair : Typed e a → Typed f b → Typed (.pair e f) (.pair a b)
  | fst : Typed e (.pair a b) → unrestricted b → Typed (.fst e) a
  | snd : Typed e (.pair a b) → unrestricted a → Typed (.snd e) b

inductive Value : Term → Prop where
  | handle : Value (.handle r)
  | pure : Pure.Value e → Value (.pure e)
  | pair : Value e → Value f → Value (.pair e f)

inductive Step : Term → Term → Prop where
  | pure : Pure.Step e f → Step (.pure e) (.pure f)
  | left : Step e e' → Step (.pair e f) (.pair e' f)
  | right : Value e → Step f f' → Step (.pair e f) (.pair e f')
  | fst : Step e e' → Step (.fst e) (.fst e')
  | snd : Step e e' → Step (.snd e) (.snd e')
  | first : Value e → Value f → Step (.fst (.pair e f)) e
  | second : Value e → Value f → Step (.snd (.pair e f)) f

/-- With only the top-level runner form, progress already fails in an
    empty context. No rule for products can observe the request. -/
theorem needs_context :
    ∃ e t, Typed e t ∧ ¬ Value e ∧ (∀ f, ¬ Step e f) ∧ e ≠ .observe := by
  refine ⟨.pair .observe (.pure .unit), _, .pair .observe (.pure .unit), ?_, ?_, by simp⟩
  · intro v
    cases v with | pair h _ => cases h
  · intro f step
    cases step with
    | left h => cases h
    | right h _ => cases h

/-- Only the demanded operand can expose the suspended runner call. -/
inductive Boundary : Term → Prop where
  | observe : Boundary .observe
  | left : Boundary e → Boundary (.pair e f)
  | right : Value e → Boundary f → Boundary (.pair e f)
  | fst : Boundary e → Boundary (.fst e)
  | snd : Boundary e → Boundary (.snd e)

theorem preservation (h : Typed e t) (s : Step e f) : Typed f t := by
  induction s generalizing t with
  | pure step => cases h with | pure ty => exact .pure (Pure.preservation step ty)
  | left _ ih => cases h with | pair l r => exact .pair (ih l) r
  | right _ _ ih => cases h with | pair l r => exact .pair l (ih r)
  | fst _ ih => cases h with | fst p d => exact .fst (ih p) d
  | snd _ ih => cases h with | snd p d => exact .snd (ih p) d
  | first _ _ => cases h with | fst p _ => cases p with | pair l _ => exact l
  | second _ _ => cases h with | snd p _ => cases p with | pair _ r => exact r

theorem progress (h : Typed e t) : Value e ∨ Boundary e ∨ ∃ f, Step e f := by
  induction h with
  | handle => exact .inl .handle
  | pure ty =>
    rcases Pure.progress ty with v | ⟨_,step⟩
    · exact .inl (.pure v)
    · exact .inr (.inr ⟨_, .pure step⟩)
  | observe => exact .inr (.inl .observe)
  | pair _ _ l r =>
    rcases l with v | b | ⟨_,s⟩
    · rcases r with w | b | ⟨_,s⟩
      · exact .inl (.pair v w)
      · exact .inr (.inl (.right v b))
      · exact .inr (.inr ⟨_,.right v s⟩)
    · exact .inr (.inl (.left b))
    · exact .inr (.inr ⟨_,.left s⟩)
  | fst p _ ih =>
    right
    rcases ih with v | b | ⟨_,s⟩
    · cases v with
      | pure _ => cases p
      | handle => cases p
      | pair l r => exact .inr ⟨_,.first l r⟩
    · exact .inl (.fst b)
    · exact .inr ⟨_,.fst s⟩
  | snd p _ ih =>
    right
    rcases ih with v | b | ⟨_,s⟩
    · cases v with
      | pure _ => cases p
      | handle => cases p
      | pair l r => exact .inr ⟨_,.second l r⟩
    · exact .inl (.snd b)
    · exact .inr ⟨_,.snd s⟩

theorem Value.no_boundary (v : Value e) (b : Boundary e) : False := by
  induction v with
  | pure => cases b
  | handle => cases b
  | pair _ _ l r =>
    cases b with
    | left h => exact l h
    | right _ h => exact r h

theorem Value.no_step (v : Value e) (s : Step e f) : False := by
  induction v generalizing f with
  | pure h => cases s with | pure step => exact h.no_step step
  | handle => cases s
  | pair _ _ l r =>
    cases s with
    | left h => exact l h
    | right _ h => exact r h

theorem Boundary.no_step (b : Boundary e) (s : Step e f) : False := by
  induction b generalizing f with
  | observe => cases s
  | left b ih =>
    cases s with
    | left h => exact ih h
    | right v _ => exact v.no_boundary b
  | right v _ ih =>
    cases s with
    | left h => exact v.no_step h
    | right _ h => exact ih h
  | fst b ih =>
    cases s with
    | fst h => exact ih h
    | first v w => exact (Value.pair v w).no_boundary b
  | snd b ih =>
    cases s with
    | snd h => exact ih h
    | second v w => exact (Value.pair v w).no_boundary b

/-- Exactness excludes attributing a request to an unevaluated sibling. -/
theorem blocked_iff (h : Typed e t) :
    Boundary e ↔ ¬ Value e ∧ ∀ f, ¬ Step e f := by
  constructor
  · exact fun b => ⟨fun v => v.no_boundary b, fun _ => b.no_step⟩
  · rintro ⟨nv,ns⟩
    rcases progress h with v | b | ⟨_,s⟩
    · exact (nv v).elim
    · exact b
    · exact (ns _ s).elim

end Koto.RunnerBoundary
