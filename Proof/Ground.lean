import Proof.Core

/-! Progress for typed resource projections after closing their free inputs.
    Each projection path selects one input. -/
namespace Koto.Ground

inductive Ty where
  | unit | resource (kind : Sequence.Kind) | prod (a b : Ty)

inductive Val : Ty → Type where
  | unit : Val .unit
  | token (name : Nat) : Val (.resource k)
  | pair : Val a → Val b → Val (.prod a b)

inductive Expr (slots : Ty → Type) : Ty → Type where
  | var : slots t → Expr slots t
  | lit : Val t → Expr slots t
  | fst : Expr slots (.prod a b) → Expr slots a
  | snd : Expr slots (.prod a b) → Expr slots b

abbrev Closed := Expr (fun _ => Empty)
variable {slots : Ty → Type}

def close (env : ∀ t, slots t → Val t) : {t : Ty} → Expr slots t → Closed t
  | _, .var x => .lit (env _ x)
  | _, .lit v => .lit v
  | _, .fst e => .fst (close env e)
  | _, .snd e => .snd (close env e)

inductive Step : {t : Ty} → Expr slots t → Expr slots t → Prop where
  | fst : Step (.fst (.lit (.pair x y))) (.lit x)
  | snd : Step (.snd (.lit (.pair x y))) (.lit y)
  | fstArg : Step e f → Step (.fst e) (.fst f)
  | sndArg : Step e f → Step (.snd e) (.snd f)

theorem progress (e : Closed t) :
    (∃ v, e = .lit v) ∨ ∃ f, Step e f := by
  induction e with
  | var x => exact x.elim
  | lit v => exact .inl ⟨v,rfl⟩
  | fst _ ih =>
    rcases ih with ⟨v,rfl⟩ | ⟨f,h⟩
    · cases v; exact .inr ⟨_, .fst⟩
    · exact .inr ⟨_, .fstArg h⟩
  | snd _ ih =>
    rcases ih with ⟨v,rfl⟩ | ⟨f,h⟩
    · cases v; exact .inr ⟨_, .snd⟩
    · exact .inr ⟨_, .sndArg h⟩

theorem supplied_progress (env : ∀ t, slots t → Val t) (e : Expr slots t) :
    (∃ v, close env e = .lit v) ∨ ∃ f, Step (close env e) f := progress _

theorem open_stuck (x : slots (.prod (.resource .fd) .unit)) :
    ¬ ∃ f, Step (Expr.fst (.var x)) f := by
  rintro ⟨_,h⟩
  cases h with
  | fstArg inner => cases inner

end Koto.Ground
