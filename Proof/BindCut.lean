import Std

/-! Sequencing a returned Boolean through a body with named, owned handles.
    Unrestricted abstractions close over the Boolean variables only. -/
namespace Koto.BindCut

inductive Ty | unit | bool | handle
  deriving DecidableEq

inductive Bit (U : Type) | lit (b : Bool) | var (x : U)
inductive Val (U : Type) | unit | bit (b : Bit U) | handle (name : Nat)

/-- The bound Boolean is the innermost variable. The application uses an
    ordinary unrestricted function on that same argument type. -/
inductive Term : Type → Type 1
  | pure (v : Val U) : Term U
  | bind (m : Term U) (body : Term (Option U)) : Term U
  | app (body : Term (Option U)) (arg : Bit U) : Term U
  | branch (test : Bit U) (yes no : Term U) : Term U

inductive Uses : List Nat → Val U → Ty → List Nat → Prop
  | unit : Uses s .unit .unit s
  | bit : Uses s (.bit b) .bool s
  | handle (pre post : List Nat) : Uses (pre ++ x::post) (.handle x) .handle (pre ++ post)

inductive Typed : {U : Type} → List Nat → Term U → Ty → List Nat → Prop
  | pure : Uses s v t out → Typed s (.pure v) t out
  | bind : Typed s m .bool mid → Typed mid body t out → Typed s (.bind m body) t out
  | app : Typed [] body t [] → Typed s (.app body b) t s
  | branch : Typed s yes t out → Typed s no t out → Typed s (.branch test yes no) t out

def Bit.subst (σ : U → Bit V) : Bit U → Bit V
  | .lit b => .lit b
  | .var x => σ x

def under (σ : U → Bit V) : Option U → Bit (Option V)
  | none => .var none
  | some x => (σ x).subst (fun y => .var (some y))

def Val.subst (σ : U → Bit V) : Val U → Val V
  | .unit => .unit
  | .bit b => .bit (b.subst σ)
  | .handle x => .handle x

def Term.subst (σ : U → Bit V) : Term U → Term V
  | .pure v => .pure (v.subst σ)
  | .bind m body => .bind (m.subst σ) (body.subst (under σ))
  | .app body arg => .app (body.subst (under σ)) (arg.subst σ)
  | .branch b y n => .branch (b.subst σ) (y.subst σ) (n.subst σ)

theorem Uses.substitute {v : Val U} (d : Uses s v t out) (σ : U → Bit V) :
    Uses s (v.subst σ) t out := by cases d <;> constructor

private theorem handle_length (d : Uses s (.handle a : Val U) .handle out) :
    s.length = out.length+1 := by cases d; simp; omega

theorem Typed.substitute {e : Term U} (d : Typed s e t out) (σ : U → Bit V) :
    Typed s (e.subst σ) t out := by
  induction d generalizing V with
  | pure d => exact .pure (d.substitute σ)
  | bind _ _ left right => exact .bind (left σ) (right (under σ))
  | app _ ih => exact .app (ih (under σ))
  | branch _ _ yes no => exact .branch (yes σ) (no σ)

def openBody (body : Term (Option U)) (b : Bit U) :=
  body.subst (fun x => x.elim b Bit.var)

/-- Direct cut elimination preserves the outer row and its exact residual,
    including handles owned by the continuation across arbitrarily nested binds. -/
theorem bind_return (d : Typed s (.bind (.pure (.bit b)) body) t out) :
    Typed s (openBody body b) t out := by
  cases d with
  | bind h db =>
    cases h with
    | pure hv => cases hv; exact db.substitute _

/-- Reading the binder as an ordinary application cannot type the intermediate
    term under any input row. The direct substitution returns the same handle. -/
theorem captured_handle (a : Nat) :
    let b : Bit Empty := .lit true
    let body : Term (Option Empty) := .pure (.handle a)
    Typed [a] (.bind (.pure (.bit b)) body) .handle [] ∧
      (∀ s out, ¬Typed s (.app body b) .handle out) ∧
      Typed [a] (openBody body b) .handle [] := by
  dsimp only
  have legal : Typed [a] (.bind (.pure (.bit (.lit true))) (.pure (.handle a)) : Term Empty) .handle [] :=
    .bind (.pure .bit) (.pure (.handle [] []))
  refine ⟨legal,?_,bind_return legal⟩
  intro s out bad
  cases bad with
  | app h =>
    cases h with
    | pure hv =>
      have impossible := handle_length hv
      simp at impossible

end Koto.BindCut
