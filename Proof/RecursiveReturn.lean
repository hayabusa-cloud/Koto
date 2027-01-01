import Proof.RecursiveBodies

/-! A free type conversion followed by an immediate return. The term
    variable occupies an unrestricted position. No source or runner step
    separates the input and output value tests. -/
namespace Koto.RecursiveRelation

variable {Q : Type} {D : Discipline Q}

def ReturnCompatible (input output : Q → Prop) : Prop :=
  ∀ q, input q → output q

/-- Both orientations of T-CONV-μ on a variable followed by T-PURE. -/
theorem return_conversion {a b : Shape D} {ρ : Env Q} (ok : Shape.Supports D ρ)
    (d : Shape.Converts a b) : ReturnCompatible (a.denote ρ) (b.denote ρ) ∧
    ReturnCompatible (b.denote ρ) (a.denote ρ) := by
  rw [Shape.conversion d ok]
  exact ⟨fun _ x => x,fun _ x => x⟩

/-- Conversion in a computation with an arbitrary independently supplied
    relation on closing inputs. -/
theorem compat_convert {a b : Shape D} {ρ : Env Q} {X : Type}
    (d : Shape.Converts a b) (ok : Shape.Supports D ρ)
    (inputs : X → Prop) (returns : X → Q → Prop)
    (ih : ∀ x, inputs x → ∀ q, returns x q → a.denote ρ q) :
    ∀ x, inputs x → ∀ q, returns x q → b.denote ρ q := by
  rw [← Shape.conversion d ok]
  exact ih

namespace Counterexample
open RecursiveFunctions

/-- The free variable of the existing pure language represents the
    opaque codomain of the callback. The body never constructs a result.
    This instance needs neither suspension allocation nor a resume. -/
def payload (b : Bool) : Bool × Term := (b,loop)

def formed (p : Bool × Term) :=
  Value p.2 ∧ ∀ result, Typed [] p.2 (.arr .unit result)

theorem formed_payload (b) : formed (payload b) :=
  ⟨.recFun,fun _ => loop_type .unit _⟩

/-- The unrestricted pair is Bool × (Unit → SuspensionView[Unit,X;ε]).
    The right component may use any proposed interpretation at all.
    Comparing the product still compares its first component. -/
def product (callback : Term → Term → Prop) (p : (Bool × Term) × (Bool × Term)) :=
  p.1.1 = p.2.1 ∧ callback p.1.2 p.2.2

theorem zero_conflict (callback : Term → Term → Prop) :
    ¬ ReturnCompatible (fun p => formed p.1 ∧ formed p.2) (product callback) := by
  intro convert
  have eq : true = false :=
    (convert (payload true,payload false) ⟨formed_payload _,formed_payload _⟩).1
  contradiction

/-- Even a binder with no occurrences of its variable has this problem. -/
theorem constant_conflict :
    ¬ ReturnCompatible (fun _ => True) (fun p : Bool × Bool => p.1 = p.2) := by
  intro convert
  have eq : true = false := convert (true,false) trivial
  contradiction

end Counterexample
end Koto.RecursiveRelation
