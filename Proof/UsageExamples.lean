import Proof.PureCode

namespace Koto.RecursiveFunctions.Usage.Examples
open Identity

private abbrev a := Ty.var 0
def direct : Code [] scheme := .tabs (.lam (.var 0 rfl))
def twoCalls : Code [] scheme := .tabs (.recFun (.app (.lam (.var 0 rfl)) (.var 0 rfl)))
def forever : Code [] scheme := .tabs (.recFun (.app (.var 1 rfl) (.var 0 rfl)))
def drop : Code [] (.all (.arr a .unit)) := .tabs (.lam .unit)
def capture : Code [] (.all (.arr a (.arr .unit a))) := .tabs (.lam (.lam (.var 1 rfl)))

-- This program returns its argument even though it first captures that
-- argument in a reusable function. The mixed checker detects the capture.
def hidden : Code [] scheme :=
  .tabs (.lam (.app (.lam (.app (.var 0 rfl) .unit)) (.lam (.var 1 rfl))))

theorem staged_examples :
    certify 2 direct = some 1 ∧ certify 3 twoCalls = some 2 ∧ certify 2 twoCalls = none ∧
    evaluate 4 (probe hidden.term) = some (3,.var 0) ∧ certify 4 hidden = none := by decide

theorem separates_unrestricted :
    Typed [] drop.term (.all (.arr a .unit)) ∧ check emptyScope drop = false ∧
    Typed [] capture.term (.all (.arr a (.arr .unit a))) ∧ check emptyScope capture = false := by
  exact ⟨.tabs .lam (.lam .unit),by decide,.tabs .lam (.lam (.lam (.var rfl))),by decide⟩

private theorem loop_run (fuel : Nat) : evaluate fuel (.app loop (.var 0)) = none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change (evaluate fuel (.app loop (.var 0))).bind _ = none
    rw [ih]; rfl

theorem recursion_boundary (fuel : Nat) : check emptyScope forever = true ∧ certify fuel forever = none := by
  refine ⟨by decide,?_⟩
  cases fuel with
  | zero => rfl
  | succ fuel =>
    change ((evaluate fuel (.app loop (.var 0))).bind _).bind _ = none
    rw [loop_run]; rfl

private def linearScope : Scope := extend (some .linear) emptyScope

private def combine {ctx} (x y : Code ctx a) : Code ctx a :=
  .app (.app (Code.recFun (b := Ty.arr a a) (.app (.var 1 rfl) (.var 0 rfl))) x) y

def twoInputs : Code [a,a] a := combine (.var 0 rfl) (.var 1 rfl)
def oneTwice : Code [a] a := combine (.var 0 rfl) (.var 0 rfl)

theorem identified_inputs :
    check linearScope twoInputs = true ∧ check linearScope oneTwice = false ∧
    twoInputs.term.sub (fun _ => .var 0) = oneTwice.term ∧
    check linearScope (Code.var (ctx := [a]) 0 rfl) = true := by decide

theorem two_inputs_never_return (vs : ∀ i, Value (s i)) :
    ¬(SourceRun n (twoInputs.term.sub s) y ∧ Value y) := by
  apply two_owners_cannot_return twoInputs ((check_exact _ _).mp (by decide)) _ vs
    (i := 0) (j := 1) (κ := linearScope) <;> try decide
  intro i t look
  cases i with
  | zero => exact ⟨0,(Option.some.inj look).symm⟩
  | succ i => cases i with
    | zero => exact ⟨0,(Option.some.inj look).symm⟩
    | succ i => simp at look

end Koto.RecursiveFunctions.Usage.Examples
