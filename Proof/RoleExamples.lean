import Proof.RoleImage

namespace Koto.RecursiveFunctions.Usage.Roles.Examples

private def spin : Source := .recFun atom atom (.app (.var 1) (.var 0))

/-- The argument is evaluated before the recursive function loops on it. -/
def once : Source := .app spin (.app (.var 1) (.var 0))

/-- The recursive call uses the value returned by the imported role. -/
def repeatedly : Source :=
  .app (.recFun atom atom (.app (.var 1) (.app (.var 3) (.var 0)))) (.var 0)

theorem admitted_prefixes :
    admitted ["score"] once 1 true ∧ admitted ["score"] repeatedly 2 true := by decide +kernel

private def spinning := Term.app spin.raw token

private theorem silent (k : Nat) :
    let p := observe 1 k spinning
    p.work = k ∧ p.word = [] ∧ p.remaining = spinning := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨cost,word,last⟩ := ih
    exact ⟨(congrArg (1+·) cost).trans (Nat.add_comm 1 k),word,last⟩

theorem once_then_silence (k : Nat) :
    let p := observe 1 (k+1) once.raw
    p.work = k ∧ p.word = [0] ∧ p.remaining = spinning := by
  obtain ⟨cost,word,last⟩ := silent k
  exact ⟨cost,congrArg (List.cons 0) word,last⟩

theorem repeated_requests (k : Nat) :
    let p := observe 1 (2*k) repeatedly.raw
    p.work = k ∧ p.word = List.replicate k 0 ∧ p.remaining = repeatedly.raw := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*k) 2]
    obtain ⟨cost,word,last⟩ := observe_add 1 2 (2*k) repeatedly.raw
    obtain ⟨work,letters,remain⟩ := ih
    exact ⟨cost.trans ((congrArg (1+·) work).trans (Nat.add_comm 1 k)),
      word.trans (congrArg (List.cons 0) letters),last.trans remain⟩

end Koto.RecursiveFunctions.Usage.Roles.Examples
