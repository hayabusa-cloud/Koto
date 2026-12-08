import Proof.ParametricIdentity

/-! Replay of finite reductions. Fuel counts source steps, including type
    applications. The certificate records only ordinary and recursive calls. -/
namespace Koto.RecursiveFunctions.Usage

structure Motion (e : Term) where
  calls : Nat
  next : Term
  valid : Move calls e next

def advance : (e : Term) → Option (Motion e)
  | .app f x =>
    if vf : isValue f then
      if vx : isValue x then
        match f with
        | .lam b => some ⟨1,b.sub (Term.push x Term.var),.beta ((value_iff x).mp vx)⟩
        | .recFun b => some ⟨1,b.sub (Term.push x (Term.push (.recFun b) Term.var)),
            .call ((value_iff x).mp vx)⟩
        | _ => none
      else (advance x).map fun m => ⟨m.calls,.app f m.next,.arg ((value_iff f).mp vf) m.valid⟩
    else (advance f).map fun m => ⟨m.calls,.app m.next x,.fn m.valid⟩
  | .inst f =>
    if vf : isValue f then
      match f with
      | .tabs b => some ⟨0,b,.typeBeta ((value_iff b).mp vf)⟩
      | _ => none
    else (advance f).map fun m => ⟨m.calls,.inst m.next,.typeFn m.valid⟩
  | _ => none

private theorem moving (s : Move c e z) : isValue e ≠ true :=
  fun done => ((value_iff e).mp done).no_step s.step

theorem advance_complete (s : Move c e z) : (advance e).isSome = true := by
  induction s with
  | beta v => simp [advance,isValue,(value_iff _).mpr v]
  | call v => simp [advance,isValue,(value_iff _).mpr v]
  | typeBeta v => simp [advance,isValue,(value_iff _).mpr v]
  | fn s ih => simpa [advance,moving s] using ih
  | arg v s ih => simpa [advance,(value_iff _).mpr v,moving s] using ih
  | typeFn s ih => simpa [advance,moving s] using ih

def evaluate : Nat → Term → Option (Nat × Term)
  | 0, e => if isValue e then some (0,e) else none
  | fuel+1, e =>
    if isValue e then some (0,e) else do
      let m ← advance e
      let (calls,v) ← evaluate fuel m.next
      return (m.calls + calls,v)

theorem evaluate_sound (pass : evaluate fuel e = some (n,z)) : SourceRun n e z ∧ Value z := by
  induction fuel generalizing e n z with
  | zero =>
    simp only [evaluate] at pass
    split at pass <;> cases pass
    exact ⟨.nil,(value_iff _).mp (by assumption)⟩
  | succ fuel ih =>
    simp only [evaluate] at pass
    split at pass
    · cases pass; exact ⟨.nil,(value_iff _).mp (by assumption)⟩
    · cases step : advance e with
      | none => simp [step] at pass
      | some m =>
        cases result : evaluate fuel m.next with
        | none => simp [step,result] at pass
        | some pair =>
          obtain ⟨k,v⟩ := pair
          obtain ⟨run,done⟩ := ih result
          simp [step,result] at pass
          obtain ⟨rfl,rfl⟩ := pass
          exact ⟨.cons m.valid run,done⟩

theorem evaluate_complete (run : SourceRun n e z) (done : Value z) :
    ∃ fuel, evaluate fuel e = some (n,z) := by
  induction run with
  | nil => exact ⟨0,by simp [evaluate,(value_iff _).mpr done]⟩
  | cons step _ ih =>
    obtain ⟨fuel,ok⟩ := ih done
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (advance_complete step)
    obtain ⟨cost,dst⟩ := move_unique m.valid step
    exact ⟨fuel+1,by simp [evaluate,moving step,hm,dst,cost,ok]⟩

namespace Identity

def emptyScope : Scope := fun _ => none

/-- Accept a fixed elaboration only after it passes the mixed usage check
    and its symbolic application actually returns the one supplied value. -/
def certify (fuel : Nat) (p : Code [] scheme) : Option Nat :=
  if check emptyScope p then
    (evaluate fuel (probe p.term)).bind fun (n,x) => if x = .var 0 then some n else none
  else none

theorem certificate_exact (p : Code [] scheme) :
    (∃ fuel, certify fuel p = some n) ↔ Valid emptyScope p ∧ SourceRun n (probe p.term) (.var 0) := by
  constructor
  · rintro ⟨fuel,yes⟩
    cases ok : check emptyScope p with
    | false => simp [certify,ok] at yes
    | true =>
      cases result : evaluate fuel (probe p.term) with
      | none => simp [certify,ok,result] at yes
      | some pair =>
        obtain ⟨k,z⟩ := pair
        by_cases eq : z = .var 0
        · subst z
          have same : k = n := by simpa [certify,ok,result] using yes
          exact same ▸ And.intro ((check_exact p _).mp ok) (evaluate_sound result).1
        · simp [certify,ok,result,eq] at yes
  · rintro ⟨valid,run⟩
    obtain ⟨fuel,ok⟩ := evaluate_complete run .var
    exact ⟨fuel,by simp [certify,(check_exact p _).mpr valid,ok]⟩

theorem certified_target (p : Code [] scheme) (ok : certify fuel p = some n)
    (arg : Typed [] x a) (v : Value x) :
    TargetRun n (.app (erase p.term) (erase x)) (erase x) ∧ TargetRun 0 (erase x) (erase x) := by
  obtain ⟨valid,symbolic⟩ := (certificate_exact p).mp ⟨fuel,ok⟩
  exact ⟨((target_uniform valid.typed arg v).mpr ⟨symbolic,rfl⟩).1,.nil⟩

end Identity
end Koto.RecursiveFunctions.Usage
