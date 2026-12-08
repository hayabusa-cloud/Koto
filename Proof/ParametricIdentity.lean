import Proof.SymbolicReduction

/-! A terminating run on one opaque variable determines the result and
    dynamic call count on every value. Recursive functions may diverge. -/
namespace Koto.RecursiveFunctions.Usage.Identity

def scheme : Ty := .all (.arr (.var 0) (.var 0))
def probe (p : Term) : Term := .app (.inst p) (.var 0)

private theorem lift_agrees (h : ∀ i, i < n → s i = q i) :
    ∀ i, i < n+1 → Term.liftSub s i = Term.liftSub q i := by
  intro i lt
  cases i with
  | zero => rfl
  | succ i => exact congrArg (Term.rename Nat.succ) (h i (Nat.lt_of_succ_lt_succ lt))

private theorem sub_agrees (d : Typed ctx e t) (h : ∀ i, i < ctx.length → s i = q i) :
    e.sub s = e.sub q := by
  induction d generalizing s q with
  | var look => exact h _ (List.getElem?_eq_some_iff.mp look).1
  | unit => rfl
  | lam _ ih => exact congrArg Term.lam (ih (lift_agrees h))
  | recFun _ ih => exact congrArg Term.recFun (ih (lift_agrees (lift_agrees h)))
  | app _ _ hf hx => simp only [Term.sub,hf h,hx h]
  | tabs _ _ ih => exact congrArg Term.tabs (ih (by simpa [shift] using h))
  | inst _ _ ih => exact congrArg Term.inst (ih h)

theorem closed_sub (d : Typed [] e t) (s : Nat → Term) : e.sub s = e :=
  (sub_agrees (q := Term.var) d (by simp)).trans (sub_id e)

private theorem closed_into (d : Typed [] e t) : Typed ctx e t := by
  rw [← sub_id e]
  exact d.values (fun _ => .var) (by simp)

theorem probe_typed (d : Typed [] p scheme) : Typed [.var 0] (probe p) (.var 0) :=
  .app (.inst (closed_into d) (.var 0)) (.var rfl)

private theorem singleton_rigid : Rigid [Ty.var 0] := by
  intro i t look
  cases i with
  | zero => exact ⟨0,(Option.some.inj look).symm⟩
  | succ i => simp at look

private theorem singleton_result (v : Value e) (d : Typed [.var 0] e (.var 0)) : e = .var 0 := by
  cases v <;> cases d
  next i look => cases i with | zero => rfl | succ i => simp at look

/-- The argument may be any source value, including an open handle or a
    higher-order value. No termination assumption occurs in either direction. -/
theorem uniform (d : Typed [] p scheme) (v : Value x) :
    (SourceRun n (.app (.inst p) x) y ∧ Value y) ↔
      SourceRun n (probe p) (.var 0) ∧ y = x := by
  let s := Term.push x Term.var
  have beginEq : (probe p).sub s = .app (.inst p) x := by
    simp only [probe,Term.sub,closed_sub d]; rfl
  rw [← beginEq, inputs_exact (probe_typed d) singleton_rigid (push_values v (fun _ => .var))]
  constructor
  · rintro ⟨z,run,done,eq⟩
    obtain rfl := singleton_result done (run.typed (probe_typed d))
    exact ⟨run,eq.symm⟩
  · rintro ⟨run,rfl⟩
    exact ⟨.var 0,run,.var,rfl⟩

/-- The erased target returns at exactly the call count determined by the
    symbolic source run. The caller supplies an already evaluated input. -/
theorem target_uniform (d : Typed [] p scheme) (arg : Typed [] x a) (v : Value x) :
    (TargetRun n (.app (erase p) (erase x)) y ∧ Value y) ↔
      SourceRun n (probe p) (.var 0) ∧ y = erase x := by
  have application : Typed [] (.app (.inst p) x) a := .app (.inst d a) arg
  change (TargetRun n (erase (.app (.inst p) x)) y ∧ Value y) ↔ _
  rw [returns_exact application]
  constructor
  · rintro ⟨z,run,done,eq⟩
    obtain ⟨symbolic,rfl⟩ := (uniform d v).mp ⟨run,done⟩
    exact ⟨symbolic,eq.symm⟩
  · rintro ⟨symbolic,rfl⟩
    obtain ⟨run,done⟩ := (uniform d v).mpr ⟨symbolic,rfl⟩
    exact ⟨x,run,done,rfl⟩

private theorem final_unique (one : TargetRun n e v) (done : Value v)
    (two : TargetRun m e w) (other : Value w) : n = m ∧ v = w := by
  induction one generalizing m w with
  | nil =>
    cases two with
    | nil => exact ⟨rfl,rfl⟩
    | cons step _ => exact False.elim (done.no_step step)
  | cons step _ ih =>
    cases two with
    | nil => exact False.elim (other.no_step step)
    | cons second rest =>
      obtain rfl := deterministic step second
      obtain ⟨rfl,rfl⟩ := ih done rest other
      exact ⟨rfl,rfl⟩

/-- With a finite witness the erased program has exactly one returned value
    and call count on every source value, including open owned inputs. -/
theorem certified_returns (d : Typed [] p scheme) (run : SourceRun n (probe p) (.var 0))
    (v : Value x) :
    (TargetRun k (.app (erase p) (erase x)) y ∧ Value y) ↔ k = n ∧ y = erase x := by
  have original := ((uniform d v).mpr ⟨run,rfl⟩).1.erase_exact
  constructor
  · rintro ⟨actual,done⟩
    exact final_unique actual done original (erase_value v)
  · rintro ⟨rfl,rfl⟩
    exact ⟨original,erase_value v⟩

end Koto.RecursiveFunctions.Usage.Identity
