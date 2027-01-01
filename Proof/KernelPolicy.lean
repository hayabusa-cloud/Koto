import Proof.KernelFrame

/-! Distinct elimination forms for user effects, shifts and the two
    nonterminal control operations. A policy preserves the payload and
    selects a stop or a retry before its deep resumption. -/
namespace Koto.Kernel
variable {V : Type} {I : Interface V} {P : Program V} {A B : Port V}

inductive Question where
  | user (n : Nat)
  | ask

def generic (m : Depth) (ret : Term V) (clauses : Question → Option (Clause V)) :
    Delimiter V where
  onReturn := ret
  lookup
    | .user n => (clauses (.user n)).map fun c => (m,c)
    | .ask => (clauses .ask).map fun c => (m,c)
    | _ => none

theorem generic_reserved (m : Depth) (ret : Term V) (lookup : Question → Option (Clause V))
    (i : Nat) :
    let h := generic m ret lookup
    h.lookup .blocked = none ∧ h.lookup .more = none ∧ h.lookup (.shift i) = none :=
  ⟨rfl,rfl,rfl⟩

/-- Each shift site names its own body. The parameter supplies its
    environment. The nearest reset fixes the answer and reinstalls itself. -/
def reset (site : Nat → Clause V) : Delimiter V where
  onReturn := .ret (.var 0)
  lookup
    | .shift i => some (.deep,site i)
    | _ => none

theorem reset_checked (site : Nat → Clause V)
    (result : A.result = B.result) (finish : A.finish = B.finish)
    (forward : ∀ o s, A.effects o s → (∀ i, o ≠ .shift i) → B.effects o s)
    (shifts : ∀ i s, A.effects (.shift i) s →
      Arm I (I.answer (.shift i)) s B B [I.input (.shift i)] s (site i)) :
    Handles I (reset site) A B where
  returns := by rw [result,finish]; exact .ret (.var rfl)
  forward := by
    intro o s row miss
    exact forward o s row (by rintro i rfl; contradiction)
  cuts := by
    intro o s m c row hit
    cases o <;> simp [reset] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨by simp,shifts _ _ row⟩

structure Front (V : Type) where
  done : V → V
  blocked : V → V
  more : V → V
  unit : V

inductive Policy (V : Type) where
  | report
  | yieldTo (wait : Term V)
  | backoff (wait : Term V)

def stopped (wrap : V → V) : Clause V := .stop (.ret (.map wrap (.var 0)))

def retry (unit : V) (wait : Term V) : Clause V :=
  .bind wait (.resume (.lit unit) (.ret (.var 0)))

def Policy.blocked (policy : Policy V) (f : Front V) :=
  match policy with
  | .report => stopped f.blocked
  | .yieldTo wait | .backoff wait => retry f.unit wait

def Policy.delimiter (policy : Policy V) (f : Front V) : Delimiter V where
  onReturn := .ret (.map f.done (.var 0))
  lookup
    | .blocked => some (.deep,policy.blocked f)
    | .more => some (.deep,stopped f.more)
    | _ => none

/-- A wait is closed over the payload and must restore the input at
    which the continuation will run. Its effect row remains explicit. -/
def Policy.accepts (policy : Policy V) (I : Interface V) (f : Front V)
    (s : Sequence.State) (B : Port V) : Prop :=
  match policy with
  | .report => s = B.finish ∧ ∀ v, I.input .blocked v → B.result (f.blocked v)
  | .yieldTo wait | .backoff wait =>
    I.answer .blocked f.unit ∧ ∃ R, Typed I [] B.effects s wait R s

theorem Policy.blocked_checked {policy : Policy V} {f : Front V} (accept : policy.accepts I f s B) :
    Arm I (I.answer .blocked) s B B [I.input .blocked] s (policy.blocked f) := by
  cases policy with
  | report =>
    obtain ⟨rfl,wrap⟩ := accept
    exact .stop rfl (.ret (.map (.var rfl) wrap))
  | yieldTo wait | backoff wait =>
    obtain ⟨unit,_,body⟩ := accept
    exact .bind (body.append [I.input .blocked]) (.resume (.lit unit) (.ret (.var rfl)))

theorem Policy.checked (policy : Policy V) (f : Front V)
    (finish : A.finish = B.finish)
    (done : ∀ v, A.result v → B.result (f.done v))
    (forward : ∀ o s, A.effects o s → o ≠ .blocked → o ≠ .more → B.effects o s)
    (more : ∀ s, A.effects .more s →
      s = B.finish ∧ ∀ v, I.input .more v → B.result (f.more v))
    (blocked : ∀ s, A.effects .blocked s → policy.accepts I f s B) :
    Handles I (policy.delimiter f) A B where
  returns := by rw [finish]; exact .ret (.map (.var rfl) done)
  forward := by
    intro o s row miss
    exact forward o s row (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  cuts := by
    intro o s m c row hit
    cases o <;> simp [delimiter] at hit
    · obtain ⟨rfl,rfl⟩ := hit
      exact ⟨by simp,blocked_checked (blocked s row)⟩
    · obtain ⟨rfl,rfl⟩ := hit
      obtain ⟨rfl,wrap⟩ := more s row
      exact ⟨by simp,.stop rfl (.ret (.map (.var rfl) wrap))⟩

/-- No possible answer is needed to detect a missing release or close. -/
theorem stop_requires_identity (h : Handles I delimiter A B)
    (row : A.effects o s) (hit : delimiter.lookup o = some (m,.stop p)) :
    s = (m.select A B).finish := by
  cases (h.cuts _ _ _ _ row hit).2 with
  | stop eq _ => exact eq

theorem policy_more_identity {policy : Policy V} {f : Front V} (h : Handles I (policy.delimiter f) A B)
    (row : A.effects .more s) : s = B.finish :=
  stop_requires_identity (m := .deep) (p := .ret (.map f.more (.var 0))) h row rfl

end Koto.Kernel
