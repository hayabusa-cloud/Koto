import Proof.RecursiveFunctions

/-! Exact call cost for erasing polymorphism in the unrestricted recursive core.
    A function application costs one. Type application and context motion are
    free. Every erased step is realized after finitely many source steps. -/
namespace Koto.RecursiveFunctions

def erase : Term → Term
  | .var i => .var i
  | .unit => .unit
  | .lam e => .lam (erase e)
  | .recFun e => .recFun (erase e)
  | .app f x => .app (erase f) (erase x)
  | .tabs e | .inst e => erase e

theorem erase_value (h : Value e) : Value (erase e) := by
  induction h <;> first | constructor | assumption

theorem erase_rename (e : Term) (r : Nat → Nat) : erase (e.rename r) = (erase e).rename r := by
  induction e generalizing r <;> simp_all [erase, Term.rename]

theorem erase_sub (e : Term) (s : Nat → Term) : erase (e.sub s) = (erase e).sub (erase ∘ s) := by
  have lift (q : Nat → Term) : erase ∘ Term.liftSub q = Term.liftSub (erase ∘ q) := by
    funext i
    cases i <;> simp [Term.liftSub, erase, erase_rename]
  induction e generalizing s <;> simp_all [erase, Term.sub]

private theorem erase_push (v : Term) (s : Nat → Term) :
    erase ∘ Term.push v s = Term.push (erase v) (erase ∘ s) := by
  funext i
  cases i <;> rfl

/-- A labelled source step. The underlying relation is exactly `Step`. -/
inductive Move : Nat → Term → Term → Prop where
  | beta : Value v → Move 1 (.app (.lam e) v) (e.sub (Term.push v Term.var))
  | call : Value v → Move 1 (.app (.recFun e) v)
      (e.sub (Term.push v (Term.push (.recFun e) Term.var)))
  | typeBeta : Value v → Move 0 (.inst (.tabs v)) v
  | fn : Move c f g → Move c (.app f x) (.app g x)
  | arg : Value f → Move c x y → Move c (.app f x) (.app f y)
  | typeFn : Move c f g → Move c (.inst f) (.inst g)

theorem Move.step (h : Move c e e') : Step e e' := by
  induction h <;> constructor <;> assumption

theorem Step.label (h : Step e e') : ∃ c, Move c e e' := by
  induction h with
  | beta v => exact ⟨_, .beta v⟩
  | call v => exact ⟨_, .call v⟩
  | typeBeta v => exact ⟨_, .typeBeta v⟩
  | fn _ ih => obtain ⟨c,h⟩ := ih; exact ⟨c,.fn h⟩
  | arg v _ ih => obtain ⟨c,h⟩ := ih; exact ⟨c,.arg v h⟩
  | typeFn _ ih => obtain ⟨c,h⟩ := ih; exact ⟨c,.typeFn h⟩

theorem Move.simulates (h : Move c e e') :
    (c = 0 ∧ erase e = erase e' ∧ sizeOf e' < sizeOf e) ∨
    (c = 1 ∧ Step (erase e) (erase e')) := by
  induction h with
  | beta v =>
    right
    simp only [erase, erase_sub, erase_push]
    exact ⟨trivial, .beta (erase_value v)⟩
  | call v =>
    right
    simp only [erase, erase_sub, erase_push]
    exact ⟨trivial, .call (erase_value v)⟩
  | typeBeta _ => exact .inl ⟨rfl, rfl, by simp +arith⟩
  | fn _ ih =>
    rcases ih with ⟨rfl,he,hs⟩ | ⟨rfl,s⟩
    · exact .inl ⟨rfl, by simp [erase, he], by simp +arith; omega⟩
    · exact .inr ⟨rfl, .fn s⟩
  | arg v _ ih =>
    rcases ih with ⟨rfl,he,hs⟩ | ⟨rfl,s⟩
    · exact .inl ⟨rfl, by simp [erase, he], by simp +arith; omega⟩
    · exact .inr ⟨rfl, .arg (erase_value v) s⟩
  | typeFn _ ih =>
    rcases ih with ⟨rfl,he,hs⟩ | ⟨rfl,s⟩
    · exact .inl ⟨rfl, he, by simp +arith; omega⟩
    · exact .inr ⟨rfl,s⟩

inductive SourceRun : Nat → Term → Term → Prop where
  | nil : SourceRun 0 e e
  | cons : Move c e m → SourceRun n m z → SourceRun (c + n) e z

inductive TargetRun : Nat → Term → Term → Prop where
  | nil : TargetRun 0 e e
  | cons : Step e m → TargetRun n m z → TargetRun (n + 1) e z

theorem SourceRun.erase_exact (h : SourceRun n e z) : TargetRun n (erase e) (erase z) := by
  induction h with
  | nil => exact .nil
  | cons step _ ih =>
    rcases step.simulates with ⟨rfl,he,_⟩ | ⟨rfl,he⟩
    · simpa [he] using ih
    · simpa [Nat.add_comm] using TargetRun.cons he ih

theorem SourceRun.append (a : SourceRun n e m) (b : SourceRun k m z) : SourceRun (n+k) e z := by
  induction a with
  | nil => simpa using b
  | cons h _ ih => simpa [Nat.add_assoc] using SourceRun.cons h (ih b)

theorem SourceRun.typed (a : SourceRun n e m) (h : Typed ctx e t) : Typed ctx m t := by
  induction a with
  | nil => exact h
  | cons step _ ih => exact ih (preservation step.step h)

/-- Every target call can be matched; a chain of erased source steps decreases
    source syntax size strictly, even when the program contains general recursion. -/
theorem reflect_step (e : Term) (h : Typed [] e t) (s : Step (erase e) y) :
    ∃ z, SourceRun 1 e z ∧ erase z = y := by
  rcases progress h with v | ⟨m,st⟩
  · exact False.elim ((erase_value v).no_step s)
  · obtain ⟨c,move⟩ := st.label
    rcases move.simulates with ⟨rfl,eq,smaller⟩ | ⟨rfl,hstep⟩
    · obtain ⟨z,run,he⟩ := reflect_step m (preservation st h) (eq ▸ s)
      exact ⟨z, SourceRun.cons move run, he⟩
    · exact ⟨m, SourceRun.cons move .nil, deterministic hstep s⟩
termination_by sizeOf e

theorem reflect_run (h : Typed [] e t) (r : TargetRun n (erase e) y) :
    ∃ z, SourceRun n e z ∧ erase z = y := by
  generalize eq : erase e = x at r
  induction r generalizing e with
  | nil => exact ⟨e,.nil,eq⟩
  | cons step _ ih =>
    obtain ⟨m,a,hm⟩ := reflect_step e h (eq ▸ step)
    obtain ⟨z,b,hz⟩ := ih (a.typed h) hm
    exact ⟨z, by simpa [Nat.add_comm] using a.append b, hz⟩

theorem cost_exact (h : Typed [] e t) :
    TargetRun n (erase e) y ↔ ∃ z, SourceRun n e z ∧ erase z = y :=
  ⟨reflect_run h, fun ⟨_,r,eq⟩ => eq ▸ r.erase_exact⟩

/-- A target value can have a finite administrative tail at the source. -/
theorem reflect_value (e : Term) (h : Typed [] e t) (v : Value (erase e)) :
    ∃ z, SourceRun 0 e z ∧ Value z ∧ erase z = erase e := by
  rcases progress h with done | ⟨m,st⟩
  · exact ⟨e,.nil,done,rfl⟩
  · obtain ⟨c,move⟩ := st.label
    rcases move.simulates with ⟨rfl,eq,smaller⟩ | ⟨_,hstep⟩
    · obtain ⟨z,run,value,he⟩ := reflect_value m (preservation st h) (eq ▸ v)
      exact ⟨z,SourceRun.cons move run,value,he.trans eq.symm⟩
    · exact False.elim (v.no_step hstep)
termination_by sizeOf e

theorem returns_exact (h : Typed [] e t) :
    (TargetRun n (erase e) y ∧ Value y) ↔
    ∃ z, SourceRun n e z ∧ Value z ∧ erase z = y := by
  constructor
  · rintro ⟨r,v⟩
    obtain ⟨m,a,eq⟩ := reflect_run h r
    obtain ⟨z,b,vz,hz⟩ := reflect_value m (a.typed h) (eq ▸ v)
    exact ⟨z,by simpa using a.append b,vz,hz.trans eq⟩
  · rintro ⟨z,r,v,rfl⟩
    exact ⟨r.erase_exact,erase_value v⟩

end Koto.RecursiveFunctions
