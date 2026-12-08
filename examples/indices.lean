import Proof.Audit

/-! Universally testing a consumer at a smaller index and with more evidence. -/
namespace Koto.Examples.Indices

variable {E : Type} (extendsTo : E → E → Prop)

def Stable (P : Nat → E → Prop) : Prop :=
  ∀ n e m f, m ≤ n → extendsTo e f → P n e → P m f

def AllTests (P : Nat → E → Prop) (n : Nat) (e : E) : Prop :=
  ∀ m f, m ≤ n → extendsTo e f → P m f

theorem stable_tests (trans : ∀ a b c, extendsTo a b → extendsTo b c → extendsTo a c)
    (P : Nat → E → Prop) : Stable extendsTo (AllTests extendsTo P) := by
  intro n e m f lower more tests j g least most
  exact tests j g (Nat.le_trans least lower) (trans e f g more most)

/-- Among stable predicates this is the weakest sufficient condition for
    passing the local test, including the current world itself. -/
theorem greatest (refl : ∀ e, extendsTo e e) (P C : Nat → E → Prop)
    (stable : Stable extendsTo C) :
    (∀ n e, C n e → AllTests extendsTo P n e) ↔ (∀ n e, C n e → P n e) := by
  constructor
  · intro tests n e h
    exact tests n e h n e (Nat.le_refl _) (refl e)
  · intro localTest n e h m f lower more
    exact localTest m f (stable n e m f lower more h)

def Input (n evidence : Nat) (a b : Bool) : Prop :=
  a = b ∨ (n ≤ 1 ∧ 0 < evidence)

theorem input_stable (a b) : Stable (· ≤ ·) (fun n e => Input n e a b) := by
  intro n e m f lower more h
  rcases h with equal | ⟨small, known⟩
  · exact Or.inl equal
  · exact Or.inr ⟨Nat.le_trans lower small, Nat.lt_of_lt_of_le known more⟩

theorem input_equivalence (n e) : Equivalence (Input n e) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun eq => Or.inl eq.symm) Or.inr
  trans h k := by
    rcases h with rfl | already
    · exact k
    · exact Or.inr already

def sender (b : Bool) : Branch.Program :=
  .seq (.send (.bool b)) (.seq .close (.pure .unit))

theorem sender_typed (b) :
    Branch.Typed (sender b) ⟨[],some (.send .bool .end)⟩ ⟨.unit,⟨[],none⟩⟩ :=
  .seq .send (.seq .close .pure)

def Passes (n e : Nat) : Prop :=
  ∀ a b, Input n e a b → HandlerCut.frontier (sender a) = HandlerCut.frontier (sender b)

theorem passes_iff (n e) : Passes n e ↔ 1 < n ∨ e = 0 := by
  constructor
  · intro passes
    by_cases large : 1 < n
    · exact Or.inl large
    · cases e with
      | zero => exact Or.inr rfl
      | succ e =>
        have clash := passes true false (Or.inr ⟨by omega, Nat.zero_lt_succ e⟩)
        cases clash
  · intro enough a b input
    rcases input with rfl | ⟨small,known⟩
    · rfl
    · rcases enough with large | rfl <;> omega

/-- Separate tests along the two axes both pass. One smaller positive
    index together with one additional persistent fact exposes the send. -/
theorem mixed_corner :
    (∀ m, m ≤ 2 → Passes m 0) ∧ (∀ f, 0 ≤ f → Passes 2 f) ∧
    ¬ AllTests (· ≤ ·) Passes 2 0 := by
  refine ⟨fun m _ => (passes_iff m 0).mpr (Or.inr rfl),
    fun f _ => (passes_iff 2 f).mpr (Or.inl (by decide)), ?_⟩
  intro all
  have impossible := (passes_iff 1 1).mp (all 1 1 (by decide) (by decide))
  omega

namespace Instantiation

open RecursiveFunctions (Term Ty Typed Value SourceRun Move Step)

def callback : Ty := .arr .unit .unit
def identity : Term := .lam (.var 0)
def returns : Term := .lam .unit
def useResult (f x : Term) : Term := .app (.app f x) .unit

theorem typing_scope :
    Typed [] identity (.arr callback callback) ∧
    ¬ Typed [] identity (.arr (.var 0) callback) := by
  refine ⟨.lam (.var rfl), ?_⟩
  intro h
  cases h with
  | lam body =>
    cases body with
    | var entry => cases entry

private theorem probe_typed (input : Typed [] x callback) :
    Typed [] (useResult identity x) .unit :=
  .app (.app typing_scope.1 input) .unit

private theorem stuck_on_self (run : SourceRun cost t v) (self : Step t t) : v = t := by
  induction run with
  | nil => rfl
  | cons move _ ih =>
    obtain rfl := RecursiveFunctions.deterministic move.step self
    exact ih self

/-- The abstract variable may relate every pair of closed callback values.
    Calling the returned callback is a single, well-typed result observation. -/
theorem concrete_probe :
    Typed [] (useResult identity returns) .unit ∧
    Typed [] (useResult identity RecursiveFunctions.loop) .unit ∧
    SourceRun 2 (useResult identity returns) .unit ∧
    (∀ cost v, SourceRun cost (useResult identity RecursiveFunctions.loop) v → ¬ Value v) := by
  refine ⟨probe_typed (.lam .unit), probe_typed (RecursiveFunctions.loop_type _ _), ?_, ?_⟩
  · have first : Move 1 (useResult identity returns) (.app returns .unit) :=
      .fn (.beta .lam)
    have second : Move 1 (.app returns .unit) .unit := .beta .unit
    exact SourceRun.cons first (SourceRun.cons second .nil)
  · intro cost v run value
    cases run with
    | nil => cases value
    | cons first tail =>
      have entry : Step (useResult identity RecursiveFunctions.loop)
          (.app RecursiveFunctions.loop .unit) := .fn (.beta .recFun)
      cases RecursiveFunctions.deterministic first.step entry
      have self := RecursiveFunctions.loop_unfold (x := Term.unit) Value.unit
      have eq := stuck_on_self tail self
      exact value.no_step (eq ▸ self)

end Instantiation

#koto_audit stable_tests
#koto_audit greatest
#koto_audit input_stable
#koto_audit input_equivalence
#koto_audit sender_typed
#koto_audit passes_iff
#koto_audit mixed_corner
#koto_audit Instantiation.typing_scope
#koto_audit Instantiation.concrete_probe

end Koto.Examples.Indices
