import Proof.SourceBody

/-! Clause syntax has one live continuation. Its suffix is an ordinary
    body and cannot refer to the spent continuation. A reset gives the
    clause the outside port. A shallow handler gives it the inside port. -/
namespace Koto.SourceEntry
open Kernel
open Sequence (State)
variable {V : Type}

/-- Check a body at a declared interface. The effects may be widened,
    while the answer and final state are exact. -/
def AtPort (I : Interface V) (Γ : Context V) (s : State) (p : Body V) (Z : Port V) :=
  ∃ d, Derive I Γ s p ⟨d,Z.result,Z.finish⟩ ∧ Sub d Z.effects

theorem AtPort.lower {I : Interface V} {Z : Port V} (h : AtPort I Γ s p Z) :
    Typed I Γ Z.effects s p.lower Z.result Z.finish := by
  obtain ⟨_,d,ext⟩ := h
  exact d.lower.weaken ext

inductive ClauseBody (V : Type) where
  | stop (p : Body V)
  | resume (answer : Atom V) (tail : Body V)
  | bind (p : Body V) (q : ClauseBody V)
  | branch (b : V → Bool) (a : Atom V) (p q : ClauseBody V)

def ClauseBody.lower : ClauseBody V → Clause V
  | .stop p => .stop p.lower
  | .resume a p => .resume a p.lower
  | .bind p q => .bind p.lower q.lower
  | .branch b a p q => .branch b a p.lower q.lower

inductive ClauseType (I : Interface V) (A : SortOf V) (s : State) (Z B : Port V) :
    Context V → State → ClauseBody V → Prop where
  | stop : s = Z.finish → AtPort I Γ t p B → ClauseType I A s Z B Γ t (.stop p)
  | resume : Has Γ a A → AtPort I (Z.result :: Γ) Z.finish p B →
      ClauseType I A s Z B Γ s (.resume a p)
  | bind : Derive I Γ t p X → Sub X.effects B.effects →
      ClauseType I A s Z B (X.result :: Γ) X.finish q →
      ClauseType I A s Z B Γ t (.bind p q)
  | branch : Has Γ a T → ClauseType I A s Z B Γ t p → ClauseType I A s Z B Γ t q →
      ClauseType I A s Z B Γ t (.branch b a p q)

theorem ClauseType.lower {I : Interface V} (d : ClauseType I A s Z B Γ t c) :
    Arm I A s Z B Γ t c.lower := by
  induction d with
  | stop same h => exact .stop same h.lower
  | resume a tail => exact .resume a tail.lower
  | bind p ext _ ih => exact .bind (p.lower.weaken ext) ih
  | branch a _ _ ih jh => exact .branch a ih jh

inductive Retry (V : Type) where
  | report
  | yieldTo (p : Body V)
  | backoff (p : Body V)

def Retry.lower : Retry V → Policy V
  | .report => .report
  | .yieldTo p => .yieldTo p.lower
  | .backoff p => .backoff p.lower

def Retry.accepts (I : Interface V) (f : Front V) (s : State) (B : Port V) : Retry V → Prop
  | .report => s = B.finish ∧ ∀ v, I.input .blocked v → B.result (f.blocked v)
  | .yieldTo p | .backoff p =>
    I.answer .blocked f.unit ∧ ∃ R, AtPort I [] s p ⟨B.effects,R,s⟩

theorem Retry.checked {I : Interface V} {r : Retry V} (ok : r.accepts I f s B) :
    r.lower.accepts I f s B := by
  cases r with
  | report => exact ok
  | yieldTo | backoff =>
    obtain ⟨unit,R,wait⟩ := ok
    exact ⟨unit,R,wait.lower⟩

inductive Boundary (V : Type) where
  | handler (m : Depth) (ret : Body V) (cases : Question → Option (ClauseBody V))
  | reset (cases : Nat → ClauseBody V)
  | policy (r : Retry V) (f : Front V)

def Boundary.lower : Boundary V → Delimiter V
  | .handler m ret arms => generic m ret.lower (fun q => (arms q).map ClauseBody.lower)
  | .reset arms => Kernel.reset (fun i => (arms i).lower)
  | .policy r f => r.lower.delimiter f

def questions (arms : Question → Option (ClauseBody V)) : Op → Option (ClauseBody V)
  | .user i => arms (.user i)
  | .ask => arms .ask
  | _ => none

inductive Covers (I : Interface V) (X Y : Port V) : Boundary V → Prop where
  | handler (m : Depth) (ret : Body V) (arms : Question → Option (ClauseBody V)) :
      AtPort I [X.result] X.finish ret Y →
      (∀ o s, X.effects o s → questions arms o = none → Y.effects o s) →
      (∀ o s c, X.effects o s → questions arms o = some c →
        (m = .shallow → Sub X.effects Y.effects) ∧
        ClauseType I (I.answer o) s (m.select X Y) Y [I.input o] s c) →
      Covers I X Y (.handler m ret arms)
  | reset (arms : Nat → ClauseBody V) : X.result = Y.result → X.finish = Y.finish →
      (∀ o s, X.effects o s → (∀ i, o ≠ .shift i) → Y.effects o s) →
      (∀ i s, X.effects (.shift i) s →
        ClauseType I (I.answer (.shift i)) s Y Y [I.input (.shift i)] s (arms i)) →
      Covers I X Y (.reset arms)
  | policy (r : Retry V) (f : Front V) : X.finish = Y.finish →
      (∀ v, X.result v → Y.result (f.done v)) →
      (∀ o s, X.effects o s → o ≠ .blocked → o ≠ .more → Y.effects o s) →
      (∀ s, X.effects .more s →
        s = Y.finish ∧ ∀ v, I.input .more v → Y.result (f.more v)) →
      (∀ s, X.effects .blocked s → r.accepts I f s Y) →
      Covers I X Y (.policy r f)

theorem Covers.lower {I : Interface V} (d : Covers I X Y h) : Handles I h.lower X Y := by
  cases d with
  | reset arms a b f k =>
    exact reset_checked _ a b f fun i s row => (k i s row).lower
  | policy r f eq ret forward more blocked =>
    exact Policy.checked r.lower f eq ret forward more fun s row =>
      Retry.checked (r := r) (blocked s row)
  | handler m ret arms returns forward covers =>
    have lookup (o : Op) :
        (Boundary.handler m ret arms).lower.lookup o =
          (questions arms o).map (fun c => (m,c.lower)) := by
      cases o <;> simp [Boundary.lower,generic,questions,Function.comp_def]
    refine ⟨returns.lower,?_,?_⟩
    · intro o s row miss
      rw [lookup] at miss
      exact forward o s row (by simpa using miss)
    · intro o s mode c row hit
      rw [lookup] at hit
      obtain ⟨source,present,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      obtain ⟨pass,typed⟩ := covers o s source row present
      exact ⟨pass,typed.lower⟩

/-- Named definitions can be mutually recursive. Check each at its
    declared interface, with just the method argument in scope. -/
structure Definitions (V : Type) where
  method : Nat → Body V
  boundary : Nat → Boundary V
  pureValue : RecursiveFunctions.Term → V
  reply : Sequence.Action → Bool → V

def Definitions.lower (D : Definitions V) : Program V :=
  ⟨fun i => (D.method i).lower,fun i => (D.boundary i).lower,D.pureValue,D.reply⟩

structure WellFormed (I : Interface V) (D : Definitions V) : Prop where
  method : ∀ i, AtPort I [(I.fn i).input] (I.fn i).start (D.method i)
    ⟨(I.fn i).effects,(I.fn i).result,(I.fn i).finish⟩
  boundary : ∀ h, Covers I (I.region h).inside (I.region h).outside (D.boundary h)
  pureValue : ∀ v τ, RecursiveFunctions.Value v → RecursiveFunctions.Typed [] v τ →
    I.eval τ (D.pureValue v)
  reply : ∀ a b, I.reply a (D.reply a b)

theorem WellFormed.checked {I : Interface V} {D : Definitions V}
    (wf : WellFormed I D) : Checked I D.lower :=
  ⟨fun i => (wf.method i).lower,fun h => (wf.boundary h).lower,wf.pureValue,wf.reply⟩

end Koto.SourceEntry
