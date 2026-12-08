import Proof.RecursionErasure

/-! Compatibility of the endpoint outcome join with the value relation on its
    failure payloads. The input relation may change at an abstract type. -/
namespace Koto.OutcomeJoin

structure Algebra (E : Type) where
  merge : E → E → E
  idem (a : E) : merge a a = a
  comm (a b : E) : merge a b = merge b a
  assoc (a b c : E) : merge (merge a b) c = merge a (merge b c)

inductive Outcome (E : Type) where
  | ok | wouldBlock | errMore | fail (error : E)
  deriving DecidableEq

/-- Only a strict policy needs a least failure payload. -/
inductive Conflict (alg : Algebra E) where
  | defer | progress
  | strict (least : E) (below : ∀ e, alg.merge least e = e)

def Conflict.result {alg : Algebra E} : Conflict alg → Outcome E
  | .defer => .wouldBlock
  | .progress => .errMore
  | .strict least _ => .fail least

def join (alg : Algebra E) (policy : Conflict alg) : Outcome E → Outcome E → Outcome E
  | .ok, b => b
  | a, .ok => a
  | .fail a, .fail b => .fail (alg.merge a b)
  | .fail a, _ | _, .fail a => .fail a
  | .wouldBlock, .errMore | .errMore, .wouldBlock => policy.result
  | .wouldBlock, .wouldBlock => .wouldBlock
  | .errMore, .errMore => .errMore

theorem join_idem (alg : Algebra E) (p : Conflict alg) (a : Outcome E) :
    join alg p a a = a := by cases a <;> simp [join, alg.idem]

theorem join_comm (alg : Algebra E) (p : Conflict alg) (a b : Outcome E) :
    join alg p a b = join alg p b a := by cases a <;> cases b <;> simp [join, alg.comm]

theorem join_assoc (alg : Algebra E) (p : Conflict alg) (a b c : Outcome E) :
    join alg p (join alg p a b) c = join alg p a (join alg p b c) := by
  cases p with
  | defer | progress => cases a <;> cases b <;> cases c <;> simp [join, Conflict.result, alg.assoc]
  | strict least below =>
    have right (e : E) : alg.merge e least = e := (alg.comm e least).trans (below e)
    cases a <;> cases b <;> cases c <;> simp [join, Conflict.result, alg.assoc, below, right]

/-- Failure is the only outcome whose value relation depends on the payload. -/
inductive Related (R : A → B → Prop) : Outcome A → Outcome B → Prop where
  | ok : Related R .ok .ok
  | wouldBlock : Related R .wouldBlock .wouldBlock
  | errMore : Related R .errMore .errMore
  | fail : R a b → Related R (.fail a) (.fail b)

def Preserves (R : A → B → Prop) (left : A → A → A) (right : B → B → B) : Prop :=
  ∀ ⦃a x b y⦄, R a x → R b y → R (left a b) (right x y)

/-- These two tests are necessary as well as sufficient, even when the two
    executions use different payload types or implementations. -/
theorem related_join_iff (R : A → B → Prop) (left : Algebra A) (right : Algebra B)
    (p : Conflict left) (q : Conflict right) :
    Preserves (Related R) (join left p) (join right q) ↔
      Preserves R left.merge right.merge ∧ Related R p.result q.result := by
  constructor
  · intro h
    constructor
    · intro a x b y ha hb
      have hf := h (.fail ha) (.fail hb)
      cases hf with | fail rel => exact rel
    · exact h .wouldBlock .errMore
  · rintro ⟨payload, mixed⟩ a x b y ha hb
    cases ha <;> cases hb <;> first
      | exact mixed
      | exact .fail (payload ‹_› ‹_›)
      | constructor <;> assumption

def Outcome.map (f : A → B) : Outcome A → Outcome B
  | .ok => .ok
  | .wouldBlock => .wouldBlock
  | .errMore => .errMore
  | .fail e => .fail (f e)

private theorem related_map (f : A → B) (a : Outcome A) (b : Outcome B) :
    Related (fun x y => f x = y) a b ↔ a.map f = b := by
  constructor
  · intro h
    cases h <;> simp_all [Outcome.map]
  · rintro rfl
    cases a <;> constructor <;> rfl

/-- A change of payload representation preserves every finite batch exactly
    when it preserves payload merge and the outcome selected for mixed control.
    A batch of two reports detects every failure of either condition. -/
theorem map_batches_iff (f : A → B) (left : Algebra A) (right : Algebra B)
    (p : Conflict left) (q : Conflict right) :
    (∀ xs : List (Outcome A), (xs.foldl (join left p) .ok).map f =
      (xs.map (Outcome.map f)).foldl (join right q) .ok) ↔
    (∀ a b, f (left.merge a b) = right.merge (f a) (f b)) ∧ p.result.map f = q.result := by
  constructor
  · intro batch
    constructor
    · intro a b
      exact Outcome.fail.inj (batch [.fail a, .fail b])
    · exact batch [.wouldBlock, .errMore]
  · rintro ⟨payload, mixed⟩ xs
    have compat := (related_join_iff (fun x y => f x = y) left right p q).mpr
      ⟨fun {_ _ _ _} ea eb => ea ▸ eb ▸ payload _ _, (related_map ..).mpr mixed⟩
    have fold (acc : Outcome A) : (xs.foldl (join left p) acc).map f =
        (xs.map (Outcome.map f)).foldl (join right q) (acc.map f) := by
      induction xs generalizing acc with
      | nil => rfl
      | cons x tail ih =>
        have step := (related_map ..).mp (compat ((related_map f acc _).mpr rfl)
          ((related_map f x _).mpr rfl))
        simpa only [List.foldl_cons, List.map_cons, ← step] using ih (join left p acc x)
    exact fold .ok

/-- A join for an unconstrained abstract payload cannot be commutative and
    preserve even the graph of Boolean negation at every instantiation. -/
theorem no_uniform_bool (f : Bool → Bool → Bool) (comm : ∀ a b, f a b = f b a) :
    ¬ Preserves (fun a b => b = !a) f f := by
  intro h
  have flip : f true false = !(f false true) :=
    h (a := false) (x := true) (b := true) (y := false) rfl rfl
  rw [comm true false] at flip
  cases e : f false true <;> simp [e] at flip

namespace Source
open RecursiveFunctions

/-- This operation is lawful on any decidable syntax carrier, including
    every closed value of the callback type. -/
def flat [DecidableEq E] (top : E) : Algebra E where
  merge a b := if a = b then a else top
  idem _ := by simp
  comm _ _ := by grind
  assoc _ _ _ := by grind

abbrev Callback := { f : Term // Value f ∧ Typed [] f (.arr .unit .unit) }
def constant : Callback := ⟨.lam .unit, .lam, .lam .unit⟩
def identityFn : Callback := ⟨.lam (.var 0), .lam, .lam (.var rfl)⟩
def diverge : Callback := ⟨loop, .recFun, loop_type _ _⟩

def Returns (f : Callback) (arg : Term) (n : Nat) :=
  TargetRun n (.app f.val arg) .unit

private theorem unit_value {x : Term} (v : Value x) (ty : Typed [] x .unit) : x = .unit := by
  cases v <;> cases ty <;> simp_all

private theorem one_step {fn : Term} (st : Step (.app fn .unit) .unit) :
    TargetRun n (.app fn .unit) .unit ↔ n = 1 := by
  constructor
  · intro run
    cases run with
    | cons s rest =>
      cases deterministic s st
      cases rest with
      | nil => rfl
      | cons next _ => exact False.elim (Value.unit.no_step next)
  · rintro rfl
    exact TargetRun.cons st .nil

private theorem same_after_loop {x y : Term} (run : TargetRun n x y) :
    Step x x → y = x := by
  induction run with
  | nil => exact fun _ => rfl
  | cons first _ ih =>
    intro st
    cases deterministic first st
    exact ih st

/-- Every closed Unit input gives the same exact call count and return for
    the two callback values. -/
theorem same_calls {x : Term} (v : Value x) (ty : Typed [] x .unit) (n : Nat) :
    Returns constant x n ↔ Returns identityFn x n := by
  cases unit_value v ty
  exact (one_step (.beta (e := .unit) Value.unit)).trans
    (one_step (.beta (e := .var 0) Value.unit)).symm

/-- Replacing the first callback by an equivalent one changes a return
    into divergence when the payload join inspects syntax. -/
theorem distinguishes_callbacks :
    Returns ((flat diverge).merge constant constant) .unit 1 ∧
    ∀ n, ¬ Returns ((flat diverge).merge identityFn constant) .unit n := by
  constructor
  · change Returns constant .unit 1
    exact TargetRun.cons (.beta (e := .unit) Value.unit) .nil
  · intro n run
    change TargetRun n (.app loop .unit) .unit at run
    have impossible := same_after_loop run (loop_unfold Value.unit)
    cases impossible

end Source
end Koto.OutcomeJoin
