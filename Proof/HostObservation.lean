import Proof.Core

/-! The iox classification boundary. The two predicate answers describe
    the Go errors.Is calls when reached. The failure identity is preserved. -/
namespace Koto.HostObservation

open Sequence

structure ErrorReport where
  id : Nat
  wouldBlock : Bool
  more : Bool

inductive Test where
  | nilError | wouldBlock | more
  deriving DecidableEq, Repr

def Test.holds : Test → Option ErrorReport → Bool
  | .nilError, e => e.isNone
  | .wouldBlock, some e => e.wouldBlock
  | .more, some e => e.more
  | _, none => false

inductive Label where
  | ok | wouldBlock | more | failure
  deriving DecidableEq, Repr

/-- The decision list has the same short-circuit order as a Go chain of
    single-return conditionals followed by a return. -/
def dispatch (fallback : Label) : List (Test × Label) → Option ErrorReport → Label
  | [], _ => fallback
  | (test,label) :: rest, e => if test.holds e then label else dispatch fallback rest e

def classifier :=
  dispatch .failure [(.nilError,.ok), (.wouldBlock,.wouldBlock), (.more,.more)]

inductive Classified : Option ErrorReport → Label → Prop where
  | ok : Classified none .ok
  | block : e.wouldBlock = true → Classified (some e) .wouldBlock
  | more : e.wouldBlock = false → e.more = true → Classified (some e) .more
  | failure : e.wouldBlock = false → e.more = false → Classified (some e) .failure

theorem classify_iff (e : Option ErrorReport) (l : Label) :
    classifier e = l ↔ Classified e l := by
  constructor
  · rintro rfl
    cases e with
    | none => exact .ok
    | some e =>
      cases hb : e.wouldBlock <;> cases hm : e.more <;>
        simp [classifier, dispatch, Test.holds, hb, hm] <;> solve_by_elim [Classified.block,
          Classified.more, Classified.failure]
  · intro h
    cases h <;> simp_all [classifier, dispatch, Test.holds]

def observe (count : Int64) (e : Option ErrorReport) : Option Observation := do
  if count < 0 then none else
    let c ← match classifier e with
      | .ok => some Control.ok
      | .wouldBlock => some .wouldBlock
      | .more => some .errMore
      | .failure => e.map fun err => .fail err.id
    some ⟨count.toInt.toNat,c⟩

def meaning : Option ErrorReport → Control
  | none => .ok
  | some e => if e.wouldBlock then .wouldBlock else if e.more then .errMore else .fail e.id

theorem observe_exact (n : Int64) (e : Option ErrorReport) (hn : 0 ≤ n) :
    observe n e = some ⟨n.toInt.toNat, meaning e⟩ := by
  cases e with
  | none =>
    simp [observe, meaning, classifier, dispatch, Test.holds, Int64.not_lt.mpr hn]
  | some e =>
    cases hb : e.wouldBlock <;> cases hm : e.more <;>
      simp [observe, meaning, classifier, dispatch, Test.holds, hb, hm, Int64.not_lt.mpr hn]

theorem count_exact (n : Int64) (e : Option ErrorReport) :
    (∃ c, observe n e = some ⟨n.toInt.toNat,c⟩) ↔ 0 ≤ n := by
  constructor
  · rintro ⟨c,h⟩
    by_cases hn : n < 0
    · simp [observe, hn] at h
    · exact Int64.not_lt.mp hn
  · intro hn
    exact ⟨_,observe_exact n e hn⟩

end Koto.HostObservation
