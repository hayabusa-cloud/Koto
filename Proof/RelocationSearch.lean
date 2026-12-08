import Proof.BehavioralRelocation
import Std.Data.DHashMap
import Std.Data.TreeMap.Lemmas

/-! Ordered relocation on the product of two finite endpoint graphs. -/
namespace Koto.RelocationSearch

open Branch (Code Program Represents)
open BehavioralRelocation (Site children destinationAt firstChoice)
open HandlerCut (frontier)
open EndpointBehavior (normal)

private structure Summary where
  agrees : Bool
  rows : Std.TreeMap Nat Nat

private structure Correct (old new : Code) (s : Site) (res : Summary) : Prop where
  agrees : res.agrees = true ↔ normal s.old.body = normal s.new.body
  row : ∀ pc n, s.old.body.depth ≤ n →
    res.rows[pc]? = firstChoice old new (destinationAt pc) n s

private structure ChildrenCorrect (old new : Code) (xs : List Site) (res : Summary) : Prop where
  agrees : res.agrees = true ↔ ∀ s ∈ xs, normal s.old.body = normal s.new.body
  row : ∀ pc n, (∀ s ∈ xs, s.old.body.depth ≤ n) →
    res.rows[pc]? = xs.findSome? (firstChoice old new (destinationAt pc) n)

private abbrev Entry (old new : Code) (key : Nat × Nat) :=
  { r : Summary // ∀ (p q : Program), Represents old key.1 p → Represents new key.2 q →
    Correct old new ⟨⟨key.1,p⟩,⟨key.2,q⟩⟩ r }

private abbrev Cache (old new : Code) := Std.DHashMap (Nat × Nat) (Entry old new)

-- A union keeps the right operand's binding for a repeated key. Visit the
-- earlier child first and give its rows precedence when combining the two.
private def siblings (old new : Code) : (xs : List Site) →
    (∀ s ∈ xs, StateM (Cache old new) {r // Correct old new s r}) →
    StateM (Cache old new) {r // ChildrenCorrect old new xs r}
  | [], _ => pure ⟨⟨true,∅⟩, by constructor <;> simp⟩
  | s :: rest, visit => do
    let ⟨first,h⟩ ← visit s (by simp)
    let ⟨later,t⟩ ← siblings old new rest (fun c mem => visit c (.tail s mem))
    return ⟨⟨first.agrees && later.agrees, later.rows ∪ first.rows⟩, by
      constructor
      · simp [h.agrees, t.agrees]
      · intro pc n bound
        rw [Std.TreeMap.getElem?_union, h.row pc n (bound _ (by simp)),
          t.row pc n (fun c m => bound c (.tail s m)), List.findSome?_cons]
        cases firstChoice old new (destinationAt pc) n s <;> rfl⟩

private def finish (s : Site) (subs : Summary) : Summary :=
  let equal := decide (frontier s.old.body = frontier s.new.body) && subs.agrees
  ⟨equal, if equal then subs.rows.insert s.old.pc s.new.pc else subs.rows⟩

private theorem finish_correct (left : Represents old s.old.pc s.old.body)
    (right : Represents new s.new.pc s.new.body)
    (sub : ChildrenCorrect old new (children old new s) subs) :
    Correct old new s (finish s subs) := by
  have eq : (decide (frontier s.old.body = frontier s.new.body) && subs.agrees) = true ↔
      normal s.old.body = normal s.new.body := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, sub.agrees] using
      (BehavioralRelocation.normal_iff_children left right).symm
  refine ⟨eq, ?_⟩
  intro pc n bound
  have below (c) (mem : c ∈ children old new s) : c.old.body.depth ≤ n-1 := by
    have := BehavioralRelocation.child_smaller mem
    omega
  have unfoldChoice : firstChoice old new (destinationAt pc) n s =
      (destinationAt pc s).or ((children old new s).findSome?
        (firstChoice old new (destinationAt pc) (n-1))) := by
    cases n with
    | succ => rfl
    | zero =>
      have empty : children old new s = [] := List.eq_nil_iff_forall_not_mem.mpr fun c mem => by
        have := BehavioralRelocation.child_smaller mem
        omega
      simp [firstChoice,empty]
  rw [unfoldChoice, ← sub.row pc (n-1) below]
  by_cases same : normal s.old.body = normal s.new.body
  · have yes := eq.mpr same
    by_cases atPC : s.old.pc = pc
    · simp [finish,yes,destinationAt,same,atPC]
    · simp [finish,yes,destinationAt,same,atPC,Std.TreeMap.getElem?_insert]
  · have no := mt eq.mp same
    simp [finish,no,destinationAt,same]

private def search (old new : Code) (s : Site) (left : Represents old s.old.pc s.old.body)
    (right : Represents new s.new.pc s.new.body) :
    StateM (Cache old new) {r // Correct old new s r} := do
  let key := (s.old.pc,s.new.pc)
  if let some hit := (← get).get? key then
    return ⟨hit.val,hit.property _ _ left right⟩
  let ⟨subs,h⟩ ← siblings old new (children old new s) fun child mem =>
    have path : BehavioralRelocation.Path old new s child := .step mem .here
    let ⟨l,r⟩ := path.cuts left right
    search old new child l r
  let result := finish s subs
  have ok : Correct old new s result := finish_correct left right h
  have saved : Entry old new key := ⟨result, by
    intro p q l r
    cases EndpointReplacement.unique_residual left l
    cases EndpointReplacement.unique_residual right r
    exact ok⟩
  modify fun cache => cache.insert key saved
  return ⟨result,ok⟩
termination_by s.old.body.depth
decreasing_by exact BehavioralRelocation.child_smaller mem

/-- Each reachable pair of addresses has one pair of represented residuals.
    Reuse its answers at every incoming edge. -/
def table (left : Represents old 0 p) (right : Represents new 0 q) : List (Option Nat) :=
  let found := (search old new (BehavioralRelocation.entry p q) left right).run' ∅
  (List.range old.length).map fun pc => found.val.rows[pc]?

/-- Agreement includes the specific first destination and every missing row. -/
theorem table_eq (left : Represents old 0 p) (right : Represents new 0 q) :
    table left right = BehavioralRelocation.table old new p q := by
  apply List.ext_getElem?
  intro pc
  by_cases bound : pc < old.length
  · rw [BehavioralRelocation.table_first old new p q pc bound]
    simpa [table,bound] using congrArg some
      (((search old new (BehavioralRelocation.entry p q) left right).run' ∅).property.row
        pc p.depth (Nat.le_refl _))
  · simp [table,BehavioralRelocation.table,bound]

end Koto.RelocationSearch
