import Regroup
import Rendezvous

namespace Koto.Port.Tournament.Regroup
open Koto.Port.Rendezvous

-- These are paired exchanges inside the two trees. The table sockets have
-- their own issue, completion and settlement records.
structure Hop where
  parent : Nat
  child : Nat
  right : Bool
  rank : Nat
  deriving DecidableEq, Lean.FromJson, Lean.ToJson, Repr

def Hop.ends (h : Hop) := (h.parent,h.child)

inductive Phase where
  | bid
  | award (rank : Nat)

def Group.plan (p : Phase) : Group → List Hop
  | .player .. => []
  | .relay i l r =>
    match p with
    | .bid =>
      l.plan p ++ [⟨i,l.root,false,l.reduce.1.val⟩] ++
      r.plan p ++ [⟨i,r.root,true,r.reduce.1.val⟩]
    | .award d =>
      [⟨i,l.root,false,d⟩,⟨i,r.root,true,d⟩] ++ l.plan p ++ r.plan p

namespace Group

-- A bid becomes known on the way up. Keep the completed exchanges in
-- reverse order so the next relay can add its own without copying them.
private def collect : Group → List Hop → Fin 3 × List Hop
  | .player _ v, acc => (v,acc)
  | .relay i l r, acc =>
    let (a,xs) := l.collect acc
    let (b,ys) := r.collect (⟨i,l.root,false,a.val⟩ :: xs)
    (first a b,⟨i,r.root,true,b.val⟩ :: ys)

-- The award is already known. Prepend each subtree to the following work.
private def distribute (d : Nat) : Group → List Hop → List Hop
  | .player .., tail => tail
  | .relay i l r, tail =>
    ⟨i,l.root,false,d⟩ :: ⟨i,r.root,true,d⟩ :: l.distribute d (r.distribute d tail)

private def build (p : Phase) (g : Group) : List Hop :=
  match p with
  | .bid => (g.collect []).2.reverse
  | .award d => g.distribute d []

-- Keep the reference traversal for proofs. Compiled calls use one
-- traversal of the tree, including when the tree is unbalanced.
@[csimp] theorem plan_eq : plan = build := by
  have up (g : Group) (acc : List Hop) :
      g.collect acc = (g.reduce.1, (g.plan .bid).reverse ++ acc) := by
    induction g generalizing acc with
    | player => rfl
    | relay i l r hl hr =>
      simp [collect,reduce,plan,hl,hr,List.reverse_append,List.append_assoc]
  have down (d : Nat) (g : Group) (tail : List Hop) :
      g.distribute d tail = g.plan (.award d) ++ tail := by
    induction g generalizing tail with
    | player => rfl
    | relay i l r hl hr => simp [distribute,plan,hl,hr,List.append_assoc]
  funext p g
  cases p <;> simp [build,up,down]

end Group

-- Both groups may bid. Only the north root has its award at this pause.
def active (p : Phase) (n : Network) :=
  n.north.plan p ++ match p with
  | .bid => n.south.plan p
  | .award _ => []

def waiting (p : Phase) (n : Network) :=
  match p with
  | .bid => []
  | .award _ => n.south.plan p

structure Change where
  old : Network
  next : Network
  past : List Hop

-- Report the roster check independently, even when the history rules out
-- the change. Only construct a new schedule after both preconditions hold.
private def propose (p : Phase) (old : Network) (past : List Hop) (valid : Bool)
    (next : Network) : Bool × Option (List Hop × List Hop) :=
  let same := rebind old next
  let answer := if same && valid then
      let plan := active p next
      if ready Hop.ends past plan then some (pending past plan, waiting p next) else none
    else none
  (same,answer)

def schedule (p : Phase) (c : Change) : Option (List Hop × List Hop) :=
  (propose p c.old c.past (ready Hop.ends c.past (active p c.old)) c.next).2

-- Each relay uses its left port and then its right port once per phase.
-- A relay absent from both lists has used neither port.
structure Positions where
  leftOnly : List Nat
  both : List Nat
  deriving Lean.FromJson, Repr

def Positions.used (pos : Positions) (h : Hop) :=
  pos.both.contains h.parent || (!h.right && pos.leftOnly.contains h.parent)

def advance (p : Phase) (old next : Network) (pos : Positions) :=
  schedule p ⟨old,next,(active p old).filter pos.used⟩

-- No participant advances between proposals at one pause.
def choices (p : Phase) (old : Network) (pos : Positions) (proposals : List Network) :=
  let current := active p old
  let past := current.filter pos.used
  let valid := ready Hop.ends past current
  proposals.map (propose p old past valid)

theorem choices_eq (p : Phase) (old : Network) (pos : Positions) (proposals : List Network) :
    choices p old pos proposals =
      proposals.map fun next => (rebind old next, advance p old next pos) := by
  rfl

/-- For a faithful snapshot, instruction positions decide every proposed
    change and compute exactly the same suffix as the full exchange log. -/
theorem fromPositions {p : Phase} {old : Network} {pos : Positions} {past : List Hop}
    (ok : ready Hop.ends past (active p old))
    (seen : past.Perm ((active p old).filter pos.used)) (next : Network) :
    advance p old next pos = schedule p ⟨old,next,past⟩ := by
  have same := samePlan Hop.ends (reconstruct _ ok seen) seen
  simp only [advance,schedule,propose,(same (active p old)).1,
    (same (active p next)).1,(same (active p next)).2]

theorem admits (p : Phase) (c : Change) :
    (schedule p c).isSome ↔ rebind c.old c.next ∧
      (∃ r, Agrees Hop.ends (c.past ++ r) (active p c.old)) ∧
      (∃ r, Agrees Hop.ends (c.past ++ r) (active p c.next)) := by
  simp [schedule,propose,← feasible,← and_assoc]
  split <;> simp_all

private theorem steps (p : Phase) (n : Network) :
    (active p n).length + (waiting p n).length = 2 * n.relays.length := by
  have group (g : Group) : (g.plan p).length = 2 * g.relays.length := by
    induction g with
    | player => rfl
    | relay i l r hl hr =>
      cases p <;> simp [Group.plan,Group.relays,hl,hr] <;> omega
  cases p <;> simp [active,waiting,Network.relays,group] <;> omega

/-- The saved history followed by the issued suffix realizes each new
    local schedule. Including the deferred sends gives exactly the original
    number of private exchanges. -/
theorem continued {p : Phase} {c : Change} {now later : List Hop}
    (ok : schedule p c = some (now,later)) :
    rebind c.old c.next ∧
    Agrees Hop.ends (c.past ++ now) (active p c.next) ∧
    (c.past ++ now).Perm (active p c.next) ∧ later = waiting p c.next ∧
    c.past.length + now.length + later.length = 2 * c.old.relays.length := by
  simp only [schedule,propose,Bool.and_eq_true_iff] at ok
  split at ok
  case isFalse => contradiction
  rename_i accepts
  split at ok
  case isFalse => contradiction
  rename_i valid
  have routes := accepts.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  obtain ⟨same,perm⟩ := resume _ valid
  refine ⟨routes,same,perm,rfl,?_⟩
  unfold rebind at routes
  have ids := (of_decide_eq_true routes).2.1.length_eq
  rw [← List.length_append,perm.length_eq,steps,ids]

#print axioms Group.plan_eq
#print axioms choices_eq
#print axioms admits
#print axioms fromPositions
#print axioms continued
end Koto.Port.Tournament.Regroup
