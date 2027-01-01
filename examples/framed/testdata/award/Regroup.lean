import Lean.Data.Json

/-! The table has published its first award. Every other endpoint is waiting
    for its result. Name instances independently of their local peer labels. -/
namespace Koto.Port.Tournament.Regroup

open Lean (FromJson fromJson?)

private instance : FromJson (Fin 3) where
  fromJson? j := do
    let n : Nat ← fromJson? j
    if h : n < 3 then return ⟨n,h⟩ else throw "invalid bid or award"

inductive Group where
  | player (id : Nat) (bid : Fin 3)
  | relay (id : Nat) (left right : Group)
  deriving FromJson, Repr

def Group.root : Group → Nat
  | .player i _ | .relay i .. => i

def Group.seats : Group → List (Nat × Fin 3)
  | .player i v => [(i,v)]
  | .relay _ l r => l.seats ++ r.seats

structure Bid where
  id : Nat
  left : Fin 3
  right : Fin 3
  sent : Fin 3
  deriving DecidableEq, FromJson, Repr

def first (a b : Fin 3) := if a = 0 then b else a

-- The bid history belongs to the original tree. Replaying the bids on
-- the new tree could give the same relay a different pair of inputs.
def Group.reduce : Group → Fin 3 × List Bid
  | .player _ v => (v,[])
  | .relay i l r =>
    let (a,xs) := l.reduce
    let (b,ys) := r.reduce
    (first a b, xs ++ ys ++ [⟨i,a,b,first a b⟩])

structure Network where
  north : Group
  south : Group
  deriving FromJson, Repr

def Network.seats (n : Network) := n.north.seats ++ n.south.seats
def Network.book (n : Network) := n.north.reduce.2 ++ n.south.reduce.2
def Network.names (n : Network) := n.book.map Bid.id
def Network.decision (n : Network) := first n.north.reduce.1 n.south.reduce.1

def Compatible (a b : Network) : Prop :=
  ((a.seats.map Prod.fst) ++ a.names).Nodup ∧
  a.seats = b.seats ∧ a.names.Perm b.names ∧
  a.north.root = b.north.root ∧ a.south.root = b.south.root

structure Cut where
  old : Network
  bids : List Bid
  next : Network
  recipient : Nat
  award : Fin 3
  deriving FromJson, Repr

def Admissible (c : Cut) : Prop :=
  Compatible c.old c.next ∧ c.bids.Perm c.old.book ∧
  c.recipient = c.old.north.root ∧ c.award = c.old.decision

def accept (c : Cut) : Bool :=
  letI : Decidable (Admissible c) := by unfold Admissible Compatible; infer_instance
  decide (Admissible c)

theorem accept_iff (c : Cut) : accept c ↔ Admissible c := by
  simp [accept]

-- A second route choice at the same pause needs no bid ledger. Read
-- the current and proposed bindings without evaluating any relay.
def Group.relays : Group → List Nat
  | .player .. => []
  | .relay i l r => l.relays ++ r.relays ++ [i]

def Network.relays (n : Network) := n.north.relays ++ n.south.relays

def rebind (a b : Network) : Bool :=
  decide (a.seats = b.seats ∧ a.relays.Perm b.relays ∧
    a.north.root = b.north.root ∧ a.south.root = b.south.root)

private theorem ids (n : Network) : n.relays = n.names := by
  have tree (g : Group) : g.relays = g.reduce.2.map Bid.id := by
    induction g with
    | player => rfl
    | relay i l r hl hr => simp [Group.relays,Group.reduce,hl,hr]
  simp [Network.relays,tree,Network.names,Network.book]

-- When the first checked table cut validates the roster, carry uniqueness
-- back to the tree that supplied the first few bids.
theorem earlier {a b d : Network} (routes : rebind a b) (ok : Compatible b d) :
    Compatible a b := by
  simp only [rebind,decide_eq_true_eq,ids] at routes
  obtain ⟨seats,relays,north,south⟩ := routes
  refine ⟨?_,seats,relays,north,south⟩
  rw [seats]
  exact (relays.append_left _).nodup_iff.mpr ok.1

/-- A further change at the same cut agrees with a full check against
    the original history, including when the current subtrees bid differently. -/
theorem rebind_iff {c : Cut} (ok : accept c) (n : Network) :
    rebind c.next n ↔ accept { c with next := n } := by
  have valid : Admissible c := (accept_iff c).mp ok
  obtain ⟨⟨fresh,seats,relays,north,south⟩,book,bound,award⟩ := valid
  have perm : c.next.names.Perm n.names ↔ c.old.names.Perm n.names :=
    ⟨relays.trans,relays.symm.trans⟩
  simp only [rebind,accept_iff,decide_eq_true_eq,Admissible,Compatible,ids,
    fresh,book,bound,award,true_and,and_true,perm]
  rw [seats,north,south]

end Koto.Port.Tournament.Regroup
