import Proof.Port
import Proof.Ownership

namespace Koto.Port

open Sequence (Resource)

def privateOp : Op → Bool
  | .send .. | .recv .. | .accept .. | .delegate .. => false
  | _ => true

def dual : Op → Op → Bool
  | .send s n _ _, .recv t m _ => s == t && n == m
  | .delegate x, .accept y => x.kind == y.kind
  | _, _ => false

inductive Beat where
  | localStep (i : Nat) (a : Op)
  | exchange (i j : Nat) (a b : Op)
  deriving DecidableEq, Repr

def Beat.valid (roles : Nat) : Beat → Bool
  | .localStep i a => i < roles && privateOp a
  | .exchange i j a b => i < roles && j < roles && i != j && dual a b

def Beat.atRole (k : Nat) : Beat → Option Op
  | .localStep i a => if k = i then some a else none
  | .exchange i j a b => if k = i then some a else if k = j then some b else none

def project (k : Nat) (plan : List Beat) := plan.filterMap (Beat.atRole k)

def linked (ps : List Interface) (plan : List Beat) : Bool :=
  !ps.isEmpty && plan.all (Beat.valid ps.length) &&
    ps.zipIdx.all fun (p,i) => p.valid && project i plan == p.code

theorem projects {ps : List Interface} {plan : List Beat} (ok : linked ps plan)
    {p : Interface} {i : Nat} (atIndex : (p,i) ∈ ps.zipIdx) :
    p.valid ∧ project i plan = p.code := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (p,i) atIndex
  simpa using h

private theorem valid_exchange {ps : List Interface} {left right : List Beat} {i j : Nat} {a b : Op}
    (ok : linked ps (left ++ .exchange i j a b :: right)) :
    i < ps.length ∧ j < ps.length ∧ i ≠ j ∧ dual a b := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2 (.exchange i j a b) (by simp)
  simpa [Beat.valid, and_assoc] using h

theorem exchange {ps : List Interface} {left right : List Beat} {i j : Nat} {a b : Op}
    (ok : linked ps (left ++ .exchange i j a b :: right)) :
    i ≠ j ∧ dual a b ∧
    project i (left ++ .exchange i j a b :: right) = project i left ++ a :: project i right ∧
    project j (left ++ .exchange i j a b :: right) = project j left ++ b :: project j right := by
  obtain ⟨_,_,ne,paired⟩ := valid_exchange ok
  exact ⟨ne,paired,by simp [project, Beat.atRole],by simp [project, Beat.atRole, Ne.symm ne]⟩

/-- The manifest counts messages and transfers, skipping local work. -/
def Beat.peer (role : Nat) : Beat → Option Nat
  | .localStep .. => none
  | .exchange i j .. => if role = i then some j else if role = j then some i else none

def peers (role : Nat) (plan : List Beat) := plan.filterMap (Beat.peer role)

def routes (count : Nat) (plan : List Beat) :=
  (List.range count).map fun i => peers i plan

def nextPeer (declared : List (List Nat)) (i : Nat) (past : List Beat) : Option Nat :=
  declared[i]?.bind fun row => row[(peers i past).length]?

/-- Even when two partners have identical interfaces, a commitment must
    use the next declared partner of each participant at that cut. -/
theorem peers_at_exchange {ps : List Interface} {past rest : List Beat} {i j : Nat}
    {a b : Op} {declared : List (List Nat)}
    (ok : linked ps (past ++ .exchange i j a b :: rest))
    (wired : routes ps.length (past ++ .exchange i j a b :: rest) = declared) :
    nextPeer declared i past = some j ∧ nextPeer declared j past = some i := by
  obtain ⟨hi,hj,ne,_⟩ := valid_exchange ok
  subst declared
  simp only [nextPeer, routes, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.bind_some, peers, List.filterMap_append]
  rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
  simp [Beat.peer, Ne.symm ne]

-- The offer consumes the sole local claim. The receiver needs this exact
-- escrow position. Suspension, acquisition and retirement use the same law.
theorem escrow {a b : Nat} (distinct : a ≠ b) (id : Nat) (r : Resource)
    (l right : Ownership.Config)
    (once : Ownership.Unique (l ++ ⟨r,.active a⟩ :: right)) :
    Ownership.Unique (l ++ ⟨r,.transit a b id⟩ :: right) ∧
    Ownership.Unique (l ++ ⟨r,.active b⟩ :: right) := by
  have offer : Ownership.Step (l ++ ⟨r,.active a⟩ :: right)
      (l ++ ⟨r,.transit a b id⟩ :: right) := .move (.offer distinct)
  have accept : Ownership.Step (l ++ ⟨r,.transit a b id⟩ :: right)
      (l ++ ⟨r,.active b⟩ :: right) := .move .accept
  exact ⟨offer.preserves once, accept.preserves (offer.preserves once)⟩

-- Poll credits belong to individual calls. A worker change has no credit
-- transition. The finite plan has one entry per host method, excluding ret.
def charge : List Nat → Nat
  | [] => 0
  | n::ns => n+1+charge ns

def spend : List Nat → Bool → Option (List Nat)
  | [], _ => none
  | _::ns, true => some ns
  | 0::_, false => none
  | (n+1)::ns, false => some (n::ns)

def meter : List Nat → List Bool → Option (List Nat)
  | ns, [] => some ns
  | ns, a::as => (spend ns a).bind fun rest => meter rest as

theorem additive (xs ys : List Nat) : charge (xs ++ ys) = charge xs + charge ys := by
  induction xs <;> simp_all [charge,Nat.add_assoc]

theorem progress {budget residual : List Nat} {log : List Bool}
    (ok : meter budget log = some residual) :
    log.length + charge residual ≤ charge budget := by
  induction log generalizing budget with
  | nil => simp [meter] at ok; simp [ok]
  | cons a as ih =>
    simp only [meter,Option.bind_eq_some_iff] at ok
    obtain ⟨next,h,t⟩ := ok
    have lower : charge next + 1 ≤ charge budget := by
      cases budget with
      | nil => simp [spend] at h
      | cons n ns =>
        cases a <;> cases n <;> simp [spend] at h <;> subst next <;> simp [charge] <;> omega
    have := ih t
    simp only [List.length_cons]
    omega

theorem finishes {budget residual : List Nat} {log : List Bool}
    (ok : meter budget log = some residual) (enough : charge budget ≤ log.length) :
    residual = [] := by
  have := progress ok
  cases residual <;> simp [charge] at * <;> omega

theorem sharp (ns : List Nat) :
    ∃ polls, meter ns polls = some [] ∧ polls.length = charge ns := by
  induction ns with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons n ns ih =>
    obtain ⟨log,h,l⟩ := ih
    induction n with
    | zero => exact ⟨true :: log, h, by simp [charge,l,Nat.add_comm]⟩
    | succ n step =>
      obtain ⟨polls,s,k⟩ := step
      exact ⟨false :: polls,s,by simp only [List.length_cons,k,charge]; omega⟩

def calls : Op → Nat | .ret .. => 0 | _ => 1

def Beat.calls : Beat → Nat
  | .localStep _ a => Port.calls a
  | .exchange _ _ a b => Port.calls a + Port.calls b

def credits (limit : Nat) (plan : List Beat) :=
  List.replicate (plan.map Beat.calls).sum limit

theorem direct_cost (n limit : Nat) : charge (List.replicate n limit) = n*(limit+1) := by
  induction n <;> simp_all [charge, List.replicate_succ, Nat.succ_mul, Nat.add_comm]

theorem service (plan : List Beat) (limit : Nat) :
    charge (credits limit plan) = (plan.map Beat.calls).sum * (limit+1) ∧
    ∃ polls, meter (credits limit plan) polls = some [] ∧
      polls.length = (plan.map Beat.calls).sum * (limit+1) := by
  rw [← direct_cost]
  exact ⟨rfl,sharp _⟩

end Koto.Port
