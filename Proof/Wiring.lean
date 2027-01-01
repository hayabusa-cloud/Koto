import Proof.Core

/-! A certificate that every compatible matching of declared session slots
    gives the same peer identities. Ranking and matching take place at link time. -/
namespace Koto.Wiring

open Sequence (Session Ty)

structure Slot (α : Type := Ty) where
  role : Nat
  action : Nat
  sending : Bool
  payload : α
  hint : Option Nat
  peer : Nat
  rank : Nat
  deriving DecidableEq, Repr

/-- Exact-length annotation of the same session and peer vector used for execution. -/
def slots (role : Nat) (action : Nat) :
    Session → List (Option Nat) → List Nat → List Nat → Option (List Slot)
  | .end, [], [], [] => some []
  | .send t s, h :: hs, p :: ps, k :: ks => do
    return ⟨role, action, true, t, h, p, k⟩ :: (← slots role (action + 1) s hs ps ks)
  | .recv t s, h :: hs, p :: ps, k :: ks => do
    return ⟨role, action, false, t, h, p, k⟩ :: (← slots role (action + 1) s hs ps ks)
  | _, _, _, _ => none

variable {α : Type}

def compatible [DecidableEq α] (s r : Slot α) : Bool :=
  s.sending && !r.sending && s.role != r.role && decide (s.payload = r.payload) &&
    s.hint.all (· == r.role) && r.hint.all (· == s.role)

abbrev Edge (α : Type := Ty) := Slot α × Slot α

abbrev Matching [DecidableEq α] (tx rx : List (Slot α)) (es : List (Edge α)) : Prop :=
  (es.map Prod.fst).Perm tx ∧ (es.map Prod.snd).Perm rx ∧
    ∀ e ∈ es, compatible e.1 e.2 = true

abbrev Agrees (s r : Slot α) : Prop := s.peer = r.role ∧ r.peer = s.role

abbrev Ranked [DecidableEq α] (tx rx : List (Slot α)) : Prop :=
  ∀ s ∈ tx, ∀ r ∈ rx, compatible s r = true →
    s.rank ≤ r.rank ∧ (s.rank = r.rank → Agrees s r)

def total (ss : List (Slot α)) : Nat := (ss.map Slot.rank).sum

private theorem sum_le {es : List (Edge α)}
    (le : ∀ e ∈ es, e.1.rank ≤ e.2.rank) :
    total (es.map Prod.fst) ≤ total (es.map Prod.snd) := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact Nat.add_le_add (le e (by simp)) (ih (fun p hp => le p (by simp [hp])))

private theorem tight {es : List (Edge α)}
    (le : ∀ e ∈ es, e.1.rank ≤ e.2.rank)
    (eq : total (es.map Prod.fst) = total (es.map Prod.snd)) :
    ∀ e ∈ es, e.1.rank = e.2.rank := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have head := le e (by simp)
    have rest (p) (hp : p ∈ es) := le p (by simp [hp])
    have tail := sum_le rest
    change e.1.rank + total (es.map Prod.fst) = e.2.rank + total (es.map Prod.snd) at eq
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · exact ih rest (by omega) p hp

/-- A complete matching uses the entire rank sum on each side. Consequently
    every edge is tight, and the local equal-rank checks determine both peers. -/
theorem forced [DecidableEq α] {tx rx : List (Slot α)} (balance : total tx = total rx) (ranked : Ranked tx rx)
    {es : List (Edge α)} (m : Matching tx rx es) : ∀ e ∈ es, Agrees e.1 e.2 := by
  obtain ⟨sendPerm, recvPerm, valid⟩ := m
  have bounds e (he : e ∈ es) :=
    ranked e.1 (sendPerm.mem_iff.mp (List.mem_map_of_mem he))
      e.2 (recvPerm.mem_iff.mp (List.mem_map_of_mem he)) (valid e he)
  have eq : total (es.map Prod.fst) = total (es.map Prod.snd) :=
    ((sendPerm.map Slot.rank).sum_nat).trans (balance.trans (recvPerm.map Slot.rank).sum_nat.symm)
  exact fun e he => (bounds e he).2 (tight (fun p hp => (bounds p hp).1) eq e he)

end Koto.Wiring
