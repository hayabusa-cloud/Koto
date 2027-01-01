import RippleCut

/-! One stream of named occurrences. A sender may be ahead of the
receiver. The field issued records earlier sends forced by an issue, paid records
earlier receipts forced by that same issue. Both are transitively closed. -/
namespace Koto.FurlFlow
open RippleCut

structure Flow where
  issued : Nat → Nat → Prop
  paid : Nat → Nat → Prop
  back : ∀ {i j}, issued i j → i < j
  post : ∀ {i j}, paid i j → issued i j
  trans : ∀ {i j k}, issued i j → issued j k → issued i k
  carry : ∀ {i j k}, paid i j → issued j k → paid i k
  past : ∀ {i j k}, i ≤ j → paid j k → paid i k

structure Cut where
  sent : Seen Nat
  next : Nat

def beginAt (k : Nat) : Cut := ⟨(· < k),k⟩
def start := beginAt 0
def push (c : Cut) (j : Nat) : Cut := ⟨RippleCut.insert c.sent j,c.next⟩
def pop (c : Cut) : Cut := ⟨c.sent,c.next+1⟩
def pending (c : Cut) (i : Nat) := c.sent i ∧ c.next ≤ i

variable (f : Flow) (c : Cut)

structure Legal : Prop where
  consumed : ∀ i, i < c.next → c.sent i
  closed : ∀ i j, c.sent j → f.issued i j → c.sent i
  received : ∀ i j, c.sent j → f.paid i j → i < c.next

def Can (j : Nat) := ¬ c.sent j ∧
  (∀ i, f.issued i j → c.sent i) ∧ (∀ i, f.paid i j → i < c.next)

theorem initial (k) : Legal f (beginAt k) :=
  ⟨fun _ h => h,fun _ _ p h => Nat.lt_trans (f.back h) p,
    fun _ _ p h => Nat.lt_trans (f.back (f.post h)) p⟩

theorem send (h : Legal f c) (j) (ok : Can f c j) : Legal f (push c j) := by
  refine ⟨fun i a => .inr (h.consumed i a),?_,?_⟩
  · rintro i _ (rfl|a) m
    · exact .inr (ok.2.1 i m)
    exact .inr (h.closed _ _ a m)
  rintro i _ (rfl|a) m
  · exact ok.2.2 i m
  exact h.received _ _ a m

theorem take (h : Legal f c) (a : c.sent c.next) : Legal f (pop c) := by
  refine ⟨?_,h.closed,fun i j m p => Nat.lt_succ_of_lt (h.received i j m p)⟩
  intro i m
  have le : i ≤ c.next := Nat.le_of_lt_succ m
  rcases Nat.eq_or_lt_of_le le with rfl|e
  · exact a
  exact h.consumed i e

/-- Smallest cut waiting at i that includes j and its forced prefix. -/
def cone (i j : Nat) : Cut :=
  ⟨fun a => a < i ∨ a = j ∨ f.issued a j,i⟩

theorem witness (i j) (no : ¬ f.paid i j) : Legal f (cone f i j) := by
  refine ⟨fun _ m => .inl m,?_,?_⟩
  · rintro a b (p|rfl|h) m
    · exact .inl (Nat.lt_trans (f.back m) p)
    · exact .inr (.inr m)
    exact .inr (.inr (f.trans m h))
  rintro a b (p|rfl|h) m
  · exact Nat.lt_trans (f.back (f.post m)) p
  · exact Nat.lt_of_not_ge fun ge => no (f.past ge m)
  exact Nat.lt_of_not_ge fun ge => no (f.past ge (f.carry m h))

theorem sameTime (i j : Nat) :
    (∃ s : Seen Nat, Legal f ⟨s,i⟩ ∧ s j) ↔ ¬ f.paid i j := by
  constructor
  · rintro ⟨s,h,m⟩ p
    exact Nat.lt_irrefl i (h.received i j m p)
  intro n
  exact ⟨_,witness f i j n,.inr (.inl rfl)⟩

theorem overtake (i j : Nat) (lt : i < j) :
    (∃ s : Seen Nat, Legal f ⟨s,i⟩ ∧ s j ∧ ¬ s i) ↔ ¬ f.issued i j := by
  constructor
  · rintro ⟨s,h,m,n⟩ p
    exact n (h.closed i j m p)
  intro n
  exact ⟨_,witness f i j (fun p => n (f.post p)),.inr (.inl rfl),
    fun a => a.elim (Nat.lt_irrefl _) (fun b => b.elim (Nat.ne_of_lt lt) n)⟩

end Koto.FurlFlow
