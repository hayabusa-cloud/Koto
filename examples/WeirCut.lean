import WeirReport

/-! A fixed sequence of swaps realizes the entire powerset of possible
pending messages at one receiver. Each swap picks a fresh site. -/
namespace Koto.WeirCut
open RippleCut RippleClock Event WeirWindow WeirRepair

abbrev Site (n : Nat) := Option (Fin n)

def route (n r : Nat) : Site n → Site n
  | none => if h : r < n then some ⟨r,h⟩ else none
  | some i => if r = i.val then none else some i

theorem inverse (n r : Nat) (i : Site n) : route n r (route n r i) = i := by
  cases i with
  | none => by_cases h : r < n <;> simp [route,h]
  | some i =>
    by_cases h : r = i.val
    · simp [route,h,i.isLt]
    simp [route,h]

variable (n : Nat) (want : Nat → Prop)

def seen : Seen (Event (Site n))
  | post r (some i) => want i.val ∧ r ≤ i.val
  | take r (some i) => want i.val ∧ r < i.val
  | _ => False

theorem down : Closed (Dep (route n)) (seen n want) := by
  intro a b h e
  cases e with
  | own r i =>
    cases i
    · contradiction
    exact ⟨h.1,Nat.le_of_lt h.2⟩
  | remote r i =>
    cases i with
    | none => contradiction
    | some j =>
      rw [route,ite_eq_right (Nat.ne_of_lt h.2)]
      exact ⟨h.1,Nat.le_of_lt h.2⟩
  | next r i =>
    cases i
    · contradiction
    exact ⟨h.1,h.2⟩

theorem active (r : Nat) :
    pending (route n) none (seen n want) r ↔ r < n ∧ want r := by
  by_cases h : r < n <;> simp [pending,route,h,seen]

theorem realize :
    ∃ pre postlude,
      Steps (Dep (route n)) empty pre (seen n want) ∧
      Steps (Dep (route n)) (seen n want) postlude (before n) := by
  let xs := none :: (List.finRange n).map some
  have all : ∀ i : Site n, i ∈ xs := by intro i; cases i <;> simp [xs]
  have sub : Sub (seen n want) (before n) := by
    intro e h
    cases e with
    | post r i => cases i <;> simp only [seen,before] at * <;> omega
    | take r i => cases i <;> simp only [seen,before] at * <;> omega
  obtain ⟨pre,l⟩ := complete (xs := universeOf xs n) rank (strict (route n)) (down n want)
    (s:=empty) (fun _ => False.elim) (fun e a _ => (covers xs all _ e).mpr (sub _ a))
  obtain ⟨postlude,r⟩ := finish _ xs all n sub
  exact ⟨pre,postlude,l,r⟩

theorem noRead (i : Nat) (lt : i < n) : left (route n) none i = 0 := by
  let s := seen n (fun _ => True)
  have a := ((active n (fun _ => True) i).mpr ⟨lt,trivial⟩).1
  exact Nat.eq_zero_of_not_pos (fun p => forced _ _ s (down _ _) a 0 p)

end Koto.WeirCut
