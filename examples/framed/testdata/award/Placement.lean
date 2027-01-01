import Schedule

/-! Each host supplies its own policy limits. Commands are indivisible
    and the provider is the same throughout a tournament. -/
namespace Koto.Port.Tournament.Schedule

open Native.Policy (Budget budget)

-- Each adjacent edge costs one resident and two output reservations.
-- Stream connections need no assembly waiter.
def capacity (framed : Bool) (b : Budget) : Nat :=
  let u := budget framed 1 2
  min b.control <| min (b.ordinary / u.ordinary) <| min (b.bytes / u.bytes) <|
  min (b.blocks / u.blocks) <| min (b.records / u.records) <| min (b.spans / u.spans) <|
  min (b.requests / u.requests) <| min (b.controlRequests / u.controlRequests) <|
  min (b.receipts / u.receipts) (if framed then b.waiters else b.control)

theorem capacity_iff (f : Bool) (b : Budget) (d : Nat) :
    d ≤ capacity f b ↔ (budget f d (2*d)).Fits b := by
  cases f <;> simp [capacity, budget, Native.Policy.charge, Budget.Fits, Nat.le_min] <;> omega

structure Jobs where
  players : Nat
  tables : Nat
  relays : Nat
  deriving Repr, DecidableEq

def Jobs.units (j : Jobs) := j.players + 2*j.tables + 3*j.relays

/-- One entry per host, checking the sum of the installed policies there.
    The relation permits any distribution of the commands. -/
inductive Fits (f : Bool) : List Budget → Nat → Nat → Nat → List Jobs → Prop where
  | nil : Fits f [] 0 0 0 []
  | cons {b bs p t r xs} (j : Jobs)
      (localFit : (budget f j.units (2*j.units)).Fits b) (rest : Fits f bs p t r xs) :
      Fits f (b :: bs) (j.players+p) (j.tables+t) (j.relays+r) (j :: xs)

def triples (cs : List Nat) := (cs.map (· / 3)).sum

def roomForTwo (cs : List Nat) := cs.any (fun c => c % 3 == 2)

/-- When every triple is needed, only a two-unit remainder can hold the table. -/
def Enough (cs : List Nat) (p t r : Nat) :=
  p + 2*t + 3*r ≤ cs.sum ∧ r ≤ triples cs ∧ (t = 0 ∨ r < triples cs ∨ roomForTwo cs)

theorem necessary {f bs p t r xs} (h : Fits f bs p t r xs) :
    Enough (bs.map (capacity f)) p t r := by
  induction h with
  | nil => simp [Enough, triples]
  | @cons b bs p t r xs j h _ ih =>
    have u := (capacity_iff _ _ _).mpr h
    simp only [Enough, triples, roomForTwo, List.map_cons, List.sum_cons, List.any_cons,
      Bool.or_eq_true, beq_iff_eq, Jobs.units] at u ih ⊢
    have rbound : j.relays ≤ capacity f b / 3 := by omega
    rcases ih with ⟨hp,hr,ht⟩
    refine ⟨by omega, by omega, ?_⟩
    by_cases two : j.tables = 0
    · rcases ht with e | lt | tail
      · exact .inl (by omega)
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (.inr tail))
    · right
      by_cases eq : j.relays = capacity f b / 3
      · exact .inr (.inl (by omega))
      · exact .inl (by omega)

private def takeJobs (c p t r : Nat) : Jobs :=
  let nr := min r (c / 3)
  let nt := min t ((c - 3*nr) / 2)
  ⟨min p (c - 3*nr - 2*nt), nt, nr⟩

private theorem space (cs : List Nat) :
    3 * triples cs + (if roomForTwo cs then 2 else 0) ≤ cs.sum := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    simp only [triples, roomForTwo, List.map_cons, List.sum_cons, List.any_cons,
      Bool.or_eq_true, beq_iff_eq] at *
    by_cases h : (cs.any fun c => c % 3 == 2) = true
    · simp [h] at ih ⊢
      omega
    · simp [h] at ih ⊢
      split <;> omega

private theorem take_step {c cs p t r} (one : t ≤ 1) (ok : Enough (c :: cs) p t r) :
    let j := takeJobs c p t r
    j.players ≤ p ∧ j.tables ≤ t ∧ j.relays ≤ r ∧ j.units ≤ c ∧
      Enough cs (p-j.players) (t-j.tables) (r-j.relays) := by
  simp only [Enough, triples, roomForTwo, List.map_cons, List.sum_cons, List.any_cons,
    Bool.or_eq_true, beq_iff_eq] at ok
  simp only [takeJobs, Jobs.units, Enough, triples, roomForTwo]
  generalize ha : min r (c / 3) = a
  generalize hb : min t ((c - 3*a) / 2) = b
  have use : 3*a + 2*b ≤ c := by omega
  have relays : r - a ≤ triples cs := by unfold triples; omega
  have table : t - b = 0 ∨ r - a < triples cs ∨ roomForTwo cs := by
    by_cases eq : b = t
    · left; omega
    have small : c - 3*a ≤ 1 := by omega
    have tight : a = c/3 := by omega
    rcases ok.2.2 with e | lt | two | tail
    · omega
    · exact .inr (.inl (by unfold triples; omega))
    · omega
    · exact .inr (.inr tail)
  refine ⟨by omega, by omega, by omega, by omega, ?_, relays, table⟩
  by_cases empty : p ≤ c - 3*a - 2*b
  · have bound := space cs
    rcases table with z | extra | left
    · omega
    · omega
    · simp [left] at bound
      omega
  · omega

/-- Assign relays before the table, and use any spare units for players. -/
def assign : List Nat → Nat → Nat → Nat → List Jobs
  | [], _, _, _ => []
  | c :: cs, p, t, r =>
    let j := takeJobs c p t r
    j :: assign cs (p-j.players) (t-j.tables) (r-j.relays)

theorem sufficient {f bs p t r} (one : t ≤ 1) (ok : Enough (bs.map (capacity f)) p t r) :
    Fits f bs p t r (assign (bs.map (capacity f)) p t r) := by
  induction bs generalizing p t r with
  | nil =>
    have z := ok.1
    simp at z
    obtain ⟨rfl,rfl,rfl⟩ : p = 0 ∧ t = 0 ∧ r = 0 := by omega
    exact .nil
  | cons b bs ih =>
    let j := takeJobs (capacity f b) p t r
    obtain ⟨hp,ht,hr,cap,next⟩ := take_step one (c := capacity f b) (cs := bs.map (capacity f)) ok
    have tail := ih (Nat.le_trans (Nat.sub_le _ _) one) next
    have all := Fits.cons j ((capacity_iff f b j.units).mp cap) tail
    rw [Nat.add_sub_of_le hp, Nat.add_sub_of_le ht, Nat.add_sub_of_le hr] at all
    exact all

instance (cs : List Nat) (p t r : Nat) : Decidable (Enough cs p t r) := by
  unfold Enough
  infer_instance

def place (f : Bool) (bs : List Budget) (n : Nat) : Option (List Jobs) :=
  let cs := bs.map (capacity f)
  if Enough cs n 1 (n-2) then some (assign cs n 1 (n-2)) else none

theorem placed {f bs n xs} (h : place f bs n = some xs) :
    Fits f bs n 1 (n-2) xs := by
  simp only [place] at h
  split at h
  · rename_i ok
    cases h
    exact sufficient (by decide) ok
  · contradiction

theorem place_iff (f : Bool) (bs : List Budget) (n : Nat) :
    (∃ xs, place f bs n = some xs) ↔
      ∃ xs, Fits f bs n 1 (n-2) xs := by
  constructor
  · rintro ⟨xs,h⟩; exact ⟨xs,placed h⟩
  · rintro ⟨xs,h⟩
    exact ⟨assign (bs.map (capacity f)) n 1 (n-2), by simp [place, necessary h]⟩

#print axioms capacity_iff
#print axioms necessary
#print axioms sufficient
#print axioms placed
#print axioms place_iff
end Koto.Port.Tournament.Schedule
