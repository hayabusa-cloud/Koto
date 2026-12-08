import Proof.QueuedReplacement

/-! Which FIFO entries would rule out a distinguishing local experiment? -/
namespace Koto.Link.QueuedReplacement
open Sequence (Value)
open Buffered (incoming)

/-- Zero-based position of the first disagreement in the common extent.
An unknown suffix supplies no evidence against the experiment. -/
def firstDifference : List Value → List Value → Option Nat
  | a :: as, b :: bs => if a = b then (firstDifference as bs).map Nat.succ else some 0
  | _, _ => none

private theorem at_receive (xs : List Value) (b : Value) (bs : List Value) :
    firstDifference xs (b :: bs) = none ↔
      xs.head?.all (· == b) = true ∧ firstDifference xs.tail bs = none := by
  cases xs with
  | nil => simp [firstDifference]
  | cons a as => by_cases h : a = b <;> simp [firstDifference,h]

theorem admits_iff_words (k : Inbox) (w : List Port) :
    Admits k w ↔ ∀ i, firstDifference (k i) (incoming i w) = none := by
  induction w generalizing k with
  | nil => simp [Admits,incoming,firstDifference]
  | cons p ps ih =>
    cases p with
    | localAction | send => simpa [Admits,permits,remaining,incoming] using ih k
    | recv i v =>
      simp only [Admits, ih]
      constructor
      · rintro ⟨head,rest⟩ j
        by_cases same : j = i
        · subst j
          simpa [incoming] using (at_receive ..).mpr
            (And.intro head (by simpa [remaining] using rest i) :
              (k i).head?.all (· == v) = true ∧ firstDifference (k i).tail (incoming i ps) = none)
        · simpa [incoming,remaining,same,Ne.symm same] using rest j
      · intro h
        have both := (at_receive (k i) v (incoming i ps)).mp (by simpa [incoming] using h i)
        refine ⟨both.1,fun j => ?_⟩
        by_cases same : j = i
        · subst j; simpa [remaining] using both.2
        · simpa [incoming,remaining,same,Ne.symm same] using h j

private theorem take_exposes (actual wanted : List Value) (n : Nat) :
    firstDifference (actual.take n) wanted ≠ none ↔
      ∃ i, firstDifference actual wanted = some i ∧ i < n := by
  induction actual generalizing wanted n with
  | nil => simp [firstDifference]
  | cons a as ih =>
    cases wanted with
    | nil => cases n <;> simp [firstDifference]
    | cons b bs =>
      cases n with
      | zero => simp [firstDifference]
      | succ n =>
        by_cases same : a = b
        · subst b
          cases h : firstDifference as bs <;> simpa [firstDifference,h] using ih bs n
        · simp [firstDifference,same]

/-- The observations in this experiment can be excluded by reporting
through this many entries on the specified sender's FIFO. -/
def needed (snapshot : Inbox) (w : List Port) (sender : Nat) : Option Nat :=
  (firstDifference (snapshot sender) (incoming sender w)).map Nat.succ

/-- The complete finite list of ways to exclude this word. A pair names
the sender and the minimum number of FIFO entries to report. -/
def alternatives (snapshot : Inbox) (w : List Port) : List (Nat × Nat) :=
  (w.filterMap fun p => match p with
    | .recv i _ => (needed snapshot w i).map (i, ·)
    | _ => none).eraseDups

theorem mem_alternatives : (j,n) ∈ alternatives snap w ↔ needed snap w j = some n := by
  rw [alternatives,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨p,_,hit⟩
    cases p with
    | localAction | send => contradiction
    | recv i v =>
      obtain ⟨m,hm,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact hm
  · intro hit
    have existsRead : ∃ v, v ∈ incoming j w := by
      cases h : incoming j w with
      | cons v vs => exact ⟨v, by simp⟩
      | nil => cases hs : snap j <;> simp [needed,h,hs,firstDifference] at hit
    obtain ⟨v,read⟩ := existsRead
    obtain ⟨p,mem,found⟩ := List.mem_filterMap.mp read
    cases p with
    | localAction | send => contradiction
    | recv i b =>
      by_cases eq : i = j
      · subst i; exact ⟨.recv j b,mem,by simp [hit]⟩
      · simp [eq] at found

def report (snapshot : Inbox) (counts : Nat → Nat) : Inbox :=
  fun sender => (snapshot sender).take (counts sender)

/-- No shorter prefix from the same sender can exclude this word. The
reported prefixes exclude it exactly when at least one sender suffices. -/
theorem excluded_iff (snapshot : Inbox) (counts : Nat → Nat) (w : List Port) :
    ¬Admits (report snapshot counts) w ↔
      ∃ sender n, needed snapshot w sender = some n ∧ n ≤ counts sender := by
  rw [admits_iff_words, Classical.not_forall]
  constructor <;> rintro ⟨j,h⟩ <;> refine ⟨j,?_⟩
  · obtain ⟨i,first,lt⟩ := (take_exposes ..).mp h
    exact ⟨i+1, by simp [needed,first],lt⟩
  · obtain ⟨n,edge,limit⟩ := h
    obtain ⟨i,first,rfl⟩ := Option.map_eq_some_iff.mp edge
    exact (take_exposes ..).mpr ⟨i,first,limit⟩

/-- A set of reports is sufficient exactly when it excludes every word
that separates the unrestricted roles. Each such word imposes one
alternative among senders, with an exact threshold for each sender. -/
theorem reports_iff (snapshot : Inbox) (counts : Nat → Nat) (c d : Endpoint) :
    Equivalent (report snapshot counts) c d ↔
      ∀ w, (replayPorts c w).map view ≠ (replayPorts d w).map view →
        ∃ sender n, needed snapshot w sender = some n ∧ n ≤ counts sender := by
  constructor
  · intro eq w separates
    apply (excluded_iff ..).mp
    intro admitted
    exact separates (by simpa only [observe_replay admitted] using eq w)
  · intro hit
    apply indistinguishable_iff.mp
    cases hw : distinguish (report snapshot counts) c d with
    | none => rfl
    | some w =>
      have admitted := witness_admitted hw
      have diff := distinguishes hw
      simp only [observe_replay admitted] at diff
      exact False.elim ((excluded_iff ..).mpr (hit w diff) admitted)

/-- A failed comparison supplies a necessary alternative for every safe
report about this same snapshot. An empty list rules them all out. -/
theorem required_reports {snapshot counts c d w}
    (failed : distinguish (report snapshot counts) c d = some w)
    (safe : Equivalent (report snapshot other) c d) :
    ∃ action ∈ alternatives snapshot w, action.2 ≤ other action.1 := by
  have diff := distinguishes failed
  simp only [observe_replay (witness_admitted failed)] at diff
  obtain ⟨j,n,hit,limit⟩ := (reports_iff ..).mp safe w diff
  exact ⟨(j,n),mem_alternatives.mpr hit,limit⟩

end Koto.Link.QueuedReplacement
