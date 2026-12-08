import Proof.QueuedReports

/-! Derive disclosures by asking about one distinguishing history at a time.
Senders share a fixed cut. Counts describe the prefixes already revealed. -/
namespace Koto.Link.QueuedReplacement.Collection
open Sequence (Value)

abbrev Snapshot := List (List Value)
abbrev Counts := Nat → Nat

def queue : Snapshot → Inbox
  | [], _ => []
  | q :: _, 0 => q
  | _ :: rest, n+1 => queue rest n

def reveal (counts : Counts) (sender count : Nat) : Counts :=
  fun j => if j = sender then count else counts j

/-- Number of entries at the cut that have yet to be reported. -/
def remaining : Snapshot → Counts → Nat
  | [], _ => 0
  | q :: rest, counts => (q.length - counts 0) + remaining rest (fun j => counts (j+1))

private theorem difference_lt {xs ys k} (hit : firstDifference xs ys = some k) : k < xs.length := by
  induction xs generalizing ys k with
  | nil => simp [firstDifference] at hit
  | cons a as ih =>
    cases ys with
    | nil => simp [firstDifference] at hit
    | cons b bs =>
      by_cases eq : a = b
      · simp only [firstDifference,eq,↓reduceIte] at hit
        obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp hit
        simpa using ih found
      · simp [firstDifference,eq] at hit
        simp [← hit]

private theorem entries_change (s : Snapshot) (c : Counts) (i n : Nat)
    (lower : c i ≤ n) (upper : n ≤ (queue s i).length) :
    remaining s c = (n - c i) + remaining s (reveal c i n) := by
  induction s generalizing c i with
  | nil => simp [queue] at upper; simp [remaining,upper]
  | cons q qs ih =>
    cases i with
    | zero =>
      simp only [queue] at upper
      simp only [remaining, reveal, Nat.succ_ne_zero, ↓reduceIte]
      omega
    | succ i =>
      have sub := ih (fun j => c (j+1)) i lower upper
      have shifted : (fun j => reveal c (i+1) n (j+1)) = reveal (fun j => c (j+1)) i n := by
        funext j; simp [reveal]
      have zero : reveal c (i+1) n 0 = c 0 := by simp [reveal]
      simp only [remaining,shifted,zero]
      omega

private theorem strict_decrease (s : Snapshot) (c : Counts) (i n : Nat)
    (lower : c i < n) (upper : n ≤ (queue s i).length) :
    remaining s (reveal c i n) < remaining s c := by
  have cost := entries_change s c i n (Nat.le_of_lt lower) upper
  omega

/-- Any sender that offers a way to exclude the current word has genuinely
new evidence to give. Earlier entries on that FIFO are included automatically. -/
theorem fresh {snap : Inbox} {counts c d w i n}
    (bad : distinguish (report snap counts) c d = some w)
    (choice : (i,n) ∈ alternatives snap w) :
    counts i < n ∧ n ≤ (snap i).length := by
  have hit := mem_alternatives.mp choice
  constructor
  · exact Nat.lt_of_not_ge (fun old => (excluded_iff ..).mpr ⟨i,n,hit,old⟩ (witness_admitted bad))
  · obtain ⟨j,disagrees,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact difference_lt disagrees

private theorem admitted_at_cut {s w} (empty : alternatives s w = []) : Admits s w := by
  apply (admits_iff_words ..).mpr
  intro i
  cases eq : firstDifference (s i) (Buffered.incoming i w) with
  | none => rfl
  | some n =>
    have mem : (i,n+1) ∈ alternatives s w := mem_alternatives.mpr (by simp [needed,eq])
    simp [empty] at mem

private theorem shrinks {s : Snapshot} {counts c d w i n}
    (bad : distinguish (report (queue s) counts) c d = some w)
    (choice : (i,n) ∈ alternatives (queue s) w) :
    remaining s (reveal counts i n) < remaining s counts :=
  strict_decrease s counts i n (fresh bad choice).1 (fresh bad choice).2

inductive Rounds (s : Snapshot) (c d : Endpoint) : Counts → Type where
  | permit {counts} (ok : Equivalent (report (queue s) counts) c d) : Rounds s c d counts
  | refuse {counts} (word : List Port)
      (bad : distinguish (report (queue s) counts) c d = some word)
      (actual : Admits (queue s) word)
      (impossible : ∀ other, ¬Equivalent (report (queue s) other) c d) : Rounds s c d counts
  | disclose {counts} (word : List Port) (sender count : Nat)
      (bad : distinguish (report (queue s) counts) c d = some word)
      (choice : (sender,count) ∈ alternatives (queue s) word)
      (next : Rounds s c d (reveal counts sender count)) : Rounds s c d counts

private def inspect (s : Snapshot) (c d : Endpoint) (counts : Counts)
    (next : ∀ w i n, distinguish (report (queue s) counts) c d = some w →
      (i,n) ∈ alternatives (queue s) w → Rounds s c d (reveal counts i n)) : Rounds s c d counts :=
  match h : distinguish (report (queue s) counts) c d with
  | none => .permit (indistinguishable_iff.mp h)
  | some w =>
    match reply : alternatives (queue s) w with
    | [] => .refuse w h (admitted_at_cut reply) (by
        intro other safe
        obtain ⟨_,mem,_⟩ := required_reports h safe
        simp [reply] at mem)
    | (i,n) :: _ =>
      have mem : (i,n) ∈ alternatives (queue s) w := by simp [reply]
      .disclose w i n h mem (next w i n h mem)

private def collectDepth (s : Snapshot) (c d : Endpoint) :
    (limit : Nat) → (counts : Counts) → remaining s counts ≤ limit → Rounds s c d counts
  | 0, counts, bound => inspect s c d counts fun _ _ _ bad choice => by
      have less := shrinks bad choice
      exact False.elim (by omega)
  | limit+1, counts, bound => inspect s c d counts fun _ i n bad choice =>
      collectDepth s c d limit (reveal counts i n) (by have less := shrinks bad choice; omega)

/-- Select the first available answer. Other selections satisfy the same
decrease and the same bound. The empty list certifies impossibility. -/
def collect (s : Snapshot) (c d : Endpoint) (counts : Counts) : Rounds s c d counts :=
  collectDepth s c d (remaining s counts) counts (Nat.le_refl _)

def Rounds.disclosures : Rounds s c d counts → List (Nat × Nat)
  | .permit _ | .refuse .. => []
  | .disclose _ i n _ _ next => (i,n) :: next.disclosures

def Rounds.accepted : Rounds s c d counts → Bool
  | .permit _ => true
  | .refuse .. => false
  | .disclose _ _ _ _ _ next => next.accepted

def Rounds.finalCounts : Rounds s c d counts → Counts
  | .permit _ | .refuse .. => counts
  | .disclose _ _ _ _ _ next => next.finalCounts

def Rounds.entries : Rounds s c d counts → Nat
  | .permit _ | .refuse .. => 0
  | .disclose _ i n _ _ next => (n - counts i) + next.entries

/-- Disclosing only the new suffix transmits exactly the entries removed
from the outstanding count. A later request never charges an entry twice. -/
theorem entry_cost (run : Rounds s c d counts) :
    run.entries + remaining s run.finalCounts = remaining s counts := by
  induction run with
  | permit | refuse => simp [Rounds.entries,Rounds.finalCounts]
  | disclose _ i n bad choice _ ih =>
    have new := fresh bad choice
    simp only [Rounds.entries,Rounds.finalCounts,Nat.add_assoc,ih]
    exact (entries_change s _ i n (Nat.le_of_lt new.1) new.2).symm

/-- The initial number of unreported entries bounds the number of disclosures.
Query and acknowledgment traffic has a separate cost. -/
theorem bounded (run : Rounds s c d counts) : run.disclosures.length ≤ remaining s counts := by
  induction run with
  | permit | refuse => exact Nat.zero_le _
  | disclose _ i n bad choice _ ih =>
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (shrinks bad choice))

theorem outcome (run : Rounds s c d counts) :
    (run.accepted = true → Equivalent (report (queue s) run.finalCounts) c d) ∧
    (run.accepted = false → ∀ other, ¬Equivalent (report (queue s) other) c d) := by
  induction run with
  | permit ok => exact ⟨fun _ => ok,by simp [Rounds.accepted]⟩
  | refuse _ _ _ impossible => exact ⟨by simp [Rounds.accepted],fun _ => impossible⟩
  | disclose _ _ _ _ _ _ ih => exact ih

/-- Any choice policy succeeds exactly when some disclosure from this
snapshot can justify the installation. -/
theorem complete (run : Rounds s c d counts) :
    run.accepted = true ↔ ∃ other, Equivalent (report (queue s) other) c d := by
  constructor
  · exact fun yes => ⟨_,(outcome run).1 yes⟩
  · rintro ⟨other,safe⟩
    cases decision : run.accepted with
    | false => exact False.elim ((outcome run).2 decision other safe)
    | true => rfl

theorem full_snapshot (run : Rounds s c d counts) :
    run.accepted = true ↔ Equivalent (queue s) c d := by
  rw [complete]
  constructor
  · rintro ⟨other,safe⟩
    exact more_information (fun i => List.take_prefix (other i) (queue s i)) safe
  · intro safe
    refine ⟨fun i => (queue s i).length,?_⟩
    have full : report (queue s) (fun i => (queue s i).length) = queue s := by
      funext i; simp [report]
    rwa [full]


end Koto.Link.QueuedReplacement.Collection
