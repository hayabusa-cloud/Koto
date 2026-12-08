import Proof.OwnershipPlan

/-! Distinguish two cleanup programs by holding at most one input on loan and
    counting successful polls. The observer supplies no release operands. -/
namespace Koto.LoanObservation

open Sequence (Resource)
open OwnershipPlan (instructions)

def capacity (held : Option Resource) : List Resource → Nat
  | [] => 0
  | r :: rest => if some r = held then 0 else capacity held rest + 1

private theorem absent {word : List Resource} (h : ∀ r ∈ word, some r ≠ held) :
    capacity held word = word.length := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    simp [capacity,h a List.mem_cons_self,ih (fun r m => h r (List.mem_cons_of_mem _ m))]

/-- Distinct handles are identifiable by the first poll their loan prevents. -/
theorem capacity_injective {owned xs ys : List Resource}
    (distinctX : xs.Nodup) (distinctY : ys.Nodup) (inputs : xs ⊆ owned)
    (seen : ∀ held : Option Resource, (∀ r ∈ held.toList, r ∈ owned) →
       capacity held xs = capacity held ys) : xs = ys := by
  have lengthEq : xs.length = ys.length := by
    simpa only [absent (held:=none) (fun _ _ => by simp)] using seen none (by simp)
  induction xs generalizing ys with
  | nil => simpa using lengthEq.symm
  | cons x tail ih =>
    cases ys with
    | nil => simp at lengthEq
    | cons y rest =>
      have test := seen (some x) (by simpa using inputs List.mem_cons_self)
      have head : y = x := by
        by_cases ne : y = x
        · exact ne
        · simp [capacity,ne] at test
      subst y
      have dx := List.nodup_cons.mp distinctX
      have dy := List.nodup_cons.mp distinctY
      have lengths : tail.length = rest.length := by simpa using lengthEq
      have same held (legal : ∀ r ∈ (held : Option Resource).toList, r ∈ owned) :
          capacity held tail = capacity held rest := by
        by_cases eq : some x = held
        · subst held
          rw [absent (held:=some x) (word:=tail) (fun r m h => dx.1 ((Option.some.inj h) ▸ m)),
              absent (held:=some x) (word:=rest) (fun r m h => dy.1 ((Option.some.inj h) ▸ m))]
          exact lengths
        · simpa [capacity,eq] using seen held legal
      exact congrArg (x :: ·) (ih dx.2 dy.2 (fun _ m => inputs (List.mem_cons_of_mem _ m)) same lengths)

/-- One test request is admitted before the first poll. Its loan may be empty. -/
def key : Lifetime.Key := ⟨0,0⟩
def loans (held : Option Resource) : Lifetime.Loans := fun _ => held.toList

private def state (word owned past : List Resource) : Execution.State :=
  ⟨⟨(instructions word).raise,⟨owned,none⟩⟩,⟨[key],[key],[],[],past⟩⟩

/-- The harness polls the current endpoint instruction, with no operand supplied by its caller. -/
def poll (held : Option Resource) (s : Execution.State) : Option Execution.State :=
  match s.source.program with
  | .pure _ => none
  | .seq a _ => Execution.advance (loans held) s (.poll a ⟨0,.ok⟩)

theorem poll_iff {s next : Execution.State} :
    poll held s = some next ↔ ∃ a, Execution.Step (loans held) s (.poll a ⟨0,.ok⟩) next := by
  obtain ⟨⟨p,initial⟩,life⟩ := s
  cases p with
  | pure v =>
    constructor
    · intro h; cases h
    · rintro ⟨a,step⟩; cases step
  | seq a rest =>
    constructor
    · intro h; exact ⟨a,Execution.advance_iff.mp h⟩
    · rintro ⟨b,step⟩
      cases step with
      | commit valid flow => exact Execution.advance_iff.mpr (.commit valid flow)
      | wait pending => exact False.elim (pending rfl)

def permits (held : Option Resource) : Nat → Execution.State → Bool
  | 0, _ => true
  | n + 1, s => match poll held s with
    | some next => permits held n next
    | none => false

def experiment (owned word : List Resource) (held : Option Resource) (n : Nat) : Bool :=
  let initial : Execution.State := ⟨⟨(instructions word).raise,⟨owned,none⟩⟩,{}⟩
  match Execution.advance (loans held) initial (.host (.admit key)) with
  | none => false
  | some first => permits held n first

private theorem admit (owned word : List Resource) (legal : ∀ r ∈ held.toList, r ∈ owned) :
    Execution.advance (loans held) ⟨⟨(instructions word).raise,⟨owned,none⟩⟩,{}⟩ (.host (.admit key)) =
      some (state word owned []) := by
  simpa [Execution.advance,Execution.HostAllowed,Lifetime.advance,loans,state] using legal

private theorem next_poll {r : Resource} (ownedHere : r ∈ owned) (fresh : r ∉ past) :
    poll held (state (r::rest) owned past) =
      if some r = held then none else some (state rest (owned.erase r) (r::past)) := by
  cases held with
  | none => simp [poll,state,instructions,Sequence.Flat.raise,Execution.advance,Execution.retire,
      Sequence.Action.advance,Lifetime.advance,Lifetime.Clear,loans,ownedHere,fresh]
  | some b =>
    by_cases eq : r = b <;> simp [poll,state,instructions,Sequence.Flat.raise,Execution.advance,Execution.retire,
      Sequence.Action.advance,Lifetime.advance,Lifetime.Clear,loans,ownedHere,fresh,eq]

private theorem bound {word owned past : List Resource} (distinct : word.Nodup)
    (inputs : word ⊆ owned) (fresh : ∀ r ∈ word, r ∉ past) :
    permits held n (state word owned past) = true ↔ n ≤ capacity held word := by
  induction word generalizing owned past n with
  | nil => cases n <;> simp [permits,poll,state,instructions,Sequence.Flat.raise,capacity]
  | cons r rest ih =>
    cases n with
    | zero => simp [permits]
    | succ n =>
      have hd := List.nodup_cons.mp distinct
      have rem : rest ⊆ owned.erase r := fun a h =>
        (List.mem_erase_of_ne (show a ≠ r from fun eq => hd.1 (eq ▸ h))).mpr (inputs (List.mem_cons_of_mem _ h))
      have untouched (a) (m : a ∈ rest) : a ∉ r::past := by
        simp only [List.mem_cons,not_or]
        exact ⟨fun eq => hd.1 (eq ▸ m),fresh _ (List.mem_cons_of_mem _ m)⟩
      simp only [permits,next_poll (inputs List.mem_cons_self) (fresh _ List.mem_cons_self),capacity]
      by_cases eq : some r = held
      · simp [eq]
      · simpa [eq] using ih (n:=n) hd.2 rem untouched

/-- The exact successful-poll counts in the real coupled checker, starting with an empty ledger. -/
theorem experiment_iff (distinct : word.Nodup) (inputs : word ⊆ owned)
    (legal : ∀ r ∈ held.toList, r ∈ owned) :
    experiment owned word held n = true ↔ n ≤ capacity held word := by
  simpa [experiment,admit owned word legal] using
    (bound (held:=held) (n:=n) distinct inputs (past:=[]) (by simp))

theorem distinguish {xs ys owned : List Resource} (dx : xs.Nodup) (dy : ys.Nodup)
    (ix : xs ⊆ owned) (iy : ys ⊆ owned) :
    xs = ys ↔ ∀ held : Option Resource, (∀ r ∈ held.toList, r ∈ owned) →
      ∀ n, experiment owned xs held n = experiment owned ys held n := by
  constructor
  · rintro rfl; simp
  · intro seen
    apply capacity_injective dx dy ix
    intro held legal
    have both n : n ≤ capacity held xs ↔ n ≤ capacity held ys := by
      rw [← experiment_iff dx ix legal,← experiment_iff dy iy legal,seen held legal n]
    exact Nat.le_antisymm ((both _).mp (Nat.le_refl _)) ((both _).mpr (Nat.le_refl _))

private theorem released_inputs (d : LexicalOwnership.Eval .lexical s e v out word)
    (unique : (s.map Prod.snd).Nodup) : word.Nodup ∧ word ⊆ s.map Prod.snd := by
  have counts (r : Resource) : word.count r ≤ (s.map Prod.snd).count r := by
    have h := d.conserves r; unfold LexicalOwnership.count at h; omega
  constructor
  · exact List.nodup_iff_count.mpr (fun r => Nat.le_trans (counts r) (List.nodup_iff_count.mp unique r))
  · intro r member
    exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr member) (counts r))

/-- Comparing the symbolic return and successful-poll tests gives the same decision
    as source equivalence for the ground language. Each test uses a legal loan. -/
theorem source_equivalence {s : LexicalOwnership.Schema} (fresh : (s.map Prod.fst).Nodup)
    {e f : LexicalOwnership.Term t} (left : OwnershipPlan.compile e s = some p)
    (right : OwnershipPlan.compile f s = some q) :
    OwnershipPlan.equivalent? s e f = some true ↔ p.value = q.value ∧
      ∀ held : Option Resource, (∀ r ∈ held.toList, r ∈ (OwnershipPlan.origins s).map Prod.snd) →
      ∀ n, experiment ((OwnershipPlan.origins s).map Prod.snd) p.releases held n =
           experiment ((OwnershipPlan.origins s).map Prod.snd) q.releases held n := by
  have unique := OwnershipPlan.distinct_origins fresh
  have a := released_inputs ((OwnershipPlan.compile_spec ..).mp left) unique
  have b := released_inputs ((OwnershipPlan.compile_spec ..).mp right) unique
  have decision : OwnershipPlan.equivalent? s e f = some true ↔ p.observation = q.observation := by
    simp [OwnershipPlan.equivalent?,left,right,fresh]
  rw [decision]
  change (p.value,p.releases) = (q.value,q.releases) ↔ _
  rw [Prod.mk.injEq,distinguish a.1 b.1 a.2 b.2]

end Koto.LoanObservation
