import Std

/-! Custody of one physical request context while other accepted controls
    still refer to its token. The observation is the context handed back. -/
namespace Koto.ControlCustody

structure Entry (C : Type) where
  pending : Nat
  terminal : Option C
  deriving DecidableEq, Repr

inductive Event (C : Type) where
  | borrow
  | drop
  | finish (ctx : C)
  deriving DecidableEq, Repr

/-- The Go table holds only positive counts. The completed target itself
    accounts for its context while the entry is present. -/
def row (s : Entry C) : Option (Entry C) := if s.pending = 0 then none else some s

def released (s : Entry C) : Option C := if s.pending = 0 then s.terminal else none

theorem row_pending (s : Entry C) :
    ((row s).getD ⟨0,none⟩).pending = s.pending := by
  by_cases z : s.pending = 0 <;> simp [row,z]

/-- Two's-complement signed arithmetic with maximum value limit. For
    a Go int of width w, the modulus is 2^w and limit is 2^(w-1)-1. -/
def signed (limit : Nat) (z : Int) := z.bmod (2 * (limit + 1))

theorem signed_exact {z : Int} {limit : Nat} (nonnegative : 0 ≤ z) (fits : z ≤ (limit : Int)) :
    signed limit z = z := by
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem signed_increment (room : n < limit) :
    (signed limit ((n : Int) + 1)).toNat = n + 1 := by
  rw [signed_exact (z := (n : Int) + 1) (limit := limit) (by omega) (by omega)]
  omega

theorem signed_decrement (positive : 0 < n) (fits : n ≤ limit) :
    signed limit ((n : Int) - 1) = ((n - 1 : Nat) : Int) := by
  rw [signed_exact (z := (n : Int) - 1) (limit := limit) (by omega) (by omega)]
  omega

def advance (s : Entry C) : Event C → Entry C
  | .borrow => {s with pending := s.pending + 1}
  | .drop => {s with pending := s.pending - 1}
  | .finish ctx => {s with terminal := some ctx}

/-- The limit is the largest count representable by the host. The history
    concerns one incarnation, up to its first hand-back. -/
def Admits (limit : Nat) (s : Entry C) (e : Event C) : Prop :=
  released s = none ∧ match e with
    | .borrow => s.pending < limit
    | .drop => 0 < s.pending
    | .finish _ => s.terminal = none

/-- One step on the projected Go map, returning the updated entry and
    the context passed to the pool or to the reserved-slot reset. -/
def step (slot : Option (Entry C)) : Event C → Option (Entry C) × Option C
  | .borrow =>
    let h := slot.getD ⟨0,none⟩
    (some {h with pending := h.pending + 1}, none)
  | .drop =>
    let h := slot.getD ⟨0,none⟩
    let remaining := h.pending - 1
    if remaining != 0 then (some {h with pending := remaining}, none)
    else (none, h.terminal)
  | .finish ctx =>
    match slot with
    | some h => (some {h with terminal := some ctx}, none)
    | none => (none, some ctx)

theorem step_refines {s : Entry C} (ok : Admits limit s e) :
    step (row s) e = (row (advance s e), released (advance s e)) := by
  obtain ⟨n,t⟩ := s
  cases e with
  | borrow =>
    cases n <;> simp_all [Admits, advance, row, released, step]
  | drop =>
    cases n with
    | zero => simp [Admits] at ok
    | succ n => cases n <;> simp [advance, row, released, step]
  | finish ctx => cases n <;> simp [advance, row, released, step]

inductive Run (limit : Nat) : Entry C → List (Event C) → Entry C → Prop where
  | nil : Run limit s [] s
  | cons : Admits limit s e → Run limit (advance s e) es f → Run limit s (e :: es) f

def replayWith (nextStep : Option (Entry C) → Event C → Option (Entry C) × Option C)
    (slot : Option (Entry C)) : List (Event C) → Option (Entry C) × List C
  | [] => (slot, [])
  | e :: es =>
    let (next, handedBack) := nextStep slot e
    let (last, rest) := replayWith nextStep next es
    (last, handedBack.toList ++ rest)

abbrev replay (slot : Option (Entry C)) (es : List (Event C)) := replayWith step slot es

theorem count_bounded (r : Run limit s es f) (fits : s.pending ≤ limit) : f.pending ≤ limit := by
  induction r with
  | nil => exact fits
  | cons ok tail ih =>
    apply ih
    cases e : ‹Event _› <;> simp_all [Admits,advance] <;> omega

/-- Every admitted interleaving hands back the actual target context once,
    exactly when the target has finished and its incoming count reaches zero. -/
theorem replayWith_exact (op : Option (Entry C) → Event C → Option (Entry C) × Option C)
    (one : ∀ {x : Entry C} {e}, x.pending ≤ limit → Admits limit x e →
      op (row x) e = (row (advance x e), released (advance x e)))
    (r : Run limit s es f) (fits : s.pending ≤ limit) :
    (replayWith op (row s) es).1 = row f ∧
    (released s).toList ++ (replayWith op (row s) es).2 = (released f).toList := by
  induction r with
  | nil => simp [replayWith]
  | cons ok tail ih =>
    simp only [replayWith, one fits ok, ok.1, Option.toList_none, List.nil_append]
    exact ih (count_bounded (.cons ok .nil) fits)

theorem replay_exact (r : Run limit s es f) (fits : s.pending ≤ limit) :
    (replay (row s) es).1 = row f ∧
    (released s).toList ++ (replay (row s) es).2 = (released f).toList :=
  replayWith_exact step (fun _ ok => step_refines ok) r fits

/-- A control can itself be a target. Its outgoing reference is discharged
    before its own terminal observation, even when the tokens coincide. -/
def terminalEvents (outgoing : Option Nat) (self observed : Nat) (ctx : C) : List (Event C) :=
  (if outgoing = some observed then [.drop] else []) ++
    (if self = observed then [.finish ctx] else [])

theorem self_target (tok : Nat) (ctx : C) :
    terminalEvents (some tok) tok tok ctx = [.drop,.finish ctx] := by simp [terminalEvents]

/-- Probing with a prefix of the outstanding control terminals is legal for
    both parked targets. A probe observes the context actually handed back. -/
theorem drop_prefix {ctx : C} (n k : Nat) (can : k ≤ n) (limit : Nat) :
    Run limit ⟨n,some ctx⟩ (List.replicate k .drop) ⟨n-k,some ctx⟩ := by
  induction k generalizing n with
  | zero => simpa using (Run.nil (limit := limit) (s := ⟨n,some ctx⟩))
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ]
      exact .cons (by simp [Admits, released]) (by simpa [advance] using ih n (by omega))

theorem observed_drop_prefix (ctx : C) (n k : Nat) (parked : 0 < n) (can : k ≤ n) :
    (replay (row ⟨n,some ctx⟩) (List.replicate k .drop)).2 =
      if k = n then [ctx] else [] := by
  have out := (replay_exact (drop_prefix (ctx := ctx) n k can n) (Nat.le_refl n)).2
  by_cases done_ : k = n
  · subst k
    simpa [released, Nat.ne_of_gt parked] using out
  · have left : n-k ≠ 0 := by omega
    simpa [released, Nat.ne_of_gt parked, done_, left] using out

/-- Count and identity are both necessary to predict every legal hand-back
    observation. Distinct counts already differ on the shorter common prefix. -/
theorem parked_equiv_iff (a b : Nat) (x y : C) (ha : 0 < a) (hb : 0 < b) :
    (∀ k, k ≤ a → k ≤ b →
      (replay (row ⟨a,some x⟩) (List.replicate k .drop)).2 =
      (replay (row ⟨b,some y⟩) (List.replicate k .drop)).2) ↔ a = b ∧ x = y := by
  constructor
  · intro tests
    have observe k ka kb := (observed_drop_prefix x a k ha ka).symm.trans
      ((tests k ka kb).trans (observed_drop_prefix y b k hb kb))
    by_cases less : a < b
    · have bad := observe a (by omega) (by omega)
      simp [Nat.ne_of_lt less] at bad
    · by_cases equal : a = b
      · subst b
        exact ⟨rfl,by simpa using observe a (by omega) (by omega)⟩
      · have bad := observe b (by omega) (by omega)
        simp [Ne.symm equal] at bad
  · rintro ⟨rfl,rfl⟩ _ _ _
    rfl

end Koto.ControlCustody
