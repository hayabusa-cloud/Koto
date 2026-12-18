import Proof.Port

/-! Check a finite choice directly on the word that the endpoint executes.
    Only tests of the declared view and literal answers are admissible. -/
namespace Koto.Port.Choice

abbrev Rows := List (List Nat)

def observe (view : Word) (i : Nat) : Word → Option Nat
  | .lit a => some a
  | .choose cut test l r =>
    if test = view then
      if i < cut then observe view i l else observe view i r
    else none
  | _ => none

theorem eval {view word : Word} {i a : Nat} (ok : observe view i word = some a)
    {inputs : List Nat} (atView : view.eval inputs = i) : word.eval inputs = a := by
  induction word with
  | lit => simpa [observe, Word.eval] using ok
  | choose cut test l r _ left right =>
    by_cases h : test = view
    · subst test
      by_cases low : i < cut
      · simp [Word.eval, atView, low]
        exact left (by simpa [observe, low] using ok)
      · simp [Word.eval, atView, low]
        exact right (by simpa [observe, low] using ok)
    · simp [observe, h] at ok
  | _ => simp [observe] at ok

def allows (rows : Rows) (a : Nat) : Bool := rows.all (fun row => row.contains a)

def checkAt (view word : Word) (i : Nat) (rows : Rows) : Bool :=
  match rows, observe view i word with
  | row :: rest, some a =>
    allows (row :: rest) a && row.all (fun b => decide (a ≤ b) || !allows rest b)
  | _, _ => false

def checked (view word : Word) (size : Nat) (table : List Rows) : Bool :=
  table.length == size &&
    (List.range size).all (fun i => checkAt view word i (table[i]?.getD []))

def Common (rows : Rows) (a : Nat) : Prop := ∀ row ∈ rows, a ∈ row

theorem allows_iff {rows : Rows} {a : Nat} : allows rows a = true ↔ Common rows a := by
  simp [allows, Common, List.all_eq_true]

/-- Every state exposing this view gives the same least jointly permitted answer. -/
def Correct (view word : Word) (size : Nat) (table : List Rows) : Prop :=
  table.length = size ∧ ∀ i rows, table[i]? = some rows →
    rows ≠ [] ∧ ∃ a, Common rows a ∧ (∀ b, Common rows b → a ≤ b) ∧
      ∀ inputs, view.eval inputs = i → word.eval inputs = a

theorem sound {view word : Word} {size : Nat} {table : List Rows}
    (ok : checked view word size table = true) : Correct view word size table := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨len, all⟩ := ok
  refine ⟨len, ?_⟩
  intro i rows hr
  have hi := (List.getElem?_eq_some_iff.mp hr).choose
  have atI := List.all_eq_true.mp all i (List.mem_range.mpr (len ▸ hi))
  rw [hr, Option.getD_some] at atI
  cases rows with
  | nil => simp [checkAt] at atI
  | cons row rest =>
    cases e : observe view i word with
    | none => simp [checkAt, e] at atI
    | some a =>
      simp only [checkAt, e, Bool.and_eq_true] at atI
      refine ⟨by simp, a, allows_iff.mp atI.1, ?_, fun _ => eval e⟩
      intro b hb
      have permitted : allows rest b = true :=
        allows_iff.mpr fun s hs => hb s (List.mem_cons_of_mem _ hs)
      have least := List.all_eq_true.mp atI.2 b (hb row (by simp))
      simpa [permitted] using least

/-- Failure of any selector has a witness at one view. Each possible answer
    can have its own excluding row. -/
theorem obstruction (table : List Rows) :
    (¬ ∃ select : Nat → Nat, ∀ i rows, table[i]? = some rows → Common rows (select i)) ↔
      ∃ (i : Nat) (rows : Rows), table[i]? = some rows ∧ ∀ a, ∃ row ∈ rows, a ∉ row := by
  classical
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    have localChoice (i : Nat) : ∃ a, ∀ rows, table[i]? = some rows → Common rows a := by
      cases h : table[i]? with
      | none => exact ⟨0, by simp⟩
      | some rows =>
        have possible : ∃ a, Common rows a := by
          apply Classical.byContradiction
          intro impossible
          apply none
          refine ⟨i, rows, h, ?_⟩
          simpa [Common] using impossible
        obtain ⟨a, ha⟩ := possible
        exact ⟨a, by simpa using ha⟩
    exact bad ⟨fun i => (localChoice i).choose, fun i => (localChoice i).choose_spec⟩
  · rintro ⟨i, rows, mem, blocked⟩ ⟨select, good⟩
    obtain ⟨row, h, bad⟩ := blocked (select i)
    exact bad (good i rows mem row h)

end Koto.Port.Choice
