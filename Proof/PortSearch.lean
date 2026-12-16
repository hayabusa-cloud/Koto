import Std

/-! Complete finite search for a column subject to pair constraints.
    A successful leaf can depend on another, independent search. -/
namespace Koto.Port.Column

variable {X A : Type}

/-- Visit only the needed prefix even when the budget is generous. -/
private def pick (f : Nat → Option A) (start : Nat) : Nat → Option A
  | 0 => none
  | n + 1 => match f start with
    | none => pick f (start + 1) n
    | hit => hit

private theorem picked {f : Nat → Option A} {start n : Nat} {a : A}
    (ok : pick f start n = some a) : ∃ c, f c = some a := by
  induction n generalizing start with
  | zero => contradiction
  | succ n ih =>
    rw [pick] at ok
    cases h : f start with
    | none => rw [h] at ok; exact ih ok
    | some b => rw [h] at ok; exact ⟨start,h.trans ok⟩

private theorem missed {f : Nat → Option A} {start n : Nat}
    (no : pick f start n = none) (c : Nat) (le : start ≤ c) (lt : c < start + n) :
    f c = none := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [pick] at no
    cases h : f start with
    | none =>
      rw [h] at no
      by_cases same : start = c
      · exact same ▸ h
      exact ih no (by omega) (by omega)
    | some b => simp [h] at no

variable [DecidableEq X] (limit : Nat) (pair : X → X → Nat → Nat → Bool)
  (accept : (X → Nat) → Bool)

private def check (xs : List X) (f : X → Nat) :=
  xs.all fun x => decide (f x < limit) && xs.all fun y => pair x y (f x) (f y)

private def visit (done : List X) (f : X → Nat) : List X → Option (X → Nat)
  | [] => if accept f then some f else none
  | x :: todo => pick (fun c =>
    let g := fun y => if y = x then c else f y
    if check limit pair (x :: done) g then visit (x :: done) g todo else none) 0 limit

def search (xs : List X) := visit limit pair accept [] (fun _ => 0) xs

def Valid (f : X → Nat) : Prop :=
  (∀ x, f x < limit) ∧ (∀ x y, pair x y (f x) (f y)) ∧ accept f

private theorem success {done todo : List X} {f g}
    (cover : ∀ x, x ∈ done ∨ x ∈ todo) (good : check limit pair done f)
    (found : visit limit pair accept done f todo = some g) :
    Valid limit pair accept g := by
  induction todo generalizing done f with
  | nil =>
    rw [visit] at found
    split at found <;> try contradiction
    rename_i accepted
    cases found
    simp [check] at good
    have every : ∀ x, x ∈ done := by simpa using cover
    exact ⟨fun x => (good x (every x)).1,fun x y => (good x (every x)).2 y (every y),accepted⟩
  | cons x todo ih =>
    rw [visit] at found
    obtain ⟨c,ok⟩ := picked found
    dsimp only at ok
    split at ok
    · exact ih (by simp at cover ⊢; grind) ‹_› ok
    · contradiction

private theorem failure {done todo : List X} {f g}
    (cover : ∀ x, x ∈ done ∨ x ∈ todo) (same : ∀ x ∈ done, f x = g x)
    (no : visit limit pair accept done f todo = none) (ok : Valid limit pair accept g) :
    False := by
  induction todo generalizing done f with
  | nil =>
    have eq : f = g := funext fun x => same x (by simpa using cover x)
    simp [visit,eq,ok.2.2] at no
  | cons x todo ih =>
    let h := fun y => if y = x then g x else f y
    have agrees : ∀ y ∈ x :: done, h y = g y := by
      intro y mem
      simp only [h]
      split
      · subst y; rfl
      · exact same y ((List.mem_cons.mp mem).resolve_left ‹_›)
    have pass : check limit pair (x :: done) h := by
      simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
      intro y mem
      rw [agrees y mem]
      exact ⟨ok.1 y,fun z hz => by rw [agrees z hz]; exact ok.2.1 y z⟩
    rw [visit] at no
    have skip := missed no (g x) (Nat.zero_le _) (by simpa using ok.1 x)
    dsimp only at skip
    rw [ite_eq_left pass] at skip
    exact ih (by simp at cover ⊢; grind) agrees skip

/-- Entries already on the wire are part of the initial assignment.
    Only new rows take part in the branching search. -/
def extend (fixed : X → Option Nat) (xs : List X) :=
  let done := xs.filter fun x => (fixed x).isSome
  let seed := fun x => (fixed x).getD 0
  if check limit pair done seed then
    visit limit pair accept done seed (xs.filter fun x => (fixed x).isNone)
  else none

def Keeps (fixed : X → Option Nat) (f : X → Nat) :=
  ∀ x c, fixed x = some c → f x = c

private theorem unvisited {done todo : List X} {f g}
    (yes : visit limit pair accept done f todo = some g) (z : X) (miss : z ∉ todo) :
    g z = f z := by
  induction todo generalizing done f with
  | nil =>
    rw [visit] at yes
    split at yes <;> grind
  | cons x todo ih =>
    rw [visit] at yes
    obtain ⟨c,h⟩ := picked yes
    dsimp only at h
    split at h
    · have m : z ≠ x ∧ z ∉ todo := by simpa using miss
      simpa [m.1] using ih h m.2
    · contradiction

variable {xs : List X} (all : ∀ x, x ∈ xs)

omit [DecidableEq X] in
include all in
private theorem covers (fixed : X → Option Nat) (x : X) :
    x ∈ xs.filter (fun y => (fixed y).isSome) ∨ x ∈ xs.filter (fun y => (fixed y).isNone) := by
  cases h : fixed x <;> simp [all,h]

include all in
theorem extend_sound {fixed : X → Option Nat} {f : X → Nat}
    (ok : extend limit pair accept fixed xs = some f) :
    Valid limit pair accept f ∧ Keeps fixed f := by
  simp only [extend] at ok
  split at ok
  · refine ⟨success _ _ _ (covers all fixed) (by assumption) ok,?_⟩
    intro x c eq
    simpa [eq] using unvisited _ _ _ ok x (by simp [eq])
  · contradiction

include all in
theorem extend_complete {fixed : X → Option Nat} {f : X → Nat}
    (ok : Valid limit pair accept f) (kept : Keeps fixed f) :
    (extend limit pair accept fixed xs).isSome := by
  have same (x) (m : x ∈ xs.filter fun y => (fixed y).isSome) :
      (fixed x).getD 0 = f x := by
    cases e : fixed x with
    | none => simp [e] at m
    | some c => exact (kept x c e).symm
  have pass : check limit pair (xs.filter fun y => (fixed y).isSome)
      (fun x => (fixed x).getD 0) := by
    simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    intro x hx
    rw [same x hx]
    exact ⟨ok.1 x,fun y hy => by rw [same y hy]; exact ok.2.1 x y⟩
  simp only [extend,pass,↓reduceIte]
  cases h : visit limit pair accept _ _ (xs.filter fun y => (fixed y).isNone) with
  | none => exact False.elim (failure _ _ _ (covers all fixed) same h ok)
  | some => rfl

include all

theorem sound {f : X → Nat} (ok : search limit pair accept xs = some f) :
    Valid limit pair accept f :=
  success limit pair accept (fun x => .inr (all x)) rfl ok

theorem complete {f : X → Nat} (ok : Valid limit pair accept f) :
    (search limit pair accept xs).isSome := by
  cases h : search limit pair accept xs with
  | none => exact False.elim (failure limit pair accept (fun x => .inr (all x))
      (by simp) h ok)
  | some => rfl

omit all

section Budget

variable (choose : Nat → Option A)

def first (start : Nat) : Nat → Option (Nat × A)
  | 0 => none
  | fuel + 1 => match choose start with
    | some f => some (start,f)
    | none => first (start+1) fuel

theorem first_spec (fits : Nat → A → Prop)
    (found : ∀ {n f}, choose n = some f → fits n f)
    (possible : ∀ {n f}, fits n f → (choose n).isSome) (fuel start : Nat) :
    match first choose start fuel with
    | some (k,f) => fits k f ∧ ∀ m g, start ≤ m → fits m g → k ≤ m
    | none => ∀ m g, start ≤ m → m < start + fuel → ¬ fits m g := by
  induction fuel generalizing start with
  | zero =>
    rw [first]
    exact fun _ _ h k => False.elim ((Nat.not_lt.mpr h) k)
  | succ fuel ih =>
    rw [first]
    cases h : choose start with
    | some f => exact ⟨found h,fun _ _ le _ => le⟩
    | none =>
      have skip (g) : ¬ fits start g := fun ok => by
        have bad := possible ok
        simp [h] at bad
      specialize ih (start+1)
      dsimp only
      cases e : first choose (start+1) fuel with
      | some a =>
        rw [e] at ih
        refine ⟨ih.1,fun m g le good => ih.2 m g ?_ good⟩
        exact Nat.lt_of_le_of_ne le fun eq => skip g (eq.symm ▸ good)
      | none =>
        rw [e] at ih
        intro m g le lt good
        exact ih m g (Nat.lt_of_le_of_ne le fun eq => skip g (eq.symm ▸ good)) (by omega) good

end Budget

end Koto.Port.Column
