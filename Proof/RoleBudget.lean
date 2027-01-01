import Proof.RoleProgram

/-! Peak silent work in a single turn. The call at startup costs one.
    A committed poll pays for substitution, a receive also tests the bit,
    and an immediate back edge enters the next state in the same interval. -/
namespace Koto.Role.Recursive

def restart : Plan → Nat
  | .again _ => 1
  | _ => 0

def peak : Plan → Nat
  | .again _ | .done => 1
  | .send _ p => max (restart p + 1) (peak p)
  | .receive y n => max (max (restart y + 2) (peak y)) (max (restart n + 2) (peak n))

def repeats : Plan → Prop
  | .again _ => True
  | .done => False
  | .send _ p => repeats p
  | .receive y n => repeats y ∨ repeats n

def first (s : Spec) := (enter s s.start).getD .done

def budget (s : Spec) := peak (first s)

theorem peak_bounds (p : Plan) : 1 ≤ peak p ∧ peak p ≤ 3 := by
  have le (q : Plan) : restart q ≤ 1 := by cases q <;> simp [restart]
  induction p with
  | again | done => simp [peak]
  | send _ p ih => have := le p; rw [peak]; omega
  | receive y n _ _ => have := le y; have := le n; rw [peak]; omega

theorem cleanup_peak (rs : List Sequence.Resource) : peak (Execution.cleanup rs) = 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h : restart (Execution.cleanup rs) = 0 := by cases rs <;> rfl
    change max (restart (Execution.cleanup rs) + 1) (peak (Execution.cleanup rs)) = 1
    rw [h,ih]; rfl

/-- A turn with a reachable back edge dominates every other turn
    with the same session word, whatever data the next state receives. -/
theorem dominates {p q : Plan} (f : Follows rs w p) (loop : repeats p)
    (other : Follows rs w q) : restart q ≤ restart p ∧ peak q ≤ peak p := by
  induction f generalizing q with
  | recur =>
    cases other with
    | recur => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | finish =>
      change 0 ≤ 1 ∧ max (restart (Execution.cleanup rs) + 1) (peak (Execution.cleanup rs)) ≤ 1
      have h : restart (Execution.cleanup rs) = 0 := by cases rs <;> rfl
      rw [h,cleanup_peak]; decide
  | finish =>
    have stop : ¬ repeats (Execution.cleanup rs) := by
      clear loop other
      induction rs with
      | nil => exact fun h => h.elim
      | cons _ _ ih => exact ih
    exact (stop loop).elim
  | send _ ih =>
    cases other with
    | send h =>
      have := ih loop h
      refine ⟨Nat.le_refl 0,?_⟩
      rw [peak,peak]; omega
  | @recv _ y n _ _ iy ino =>
    cases other with
    | recv a b =>
      refine ⟨Nat.le_refl 0,?_⟩
      rw [peak,peak]
      rcases (show repeats y ∨ repeats n from loop) with h | h
      · have := iy h a; have := iy h b; omega
      · have := ino h a; have := ino h b; omega

/-- Retain the possibility of recurrence as well as the numeric bound.
    A terminal first turn can coexist with unreachable looping entries. -/
structure Within (s : Spec) (p : Plan) : Prop where
  le : peak p ≤ budget s
  loop : repeats p → repeats (first s)

end Koto.Role.Recursive
