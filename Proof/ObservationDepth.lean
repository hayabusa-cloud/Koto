import Proof.EndpointBehavior

namespace Koto.ObservationDepth

open Branch (Program Typed)
open EndpointBehavior (observe next normal)
open HandlerCut (frontier)
open Sequence (Session)

/-- Agreement on the current offer or return after every test of at most this many commitments. -/
def Agree (n : Nat) (p q : Program) : Prop :=
  ∀ bs : List Bool, bs.length ≤ n → observe p bs = observe q bs

/-- At zero the two current frontiers are visible. Each subsequent
successful poll spends one round. -/
def Round : Nat → Program → Program → Prop
  | 0, p, q => frontier p = frontier q
  | n+1, p, q => frontier p = frontier q ∧ ∀ b, Round n (next p b) (next q b)

theorem rounds_iff (n : Nat) (p q : Program) : Round n p q ↔ Agree n p q := by
  induction n generalizing p q with
  | zero =>
    constructor
    · intro same bs len
      obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by omega)
      exact same
    · intro h
      exact h [] (by simp)
  | succ n ih =>
    constructor
    · rintro ⟨same,tails⟩ bs len
      cases bs with
      | nil => exact same
      | cons b word => exact (ih ..).mp (tails b) word (by simpa using len)
    · intro h
      refine ⟨h [] (by simp),fun b => (ih ..).mpr ?_⟩
      intro word len
      exact h (b::word) (by simpa using len)

private theorem all_from_left (p q : Program) (h : Agree p.depth p q) :
    ∀ bs, observe p bs = observe q bs := by
  induction p generalizing q with
  | pure v =>
    have head := h [] (by simp)
    cases q with
    | pure u =>
      have value : v = u := by simpa [observe,frontier] using head
      subst u
      exact fun _ => rfl
    | seq _ _ => cases head
    | receive _ _ => cases head
  | seq a p ih =>
    intro bs
    cases bs with
    | nil => exact h [] (by simp)
    | cons b rest =>
      apply ih (q := next q b) _ rest
      intro word len
      exact h (b::word) (by simpa [Program.depth] using len)
  | receive p f yes no =>
    intro bs
    cases bs with
    | nil => exact h [] (by simp)
    | cons b rest =>
      cases b with
      | true =>
        apply yes (q := next q true) _ rest
        intro word len
        exact h (true::word) (by simp [Program.depth]; omega)
      | false =>
        apply no (q := next q false) _ rest
        intro word len
        exact h (false::word) (by simp [Program.depth]; omega)

/-- Either endpoint bounds all joint tests. A mismatch just beyond the
shorter program's last action is already visible as a different offer or return. -/
theorem finite_adequacy (p q : Program) :
    Agree (min p.depth q.depth) p q ↔ normal p = normal q := by
  constructor
  · intro tests
    apply EndpointBehavior.normal_iff_tests.mpr
    by_cases size : p.depth ≤ q.depth
    · exact all_from_left p q (by simpa [Nat.min_eq_left size] using tests)
    · have enough : q.depth ≤ p.depth := by omega
      have other : Agree q.depth q p := fun bs hlen =>
        (tests bs (by simpa [Nat.min_eq_right enough] using hlen)).symm
      exact fun bs => (all_from_left q p other bs).symm
  · exact fun eq bs _ => EndpointBehavior.normal_iff_tests.mp eq bs

/-- The logical test depth also decides the existing freely responding
host semantics, with ownership and an arbitrary initial loan ledger. -/
theorem host_iff (typed : Typed p s out) (wf : s.WF)
    (fresh : EndpointBehavior.Fresh s life) (loans : Lifetime.Loans) :
    Round (min p.depth q.depth) p q ↔ HandlerCut.Equivalent loans s life p q :=
  (rounds_iff ..).trans ((finite_adequacy ..).trans (EndpointBehavior.physical_iff typed wf fresh).symm)

/-- A closed session with a Boolean return after its close. -/
def input : Nat → Session
  | 0 => .end
  | n+1 => .recv .unit (input n)

def endpoint : Nat → Bool → Program
  | 0, v => .seq .close (.pure (.bool v))
  | n+1, v => .seq (.recv .unit) (endpoint n v)

theorem admitted (n : Nat) (v : Bool) :
    Typed (endpoint n v) ⟨[], some (input n)⟩ ⟨.bool,⟨[],none⟩⟩ := by
  induction n with
  | zero => exact .seq .close .pure
  | succ n ih => exact .seq .recv ih

theorem depth (n : Nat) (v : Bool) : (endpoint n v).depth = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [endpoint, Program.depth, ih]

theorem inconclusive (n : Nat) : Agree n (endpoint n true) (endpoint n false) := by
  induction n with
  | zero =>
    intro bs len
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by omega)
    rfl
  | succ n ih =>
    intro bs len
    cases bs with
    | nil => rfl
    | cons b tail => exact ih tail (by simpa using len)

theorem separating (n : Nat) (v : Bool) :
    observe (endpoint n v) (List.replicate (n+1) false) = .returned (.bool v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- The bound is sharp at every positive depth using well-typed
endpoints that close the same session and retain no resource. -/
theorem sharp (n : Nat) :
    Agree n (endpoint n true) (endpoint n false) ∧
    ¬ Agree (n+1) (endpoint n true) (endpoint n false) := by
  refine ⟨inconclusive n,?_⟩
  intro h
  have eq := h (List.replicate (n+1) false) (by simp)
  rw [separating,separating] at eq
  cases eq

end Koto.ObservationDepth
