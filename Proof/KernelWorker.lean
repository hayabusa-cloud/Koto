import Proof.NormalizedWorker
import Proof.KernelInspection

/-! Bounded evaluation on ordinary kernel nodes. The implementation does
    not store histories, ranks, typing derivations or observation probes. -/
namespace Koto.Kernel.Internal
open Koto.Observation Koto.Observation.Inspection

variable {V W B : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {x y : Node V W} {k : Nat}

local notation "S" => machine P g loans

def normalize (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Nat → Node V W → Node V W
  | 0, u => u
  | n+1, u => match advance P g loans u .silent with
    | none => u
    | some v => normalize P g loans n v

def dispatch (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) (k : Nat)
    (u : Node V W) (c : Label V W) : Option (Node V W) :=
  match c with
  | .silent => none
  | _ => (advance P g loans u c).map (normalize P g loans k)

local notation "N" => normalize P g loans k

private theorem settles (limit : ∀ {i v}, Delay S x i v → i ≤ k) :
    Later S x ((N) x) ∧ Stable S ((N) x) := by
  induction k generalizing x with
  | zero =>
    exact ⟨⟨0,.nil⟩,fun v h => Nat.not_succ_le_zero _ (limit (.cons h .nil))⟩
  | succ n ih =>
    rw [normalize]
    cases step : advance P g loans x .silent with
    | none =>
      refine ⟨⟨0,.nil⟩,?_⟩
      intro v h
      cases step.symm.trans h
    | some u =>
      obtain ⟨⟨m,tail⟩,last⟩ := ih (x := u) (fun p =>
        Nat.le_of_succ_le_succ (limit (.cons step p)))
      exact ⟨⟨m+1,.cons step tail⟩,last⟩

theorem normalizes (bound : Bounded S x k) : Normalizes S x N :=
  fun cut => settles (bound cut)

theorem dispatch_iff (view : V → B) :
    dispatch P g loans k x c = some y ↔ worker S (probe P view) N x (.inl c) y := by
  change _ ↔ ∃ z, (c ≠ .silent ∧ advance P g loans x c = some z) ∧ (N) z = y
  cases c <;> simp [dispatch,Option.map_eq_some_iff]

theorem implements (bound : Bounded S x k) (view : V → B) :
    Ranked (observe S (probe P view)) (worker S (probe P view) N) (Distance S x) k ∧
      ∃ n, Distance S x x ((N) x) n :=
  ⟨ranked commutes bound (probe_recovers view) (normalizes bound),initial (normalizes bound)⟩

theorem infinite (bound : Bounded S x k) (view : V → B) (events) :
    Infinite (Weak (observe S (probe P view))) x events ↔
      Infinite (worker S (probe P view) N) ((N) x) events := by
  obtain ⟨sim,_,start⟩ := implements bound view
  exact sim.infinite start events

/-- A concrete worker on the original carrier suffices. No alternative
    state space, even an infinite one, can relax the silent rank bound. -/
theorem node_iff (view : V → B) :
    Realizable (observe S (probe P view)) x (Node V W) k ↔ Bounded S x k := by
  constructor
  · exact fun h => ((worker_iff view).mp h).1
  · intro bound
    obtain ⟨sim,n,start⟩ := implements bound view
    exact ⟨_,_,_,n,Inspection.deterministic commutes,sim,start⟩

end Koto.Kernel.Internal
