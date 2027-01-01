import Proof.KernelWorker
import Proof.KernelReturns

/-! Exact silent ranks, for every host and every number of pure binds.
    Internal evaluation does not consume an owner's chance to move. -/
namespace Koto.Kernel.Internal

open Koto.Observation Koto.Observation.Inspection
open Relational.Sequencing (answer)

variable {W : Type} {P : Program Bool} {g : Gate Bool W} {loans : Lifetime.Loans}
  {t : Clock W} {h : Installed.Host} {k n : Nat}

local notation "S" => machine P g loans

def binds : Nat → Term Bool
  | 0 => answer true
  | n+1 => .bind (answer true) (binds n)

def waiting (t : Clock W) (h : Installed.Host) (n : Nat) : Node Bool W :=
  ⟨.active (binds n),t,h⟩

theorem binds_typed (I : Interface Bool) (d : Row) (s : Sequence.State) (n : Nat)
    (Γ : Context Bool) : Typed I Γ d s (binds n) (fun _ => True) s := by
  induction n generalizing Γ with
  | zero => exact .ret (.lit trivial)
  | succ n ih => exact .bind (A := fun _ => True) (.ret (.lit trivial)) (ih _)

private theorem closed (σ : Nat → Atom Bool) : (binds n).sub σ = binds n := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih => simp [binds,Term.sub,answer,Atom.sub,ih]

theorem remove_one :
    advance P g loans (waiting t h (n+1)) .silent = some (waiting t h n) := by
  change some (Node.mk (.active ((binds n).sub (single true))) t h) = _
  rw [closed]
  rfl

theorem complete_binds : Delay S (waiting t h n) n (waiting t h 0) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons remove_one ih

private theorem remaining (p : Cut S (waiting t h n) es u) :
    ∃ j m, m ≤ n ∧ u = waiting t j m := by
  induction p with
  | start => exact ⟨_,_,Nat.le_refl _,rfl⟩
  | silent _ a ih =>
    obtain ⟨j,m,le,rfl⟩ := ih
    cases m with
    | zero => contradiction
    | succ m =>
      cases commutes.unique (remove_one (n := m)) a
      exact ⟨_,_,Nat.le_of_succ_le le,rfl⟩
  | @event _ _ c _ _ a ih =>
    obtain ⟨j,m,le,rfl⟩ := ih
    obtain ⟨ne,step⟩ := a
    cases c with
    | silent => contradiction
    | resume => contradiction
    | save => cases m <;> contradiction
    | io e =>
      cases e with
      | poll => cases m <;> contradiction
      | host e =>
        simp only [advance,waiting,Option.map_eq_some_iff] at step
        obtain ⟨_,_,rfl⟩ := step
        exact ⟨_,_,le,rfl⟩

private theorem length_le (p : Delay S (waiting t h n) i u) : i ≤ n := by
  induction n generalizing i with
  | zero =>
    cases p with
    | nil => exact Nat.le_refl _
    | cons step => contradiction
  | succ n ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons step tail =>
      cases commutes.unique (remove_one (n := n)) step
      exact Nat.succ_le_succ (ih tail)

theorem binds_iff :
    Realizable (observe S (probe P id)) (waiting t h n) (Node Bool W) k ↔ n ≤ k := by
  rw [node_iff]
  constructor
  · intro bound
    exact bound .start complete_binds
  · intro le es u i v p d
    obtain ⟨j,m,small,rfl⟩ := remaining p
    exact Nat.le_trans (length_le d) (Nat.le_trans small le)

theorem positive_delay {Y : Type} :
    ¬ Realizable (observe S (exactRead (Relational.read P id))) (waiting t h (n+1)) Y k := by
  intro h
  exact Nat.not_succ_le_zero _ (((immediate_iff id).mp h).1 .start complete_binds)

theorem spin_typed (I : Interface Bool) (d : Row) (s : Sequence.State) (a : RecursiveFunctions.Ty) :
    Typed I [] d s (.eval (.app RecursiveFunctions.loop .unit)) (I.eval a) s :=
  .eval (.app (RecursiveFunctions.loop_type .unit a) .unit)

theorem spin_unbounded {Y : Type} :
    ¬ Realizable (observe S (probe P id)) (Relational.spin t h) Y k := by
  intro ok
  have repeatable (i : Nat) : Delay S (Relational.spin t h) i (Relational.spin t h) := by
    induction i with
    | zero => exact .nil
    | succ i ih => exact .cons (Relational.silent_loop _ _) ih
  exact Nat.not_succ_le_self k (((worker_iff id).mp ok).1 .start (repeatable (k+1)))

end Koto.Kernel.Internal
