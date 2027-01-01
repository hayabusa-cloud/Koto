import Proof.RoleMinimum
import Proof.KernelWorker

/-! The executable worker with stable probes has exactly the same
    minimum as the polling table. No callback is run to establish it. -/
namespace Koto.Role.Recursive
open Koto.Observation Koto.Observation.Inspection

variable {s : Spec} {g : Branch.Code} {es : Entries} {loans : Lifetime.Loans}
  {slots : Installed.Slots} {x : Source} {n : Nat} {w : Worker}
  {B : Type}

local notation "P" => program s (keys es)
local notation "S" => Kernel.Internal.machine P gate loans

private theorem related_cut (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (cut : Cut S (entry s (keys es)) cs x) :
    ∃ v i, Related s g es slots loans x v i := by
  have law := ranked_budget ok slots loans
  induction cut with
  | start => exact ⟨_,1,start ok schema loans⟩
  | silent _ a ih =>
    obtain ⟨_,_,rel⟩ := ih
    have move := (Kernel.advance_iff rel.sound.1).mp a
    obtain ⟨_,_,next⟩ := law.decrease rel ⟨.silent,rfl,move⟩
    exact ⟨_,_,next⟩
  | @event _ _ c _ _ a ih =>
    obtain ⟨_,_,rel⟩ := ih
    have move := (Kernel.advance_iff rel.sound.1).mp a.2
    cases c with
    | io e =>
      obtain ⟨_,_,_,next⟩ := law.forward (e := .event e) rel move
      exact ⟨_,_,next⟩
    | silent => exact (a.1 rfl).elim
    | save | resume =>
      obtain ⟨_,_,next⟩ := law.decrease rel ⟨_,rfl,move⟩
      exact ⟨_,_,next⟩

private theorem delay_le (ok : check s g es = true)
    (rel : Related s g es slots loans x w n) (d : Delay S x i y) : i ≤ n := by
  induction d generalizing n with
  | nil => exact Nat.zero_le _
  | cons a _ ih =>
    have move := (Kernel.advance_iff rel.sound.1).mp a
    obtain ⟨_,lt,next⟩ := (ranked_budget ok slots loans).decrease rel ⟨.silent,rfl,move⟩
    exact Nat.le_trans (Nat.succ_le_succ (ih next)) lt

theorem evaluator_bound (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) :
    Bounded (Kernel.Internal.machine P gate loans) (entry s (keys es)) (budget s) := by
  intro cs u i v cut d
  obtain ⟨_,_,rel⟩ := related_cut ok schema cut
  exact Nat.le_trans (delay_le ok rel d) ((ranked_budget ok slots loans).bound rel)

/-- Exact even with permanent clock and owner access, for any view
    of the stable result. The worker keeps one ordinary kernel node. -/
theorem worker_budget_iff (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (view : Sequence.Value → B) (k : Nat) :
    Realizable (observe S (Kernel.Internal.probe P view)) (entry s (keys es)) Source k ↔
      budget s ≤ k := by
  constructor
  · rintro ⟨_,_,_,_,_,sim,rel⟩
    refine budget_lower (loans := loans) (M := observe S (Kernel.Internal.probe P view))
      ok ⟨fun h => h.advance,?_⟩ sim rel
    intro x e y h
    exact ⟨.inl (.io e),show (S).act x (.io e) y from ⟨by simp,h.advance⟩⟩
  · intro limit
    exact (Kernel.Internal.node_iff view).mpr
      (fun cut d => Nat.le_trans (evaluator_bound ok schema loans cut d) limit)

end Koto.Role.Recursive
