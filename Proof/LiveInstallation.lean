import Proof.CapacityMonitor

/-! Live FIFO changes justified by independently reported local commitments. -/
namespace Koto.Link.Buffered.Resize.Reports

open Koto.Lifetime.Causal (Below)

/-- A changed lane takes its width from an authorized proposal. Each lane
    can use a different proposal or a different truthful earlier report. -/
def Installation (old current next : Capacity) (s : Room n) (base : Fin n → Nat) (w : List Turn) : Prop :=
  ∀ r, next r ≠ current r → ∃ lower proposal,
    Below lower (positions base w) ∧ Authorized old proposal s base lower ∧ proposal r = next r

theorem install {old current next} {s u : Room n} (run : Run old s w u) (fit : Fits old s.queues)
    (safe : Fits current u.queues ∧ SameBehavior old current u u)
    (change : Installation old current next s base w) :
    Fits next u.queues ∧ SameBehavior old next u u := by
  have here := run_fits run fit
  apply (capacity_iff u here).mpr
  intro r
  by_cases eq : next r = current r
  · rw [eq]; exact ((capacity_iff u here).mp safe) r
  · obtain ⟨lower,proposal,seen,allowed,source⟩ := change r eq
    rw [← source]
    exact ((capacity_iff u here).mp (allowed w u run seen)) r

/-- Installation preserves the queue words and endpoint states at its cut.
    Only role commitments enter the visible history. -/
inductive LiveRun (old : Capacity) (s : Room n) (base : Fin n → Nat) :
    List Turn → Capacity → Room n → Prop
  | start : LiveRun old s base [] old s
  | play : LiveRun old s base w current u → Step current u e v →
      LiveRun old s base (w ++ [e]) current v
  | resize : LiveRun old s base w current u → Installation old current next s base w →
      LiveRun old s base w next u

/-- Every finite interleaving preserves the entire remaining visible behavior
    and the exact stopped rooms, including undelivered values at deadlock. -/
theorem LiveRun.preserves {old s base w current u} (mixed : @LiveRun n old s base w current u)
    (fit : Fits old s.queues) :
    Run old s w u ∧ Fits current u.queues ∧ SameBehavior old current u u := by
  induction mixed with
  | start => exact ⟨.nil,fit,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  | play _ st ih =>
    obtain ⟨path,safe⟩ := ih
    have one : Buffered.Run old _ [_] _ := .cons (safe.2.step_iff.mpr st) .nil
    exact ⟨path.append one,safe_later one (run_fits path fit) safe⟩
  | resize _ change ih =>
    obtain ⟨path,safe⟩ := ih
    exact ⟨path,install path fit safe change⟩

theorem LiveRun.enabled {old s base w current u} (mixed : @LiveRun n old s base w current u)
    (fit : Fits old s.queues) {e t} : Step current u e t ↔ Step old u e t :=
  (mixed.preserves fit).2.2.step_iff.symm

end Koto.Link.Buffered.Resize.Reports
