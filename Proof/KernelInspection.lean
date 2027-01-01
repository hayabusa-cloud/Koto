import Proof.Inspection
import Proof.KernelSilent

/-! How much of the executable evaluator can a deterministic worker
    expose if all internal instructions are erased? -/
namespace Koto.Kernel.Internal
open Koto.Observation
open Koto.Observation.Inspection

variable {V W B Y : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {x y : Node V W} {k : Nat}

def machine (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Machine (Node V W) (Label V W) :=
  ⟨fun u v => advance P g loans u .silent = some v,
    fun u c v => c ≠ .silent ∧ advance P g loans u c = some v⟩

local notation "S" => machine P g loans

theorem commutes : Commutes S where
  unique := fun h j => Option.some.inj (h.symm.trans j)
  next := fun _ _ _ _ a b => Option.some.inj (a.2.symm.trans b.2)
  square := by
    intro u v c w h a
    rcases diamond h a.2 with ⟨rfl,_⟩ | ⟨z,act,internal⟩
    · exact (a.1 rfl).elim
    exact ⟨z,⟨a.1,act⟩,internal⟩

abbrev Readout (W B : Type) := Relational.Observation B × Clock W × Installed.Host

/-- The owner and clock are always readable. The source observation
    becomes available when no internal instruction remains. -/
def probe (P : Program V) (view : V → B) :
    (Clock W × Installed.Host) ⊕ Readout W B → Node V W → Prop
  | .inl (t,h), u => u.time = t ∧ u.host = h
  | .inr r, u => r.1 ≠ .computing ∧ Relational.read P view u = r

theorem computing (view : V → B) :
    (Relational.read P view x).1 = .computing ↔ ∃ y, (S).silent x y := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => simp [Relational.read,machine,advance]
  | active p =>
    cases obs : inspect P p <;> simp [Relational.read,obs,machine,advance]

theorem probe_recovers (view : V → B) :
    Inspection.Recovers S (probe P view) x := by
  intro es u v q _ step ok
  cases q with
  | inl p =>
    obtain ⟨clock,ledger⟩ := unchanged step
    exact ⟨v,⟨0,.nil⟩,clock.symm.trans ok.1,ledger.symm.trans ok.2⟩
  | inr r =>
    obtain ⟨stable,rfl⟩ := (show r.1 ≠ .computing ∧ Relational.read P view u = r from ok)
    exact (stable ((computing (g := g) (loans := loans) view).mpr ⟨v,step⟩)).elim

theorem worker_iff (view : V → B) :
    Realizable (observe S (probe P view)) x Y k ↔
    Bounded S x k ∧ Covers (observe S (probe P view)) x Y := by
  rw [implementation_iff commutes]
  exact and_congr_right fun _ => and_iff_right (probe_recovers view)

/-- The probe alphabet includes both the result of the computation and
    independent physical events. The worker can take one state per future. -/
theorem futures_iff (view : V → B) :
    Realizable (observe S (probe P view)) x
      (Language (Label V W ⊕ (Clock W × Installed.Host) ⊕ Readout W B)) k ↔
    Bounded S x k := by
  rw [worker_iff]
  exact and_iff_left ⟨id,fun {_ _} _ => ⟨_,rfl⟩⟩

private theorem no_step {view : V → B} (bound : Bounded S x k)
    (same : ∀ {es u v}, Cut S x es u → (S).silent u v →
      Relational.read P view u = Relational.read P view v)
    (cut : Cut S x es y) (step : (S).silent y z) : False := by
  have keep {u v} {ds} (a : Cut S x ds u) (b : (S).silent u v) : ∃ w, (S).silent v w := by
    have eq := (computing (P := P) (g := g) (loans := loans) view).mpr ⟨v,b⟩
    rw [same a b] at eq
    exact (computing view).mp eq
  have repeatable (n : Nat) : ∃ v, Delay S y n v ∧ ∃ w, (S).silent v w := by
    induction n generalizing y z with
    | zero => exact ⟨y,.nil,_,step⟩
    | succ n ih =>
      obtain ⟨w,h⟩ := keep cut step
      obtain ⟨_,rest,more⟩ := ih (cut.silent step) h
      exact ⟨_,.cons step rest,more⟩
  obtain ⟨_,run,_⟩ := repeatable (k+1)
  exact Nat.not_succ_le_self k (bound cut run)

/-- Exposing the instruction-by-instruction readout on the erased
    worker rules out even one reachable internal step. -/
theorem immediate_iff (view : V → B) :
    Realizable (observe S (exactRead (Relational.read P view))) x Y k ↔
      Bounded S x 0 ∧ Covers (observe S (exactRead (Relational.read P view))) x Y := by
  rw [read_iff commutes]
  constructor
  · rintro ⟨limit,same,names⟩
    refine ⟨?_,names⟩
    intro es u i v cut run
    cases run with
    | nil => exact Nat.le_refl _
    | cons step => exact (no_step (view := view) limit same cut step).elim
  · rintro ⟨limit,names⟩
    refine ⟨fun c p => Nat.le_trans (limit c p) (Nat.zero_le _),?_,names⟩
    intro es u v cut step
    exact (Nat.not_succ_le_zero _ (limit cut (.cons step .nil))).elim

end Koto.Kernel.Internal
