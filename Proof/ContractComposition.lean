import Proof.FiniteTheory
import Proof.OutcomeJoin
import Proof.Ownership

/-! Admission of new rules, observation products and independent runs. -/
namespace Koto.Extension

/-- The new statement sort can include proof-only facts. A rule names
    its complete family of premises. -/
abbrev Rules (E : Type) := (n : Nat) → (Fin n → E) → E → Prop

inductive Derives (old : F → Prop) (embed : F → E) (rules : Rules E) : E → Prop where
  | core : old j → Derives old embed rules (embed j)
  | apply : rules n args goal → (∀ i, Derives old embed rules (args i)) →
      Derives old embed rules goal

def Closed (valid : E → Prop) (rules : Rules E) :=
  ∀ {n args goal}, rules n args goal → (∀ i, valid (args i)) → valid goal

/-- A local interpretation of each rule suffices. The reverse direction
    identifies the least possible interpretation on reachable judgments. -/
theorem conservative_iff (old : F → Prop) (embed : F → E) (rules : Rules E) :
    (∀ j, Derives old embed rules (embed j) → old j) ↔
    ∃ valid : E → Prop, (∀ j, valid (embed j) ↔ old j) ∧ Closed valid rules := by
  constructor
  · intro reflects
    exact ⟨Derives old embed rules, fun j => ⟨reflects j,.core⟩, fun h all => .apply h all⟩
  · rintro ⟨valid,faithful,closed⟩ j d
    have sound {x} (h : Derives old embed rules x) : valid x := by
      induction h with
      | core base => exact (faithful _).mpr base
      | apply rule _ ih => exact closed rule ih
    exact (faithful j).mp (sound d)

open Branch (Program)
open Branch.Theory (Law)
open EndpointBehavior (normal)

def equation (e : Program × Program) := Law e.1 e.2

/-- For extensions over endpoint equations, the canonical algebra alone
    decides the preservation obligation on each rule instance. -/
theorem admissible (rules : Rules (Program × Program)) :
    (∀ e, Derives equation id rules e → equation e) ↔
    Closed (fun e => normal e.1 = normal e.2) rules := by
  have eq : (fun e : Program × Program => normal e.1 = normal e.2) = equation :=
    funext fun _ => propext Branch.Theory.complete.symm
  rw [eq]
  constructor
  · intro safe n args goal rule h
    exact safe goal (.apply rule (fun i => .core (h i)))
  · intro stable
    exact (conservative_iff equation id rules).mpr ⟨equation, fun _ => Iff.rfl, stable⟩

/-- Discarding the reply preserves the offer. Discarding the poll cannot
    be derived by adding any collection of admissible macros. -/
theorem keep_read (rules : Rules (Program × Program))
    (safe : Closed (fun e => normal e.1 = normal e.2) rules) (v : Sequence.Value) :
    ¬ Derives equation id rules (.receive (.pure v) (.pure v), .pure v) := by
  intro d
  have eq := Branch.Theory.complete.mp ((admissible rules).mpr safe _ d)
  cases EndpointBehavior.same_frontier eq

end Koto.Extension

namespace Koto.Composition
open OutcomeJoin
open BranchExecution (Event)
open Installed (Host replay observe)

/-- Merging endpoints retains both progress reports, in order. -/
def pair (a : Algebra E) (p : Conflict a) (x : P × Outcome E) (y : Q × Outcome E) :=
  ((x.1,y.1),join a p x.2 y.2)

/-- Quotient control removes the error value only. A strict mixed case
    must still classify as a failure. -/
def unitAlgebra : Algebra Unit := ⟨fun _ _ => (),by rintro ⟨⟩; rfl,fun _ _ => rfl, fun _ _ _ => rfl⟩

def forget {a : Algebra E} : Conflict a → Conflict unitAlgebra
  | .strict .. => .strict () (by rintro ⟨⟩; rfl)
  | .defer => .defer
  | .progress => .progress

theorem control (a : Algebra E) (p : Conflict a) (x : P × Outcome E) (y : Q × Outcome E) :
    (pair a p x y).1 = (x.1,y.1) ∧
    (pair a p x y).2.map (fun _ => ()) =
      join unitAlgebra (forget p) (x.2.map (fun _ => ())) (y.2.map (fun _ => ())) := by
  refine ⟨rfl,?_⟩
  have commute := (map_batches_iff (fun _ => ()) a unitAlgebra p (forget p)).mpr
    ⟨fun _ _ => rfl,by cases p <;> rfl⟩ [x.2,y.2]
  exact commute

def largest : Algebra Nat := ⟨max, Nat.max_self, Nat.max_comm, Nat.max_assoc⟩

/-- Even a commutative idempotent semilattice can distinguish two
    interchangeable errors. Compare max(0,1) with max(2,1) modulo two. -/
theorem inconsistent_merge (p : Conflict largest) :
    ¬ Preserves (Related (fun a b => a % 2 = b % 2)) (join largest p) (join largest p) := by
  intro same
  have payload := ((related_join_iff _ _ _ _ _).mp same).1
  have bad := payload (a := 0) (x := 2) (b := 1) (y := 1) rfl rfl
  exact absurd bad (by decide)

/-- Replaying any owner history can only retire held resources. -/
theorem no_mint (h : replay loans host es = some last) : last.held.Sublist host.held := by
  induction es generalizing host with
  | nil => cases Option.some.inj h; exact .refl _
  | cons e es ih =>
    obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp h
    apply (ih rest).trans
    cases e with
    | host ev =>
      simp only [observe] at step
      split at step
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp step
        exact .refl _
      · contradiction
    | poll a r =>
      simp only [observe] at step
      split at step
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp step
        cases a with
        | release => exact List.erase_sublist
        | _ => exact .refl _
      · cases step; exact .refl _

theorem forged (loans : Lifetime.Loans) (h : Host) (es : List Event) (r : Sequence.Resource) :
    replay loans h es ≠ some { h with held := r :: h.held } := by
  intro eq
  have len := (no_mint eq).length_le
  simp at len
  omega

/-- A schedule selects an owner. Neither owner can read the other's state. -/
def schedule (l r : Lifetime.Loans) : Host × Host → List (Event ⊕ Event) → Option (Host × Host)
  | h, [] => some h
  | (a,b), .inl e :: es => (observe l a e).bind fun x => schedule l r (x,b) es
  | (a,b), .inr e :: es => (observe r b e).bind fun y => schedule l r (a,y) es

theorem factor (l r : Lifetime.Loans) (a b : Host) (es : List (Event ⊕ Event)) :
    schedule l r (a,b) es =
      (replay l a (es.filterMap Sum.getLeft?)).bind fun x =>
        (replay r b (es.filterMap Sum.getRight?)).map fun y => (x,y) := by
  induction es generalizing a b with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | inl e => cases ha : observe l a e <;> simp [List.filterMap, Sum.getLeft?, Sum.getRight?, schedule, ha, replay, ih]
    | inr e =>
      cases hb : observe r b e <;>
        cases ha : replay l a (es.filterMap Sum.getLeft?) <;> simp [List.filterMap, Sum.getLeft?, Sum.getRight?, schedule, ha, hb, replay, ih]

def Separate (a b : Host) := ∀ t ∈ a.held, t ∉ b.held

theorem independent (disjoint : Separate a b) :
    schedule l r (a,b) es = some (x,y) ↔
      replay l a (es.filterMap Sum.getLeft?) = some x ∧
      replay r b (es.filterMap Sum.getRight?) = some y ∧ Separate x y := by
  rw [factor]
  constructor
  · intro ok
    obtain ⟨_,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,hb,eq⟩ := Option.map_eq_some_iff.mp rest
    cases eq
    exact ⟨ha,hb,fun t u v => disjoint t ((no_mint ha).subset u) ((no_mint hb).subset v)⟩
  · rintro ⟨ha,hb,_⟩
    simp [ha,hb]

open Sequence (Control Observation)

/-- Forgetting a schedule is exact for full endpoint observations
    precisely when each projection survives. -/
theorem quotient (xs ys : List Observation) :
    xs = ys ↔ xs.map Observation.control = ys.map Observation.control ∧
      xs.map Observation.progress = ys.map Observation.progress := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨ctrl,progress⟩
    have zip (zs : List Observation) :
        List.zipWith Observation.mk (zs.map Observation.progress) (zs.map Observation.control) = zs := by
      induction zs with
      | nil => rfl
      | cons z _ ih => simp [ih]
    rw [← zip xs, ← zip ys, ctrl, progress]

def reading : Sequence.Config :=
  ⟨.seq (.recv .bool) (.pure .unit),⟨[],some (.recv .bool .end)⟩⟩

theorem lost_progress :
    Sequence.Typed reading.program reading.state ⟨.unit,⟨[],some .end⟩⟩ ∧
    Sequence.Step reading ⟨1,.errMore⟩ reading ∧ Sequence.Step reading ⟨2,.errMore⟩ reading ∧
    [Observation.mk 1 .errMore].map Observation.control =
      [Observation.mk 2 .errMore].map Observation.control ∧
    [Observation.mk 1 .errMore] ≠ [Observation.mk 2 .errMore] :=
  ⟨.seq .recv .pure,.wait (by decide),.wait (by decide),rfl,by decide⟩

/-- No total reconstruction from the projection can distinguish a
    hidden choice. This applies equally to progress and route identity. -/
theorem hidden (x y : P) (ne : x ≠ y) (c : Control) :
    ¬ ∃ restore : Control → P × Control, ∀ p, restore c = (p,c) := by
  rintro ⟨restore,law⟩
  exact ne (congrArg Prod.fst ((law x).symm.trans (law y)))

theorem no_witness (View : Type → Type) (pending : View Empty) :
    ¬ Nonempty (∀ A : Type, View A → A) := by
  rintro ⟨extract⟩
  exact (extract Empty pending).elim

theorem control_distinct :
    Control.ok ≠ .wouldBlock ∧ Control.wouldBlock ≠ .errMore ∧ Control.errMore ≠ .ok := by decide

/-- Changing the active role requires explicit transit. -/
theorem no_cast (distinct : a ≠ b) :
    ¬ Ownership.Move (.active a) (.active b) ∧
    ∀ k, Ownership.Move (.active a) (.transit a b k) ∧
      Ownership.Move (.transit a b k) (.active b) :=
  ⟨(fun h => by cases h), fun _ => ⟨.offer distinct, .accept⟩⟩

/-- The same return instruction is well typed under different input
    inventories. An address cannot reconstruct the owner's holdings. -/
theorem no_inventory (r : Sequence.Resource) :
    ¬ ∃ owns : Branch.Code → Nat → List Sequence.Resource,
      ∀ slots code pc s out, Installed.Ready slots code pc s out →
        owns code pc = s.source.state.owned := by
  rintro ⟨owns,ok⟩
  have typed (rs : List Sequence.Resource) (unique : rs.Nodup)
      (fits : Installed.fits (fun _ => r.kind) rs) :
      owns [.ret .unit] 0 = rs :=
    ok (fun _ => r.kind) [.ret .unit] 0 ⟨⟨.pure .unit,⟨rs,none⟩⟩,{}⟩
      ⟨.unit,⟨rs,none⟩⟩ ⟨Branch.check_iff.mpr ⟨unique,.pure⟩,fits,.pure rfl⟩
  have eq := (typed [] (by simp) (by simp [Installed.fits])).symm.trans
    (typed [r] (by simp) (by simp [Installed.fits]))
  cases eq

end Koto.Composition
