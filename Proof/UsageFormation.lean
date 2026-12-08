import Proof.UsageSubstitution

/-! Formation of the pure recursive-function fragment at each source usage.
    A type binder ranges over exactly the usages where its body is formed.
    Its result has to have the same usage at each of those choices. -/
namespace Koto.RecursiveFunctions.Usage

inductive Mode where
  | unrestricted | affine | linear
  deriving DecidableEq, Repr

def modes := [Mode.unrestricted,.affine,.linear]
theorem in_modes (u : Mode) : u ∈ modes := by cases u <;> decide

abbrev Scope := Nat → Option Mode

private def unique : List Mode → Option Mode
  | [] => none
  | g::gs => if gs.all (· == g) then some g else none

def common (f : Mode → Option Mode) := unique (modes.filterMap f)

private theorem unique_iff (xs : List Mode) (g : Mode) : unique xs = some g ↔
    g ∈ xs ∧ ∀ v ∈ xs, v = g := by
  cases xs with
  | nil => simp [unique]
  | cons h t =>
    constructor
    · intro ok
      by_cases all : t.all (· == h) = true
      · simp only [unique,all,ite_true,Option.some.injEq] at ok
        cases ok
        exact ⟨by simp,fun v hv => (List.mem_cons.mp hv).elim id
          (fun mem => beq_iff_eq.mp (List.all_eq_true.mp all v mem))⟩
      · simp [unique,all] at ok
    · rintro ⟨_,all⟩
      obtain rfl := all h (by simp)
      have checked : t.all (· == h) = true :=
        List.all_eq_true.mpr (fun v hv => beq_iff_eq.mpr (all v (by simp [hv])))
      simp [unique,checked]

theorem common_iff (f : Mode → Option Mode) (g : Mode) : common f = some g ↔
    (∃ u, f u = some g) ∧ ∀ u v, f u = some v → v = g := by
  rw [common,unique_iff]
  simp only [List.mem_filterMap,in_modes,true_and]
  constructor
  · rintro ⟨someG,all⟩
    exact ⟨someG,fun u v hit => all v ⟨u,hit⟩⟩
  · rintro ⟨someG,all⟩
    exact ⟨someG,fun v ⟨u,hit⟩ => all u v hit⟩

def kind : Ty → Scope → Option Mode
  | .var i, κ => κ i
  | .unit, _ => some .unrestricted
  | .arr a b, κ => if (kind a κ).isSome && (kind b κ).isSome then some .unrestricted else none
  | .all b, κ => common fun u => kind b (extend (some u) κ)

private theorem lift_scope (w : Option Mode) (κ : Scope) (r : Nat → Nat) :
    extend w κ ∘ under r = extend w (κ ∘ r) := by funext i; cases i <;> rfl

theorem kind_rename (t : Ty) (r : Nat → Nat) (κ : Scope) :
    kind (t.rename r) κ = kind t (κ ∘ r) := by
  induction t generalizing r κ <;> simp_all [kind,Ty.rename,lift_scope]

private theorem lift_types (s : Nat → Ty) (κ : Scope) (u : Mode) :
    (fun i => kind (Ty.liftSub s i) (extend (some u) κ)) = extend (some u) (fun i => kind (s i) κ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact kind_rename (s i) Nat.succ (extend (some u) κ)

theorem kind_sub (t : Ty) (s : Nat → Ty) (κ : Scope) :
    kind (t.sub s) κ = kind t (fun i => kind (s i) κ) := by
  induction t generalizing s κ <;> simp_all [kind,Ty.sub,lift_types]

theorem kind_inst (a b : Ty) (κ : Scope) :
    kind (Ty.inst b a) κ = kind b (extend (kind a κ) κ) := by
  rw [Ty.inst,kind_sub]
  congr 1; funext i; cases i <;> rfl

theorem kind_shift (t : Ty) (u : Mode) (κ : Scope) :
    kind (t.rename Nat.succ) (extend (some u) κ) = kind t κ := kind_rename t Nat.succ _

end Koto.RecursiveFunctions.Usage
