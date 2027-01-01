import LoomTable

namespace Koto.Loom

open Braid

variable {r m n b : Nat} [NeZero n] [NeZero b] (p : Circuit r m n) (c : Rows m n b)

def publish (e : Fin m) := emit (p.past e) (p.sensor e) c (c e) 0
def decideAt (i : Fin r) := emit (p.inbox i) (p.side i) c (p.answer i) 0

def Implements :=
  (∀ e x (v : Fin m → Fin b), active c e = true →
    (∀ a ∈ (publish p c e).deps, v a = c a x) →
    fetch (publish p c e) (p.sensor e x) v = (c e x,1)) ∧
  ∀ i x (v : Fin m → Fin b), (∀ a ∈ (decideAt p c i).deps, v a = c a x) →
    fetch (decideAt p c i) (p.side i x) v = (p.answer i x,1)

omit [NeZero n] in
theorem dependency (e a : Fin m) (h : a ∈ (publish p c e).deps) :
    p.rank a < p.rank e ∧ active c a = true :=
  ⟨p.earlier e a (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩

theorem compiled (h : p.Valid c) : Implements p c := by
  constructor
  · intro e x v _ k
    exact direct _ _ _ _ _ (fun i j a g => h.1 e i j (.inr ⟨a,g⟩)) x v k
  exact fun i x v k => direct _ _ _ _ _ (h.2 i) x v k

/- A silent public slot has no data variation. Every removed slot can
be filled by a constant without affecting any dependent instruction. -/
omit [NeZero n] [NeZero b] in
theorem support_min (on : Fin m → Bool) :
    (∀ e, on e = false → ∀ x y, c e x = c e y) ↔
      ∀ e, active c e = true → on e = true := by
  constructor
  · intro h e m
    obtain ⟨x,y,d⟩ := (varies c e).mp m
    cases k : on e with
    | true => rfl
    | false => exact False.elim (d (h _ k x y))
  intro h e m x y
  exact Classical.byContradiction fun d =>
    Bool.false_ne_true (m.symm.trans (h e ((varies c e).mpr ⟨x,y,d⟩)))

variable {P : Type} (places : Cover P) (atPlace : P → Circuit r m n)
  (allow : P → (Fin m → Bool) → Bool) (price : P → (Fin m → Bool) → Nat)

def fee (a : P × Rows m n b) := price a.1 (active a.2)
def feasible (a : P × Rows m n b) :=
  allow a.1 (active a.2) = true ∧ (atPlace a.1).Valid a.2

def search (b : Nat) : Option (P × Rows m n b) :=
  Facet.pick (cross places (Facet.assignments (Facet.assignments (indices b) n) m))
    (fun a => allow a.1 (active a.2) && (atPlace a.1).check a.2) (fee price)

omit [NeZero n] [NeZero b] in
theorem minimum : Facet.Optimal (feasible atPlace allow) (fee price)
    (search places atPlace allow price b) :=
  Facet.optimal _ _ (by intro a; simp only [feasible,Bool.and_eq_true,Circuit.reflect])

theorem installed {a : P × Rows m n b} (h : search places atPlace allow price b = some a) :
    feasible atPlace allow a ∧ Implements (atPlace a.1) a.2 ∧
      ∀ k : P × Rows m n b, feasible atPlace allow k → fee price a ≤ fee price k := by
  have ok := minimum places atPlace allow price (b := b)
  rw [h] at ok
  exact ⟨ok.1,compiled _ _ ok.1.2,ok.2⟩

end Koto.Loom
