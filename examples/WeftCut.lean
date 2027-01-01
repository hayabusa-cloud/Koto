import TelltaleChannel

namespace Koto.Weft
open Telltale

/-- A site retains its local readings. Migration can instead use distinct
site names for the two owners. Each edge has an independent release rule. -/
structure Plant (S E W : Type) where
  seen : S → Nat → Rel W
  retains : ∀ i {s t}, s ≤ t → ∀ x y, seen i t x y → seen i s x y
  src : E → S
  dst : E → S
  delay : E → Nat
  positive : ∀ e, 0 < delay e
  guard : E → Rel W

abbrev Calendar (E : Type) := E → Nat → Prop
abbrev Mail (E W D : Type) := E → Nat → W → D
abbrev Demand (S W : Type) := S → Nat → Rel W

variable {S E W D : Type}

def within (A B : Calendar E) := ∀ e s, A e s → B e s

def same (p : Plant S E W) (A : Calendar E) (m : Mail E W D) (i : S) (t : Nat) :
    Rel W := fun x y => p.seen i t x y ∧
    ∀ e s, A e s → p.dst e = i → s + p.delay e ≤ t → m e s x = m e s y

def Legal (p : Plant S E W) (A : Calendar E) (m : Mail E W D) :=
  ∀ e s, A e s → ∀ x y, same p A m (p.src e) s x y ∨ p.guard e x y → m e s x = m e s y

def Handles (p : Plant S E W) (A : Calendar E) (m : Mail E W D) (d : Demand S W) :=
  ∀ i t x y, same p A m i t x y → d i t x y

def Possible (p : Plant S E W) (A : Calendar E) (d : Demand S W) :=
  ∃ (D : Type) (m : Mail E W D), Legal p A m ∧ Handles p A m d

/-- The separating test may depend on the pair. Every pair across the
test must itself have a proof available when this transmission starts. -/
inductive Split (p : Plant S E W) (A : Calendar E) : S → Nat → Rel W where
  | read {i t x y} : ¬ p.seen i t x y → Split p A i t x y
  | route {i t x y} (e : E) (s : Nat) (f : W → Bool) :
      A e s → p.dst e = i → s + p.delay e ≤ t →
      (∀ u v, p.guard e u v → f u = f v) → f x ≠ f y →
      (∀ u v, f u ≠ f v → Split p A (p.src e) s u v) → Split p A i t x y

variable {p : Plant S E W} {A B : Calendar E} {i : S} {t : Nat} {x y : W}

theorem grow (r : within A B) (h : Split p A i t x y) : Split p B i t x y := by
  induction h with
  | read k => exact .read k
  | route e s f a b c d u _ ih => exact .route e s f (r e s a) b c d u ih

theorem later {z : Nat} (h : Split p A i t x y) (l : t ≤ z) : Split p A i z x y := by
  cases h with
  | read k => exact .read fun g => k (p.retains i l x y g)
  | route e s f a b c d u k => exact .route e s f a b (Nat.le_trans c l) d u k

theorem binary (m : W → D) (ne : m x ≠ m y) :
    ∃ f : W → Bool, f x ≠ f y ∧ ∀ u v, m u = m v → f u = f v := by
  classical
  refine ⟨fun w => decide (m x = m w),by simp [ne],?_⟩
  intro u v eq
  simp only [eq]

/-- Any execution that resolves the pair supplies a cut tree, regardless
of its message alphabet and its number of sites or possible histories. -/
theorem necessary {m : Mail E W D} (h : Legal p A m)
    (k : ¬ same p A m i t x y) : Split p A i t x y := by
  classical
  induction t using Nat.strongRecOn generalizing i x y with
  | ind t ih =>
    by_cases o : p.seen i t x y
    · have diff : ∃ e s, A e s ∧ p.dst e = i ∧ s + p.delay e ≤ t ∧ m e s x ≠ m e s y := by
        apply Classical.byContradiction
        intro d
        exact k ⟨o,fun e s a b c => Classical.byContradiction fun ne => d ⟨e,s,a,b,c,ne⟩⟩
      obtain ⟨e,s,a,b,c,ne⟩ := diff
      obtain ⟨f,g,u⟩ := binary _ ne
      refine .route e s f a b c (fun v w l => u _ _ (h e s a v w (.inr l))) g ?_
      have pos := p.positive e
      exact fun v w l => ih s (by omega) fun r => l (u v w (h e s a v w (.inl r)))
    exact .read o

end Koto.Weft
