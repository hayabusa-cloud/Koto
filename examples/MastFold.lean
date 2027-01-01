import MastView

/-! A query on an arbitrary nonempty tree. Each leaf knows one value.
A successful turn needs one approved common witness. -/
namespace Koto.MastFold
open MastCut MastGate

inductive Shape (A : Type) where
  | leaf (i : A)
  | pair (l r : Shape A)

variable {A W U : Type}

def host : Shape A → A
  | .leaf i => i
  | .pair l _ => host l

def part (i : A) : Shape A → Prop
  | .leaf j => i = j
  | .pair l r => part i l ∨ part i r

theorem inside (t : Shape A) : part (host t) t := by
  induction t with
  | leaf => exact rfl
  | pair _ _ ih _ => exact .inl ih

variable [DecidableEq W]
def merge (a b : Option W) := if a = b then a else none

theorem common (a b : Option W) (w : W) :
    merge a b = some w ↔ a = some w ∧ b = some w := by
  by_cases h : a = b
  · simp [merge,h]
  simp [merge,h]
  exact fun e d => h (e.trans d.symm)

variable (want : W → Bool) (t : Shape A) (x : A → W)

def tag (w) := if want w then some w else none

def key : Shape A → (A → W) → Option W
  | .leaf i,v => tag want (v i)
  | .pair l r,v => merge (key l v) (key r v)

theorem uniform (w) :
    key want t x = some w ↔ want w ∧ ∀ i, part i t → x i = w := by
  induction t with
  | leaf i =>
    by_cases e : x i = w <;> simp [key,tag,part,e]
  | pair l r il ir =>
    rw [key,common,il,ir]
    exact ⟨fun h => ⟨h.1.1,fun i p => Or.elim p (h.1.2 i) (h.2.2 i)⟩,
      fun h => ⟨⟨h.1,fun i p => h.2 i (.inl p)⟩,h.1,fun i p => h.2 i (.inr p)⟩⟩

/-- An outside witness can be any W. A rejected witness never votes yes. -/
def ask : Task (A → W) W Bool Bool :=
  let vote := fun v e => decide (key want t v = some e)
  ⟨vote,vote⟩

theorem separates (u : (A → W) → U) :
    Out (ask want t) u ↔ ∀ x y, u x = u y → key want t x = key want t y := by
  constructor
  · intro h x y e
    have eq (w) : key want t x = some w ↔ key want t y = some w := by
      have p := congrFun (h x y e) w
      simp only [ask] at p
      rw [← decide_eq_true_eq (p := key want t x = some w),p,decide_eq_true_eq]
    cases a : key want t x with
    | some w => exact ((eq w).mp a).symm
    | none =>
      cases b : key want t y with
      | none => rfl
      | some w => exact a.symm.trans ((eq w).mpr b)
  intro h x y e
  funext w
  simp only [ask,h x y e]

theorem sufficient : Fits (ask want t) (key want t) Bool :=
  ⟨(separates _ _ _).mpr fun _ _ => id,
   lower _ _ (fun a e => decide (a = some e)) (fun _ _ _ => id)⟩

/-- Even refining the report arbitrarily cannot discharge a live
receiver. The false and true alternatives use exactly the same input. -/
theorem skip (alt : ∀ w : W, ∃ v, w ≠ v) (u : (A → W) → U)
    (ok : Out (ask want t) u) :
    Settled (ask want t) u (u x) ↔ key want t x = none := by
  constructor
  · intro h
    cases eq : key want t x with
    | none => rfl
    | some w =>
      obtain ⟨v,ne⟩ := alt w
      have e := h x rfl w v
      simp [ask,eq,ne] at e
  intro dead y same e v
  simp [ask,(separates _ _ _).mp ok y x same,dead]

end Koto.MastFold
