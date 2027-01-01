import CairnOverlap

/-! Changing only the common alphabet. A relay with three symbols can
have arbitrarily large minimal sets of incompatible old claims. -/
namespace Koto.Cairn
variable {W X R A B C V : Type}

def Task.Mixed (p : Task W X R A B) (d : R → A → C → B → Prop) :=
  ∃ (f : X → C) (g : R → A × C → B),
    (∀ i w, g i (p.view i w,f (p.sense w)) = p.answer i w) ∧
    ∀ i a b y, d i a b y → g i (a,b) = y

theorem Task.binary (p : Task W X R A B) (d : Claim R A B → Prop) :
    p.Mixed (fun i a b y => d ⟨i,a,b,y⟩) ↔ p.Overlap d := by
  constructor
  · rintro ⟨f,g,h,t⟩
    exact ⟨f,g,h,fun c => t _ _ _ _⟩
  rintro ⟨f,g,h,t⟩
  exact ⟨f,g,h,fun i a b y => t ⟨i,a,b,y⟩⟩

namespace Colors

variable (E : V → V → Prop)

abbrev Arc (E : V → V → Prop) := {a : V × V // E a.1 a.2}

-- One reader per edge and one more reader for old claims.
noncomputable def task : Task V V (Option (Arc E)) (Option V) Bool := by
  classical
  exact ⟨id,fun i v => match i with
    | none => some v
    | some e => if v = e.val.1 ∨ v = e.val.2 then none else some v,
    fun i v => match i with
    | none => true
    | some e => decide (v = e.val.1)⟩

def debts (zero : C) (S : V → Prop)
    (i : Option (Arc E)) (a : Option V) (b : C) (y : Bool) :=
  i = none ∧ (∃ v, S v ∧ a = some v) ∧ b = zero ∧ y = false

/-- The old observations forbid one common symbol on the named
vertices. The same finite set of readers works for every cut on a
finite graph, with only one reader receiving old obligations. -/
theorem coloring (ir : ∀ x, ¬E x x) (zero : C) (S : V → Prop) :
    (task E).Mixed (debts E zero S) ↔
    ∃ f : V → C, (∀ x y, E x y → f x ≠ f y) ∧ ∀ v, S v → f v ≠ zero := by
  classical
  constructor
  · rintro ⟨f,g,h,k⟩
    refine ⟨f,?_,?_⟩
    · intro x y a same
      let e : Arc E := ⟨(x,y),a⟩
      have ne : y ≠ x := fun u => ir x (u ▸ a)
      have l := h (some e) x
      have r := h (some e) y
      simp [e,task,ne,same] at l r
      exact Bool.noConfusion (l.symm.trans r)
    intro v u b
    have l := h none v
    have r := k none (some v) zero false ⟨rfl,⟨v,u,rfl⟩,rfl,rfl⟩
    simp [task,b,r] at l
  rintro ⟨f,h,k⟩
  refine ⟨f,fun i z => match i with
    | none => decide (¬(∃ v, S v ∧ z.1 = some v) ∨ z.2 ≠ zero)
    | some e => decide (z.1 = none ∧ z.2 = f e.val.1),?_,?_⟩
  · intro i v
    cases i with
    | none =>
      simp only [task,id]
      apply decide_eq_true
      by_cases u : S v
      · exact .inr (k v u)
      exact .inl (by rintro ⟨x,a,e⟩; exact u ((Option.some.inj e).symm ▸ a))
    | some e =>
      by_cases u : v = e.val.1
      · simp [task,u]
      by_cases t : v = e.val.2
      · simp [task,t,Ne.symm (h _ _ e.property),show e.val.2 ≠ e.val.1 from t ▸ u]
      simp [task,u,t]
  rintro _ _ _ _ ⟨rfl,⟨v,u,rfl⟩,rfl,rfl⟩
  simp [u]

abbrev Vertex (k : Nat) := Fin (2*k+3)
def edge {k : Nat} (x y : Vertex k) :=
  y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = 2*k+2)

def parity (i : Nat) := decide (i % 2 = 1)

theorem flip (i : Nat) : parity (i+1) = !parity i := by
  unfold parity
  by_cases a : i % 2 = 1
  · simp [a,show (i+1) % 2 ≠ 1 by omega]
  simp [a,show (i+1) % 2 = 1 by omega]

theorem odd {k : Nat} (f : Vertex k → Bool) (h : ∀ x y, edge x y → f x ≠ f y) : False := by
  let first : Vertex k := ⟨0,by omega⟩
  have all (i : Nat) (u : i < 2*k+3) :
      f ⟨i,u⟩ = (f first ^^ parity i) := by
    induction i with
    | zero => simp [first,parity]
    | succ i ih =>
      have v : i < 2*k+3 := by omega
      have a := h ⟨i,v⟩ ⟨i+1,u⟩ (.inl rfl)
      rw [flip,Bool.xor_not,← ih v]
      revert a
      cases f ⟨i,v⟩ <;> cases f ⟨i+1,u⟩ <;> decide
  apply h first ⟨2*k+2,by omega⟩ (.inr ⟨rfl,rfl⟩)
  rw [all (2*k+2)]
  simp [parity]

def paint {k : Nat} (t x : Vertex k) : Option Bool :=
  if x.val = t.val then none
  else some (parity x.val ^^ decide (t.val < x.val))

theorem painted {k : Nat} (t : Vertex k) (x y : Vertex k) (e : edge x y) :
    paint t x ≠ paint t y := by
  unfold paint
  split <;> split
  · unfold edge at e
    omega
  · simp
  · simp
  rename_i l r
  rcases e with s | ⟨a,b⟩
  · have same : (t.val < y.val) = (t.val < x.val) := propext (by omega)
    simp only [same]
    rw [s,flip]
    cases parity x.val <;> cases decide (t.val < x.val) <;> decide
  simp [parity,a,b,show t.val < 2*k+2 by omega]

/-- For every odd length at least three, feasibility is exactly
omission of at least one claim. The old constraints alone agree. -/
theorem unbounded {k : Nat} (S : Vertex k → Prop) :
    (task edge).Mixed (debts edge (none : Option Bool) S) ↔ ∃ v, ¬S v := by
  rw [coloring _ (by intro x; unfold edge; omega)]
  constructor
  · rintro ⟨f,h,m⟩
    apply Classical.byContradiction
    intro no
    have total (v) := m v (Classical.byContradiction (fun u => no ⟨v,u⟩))
    apply odd (fun v : Vertex k => (f v).getD false)
    intro x y e
    have a := total x
    have b := total y
    have c := h _ _ e
    revert a b c
    cases f x <;> cases f y <;> simp
  rintro ⟨t,u⟩
  refine ⟨paint t,painted t,?_⟩
  intro v a
  have ne : v.val ≠ t.val := fun e => u (Fin.ext e ▸ a)
  simp [paint,ne]

end Colors
end Koto.Cairn
