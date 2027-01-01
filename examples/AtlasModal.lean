import Std

/-! Local, backward requirements and the forward programs that realize them.
A block is an information state, not an argument to a running worker. -/
namespace Koto.Atlas

abbrev Block (H : Type) := H → Prop
def Sub (B C : Block H) := ∀ h, B h → C h

structure Demand (H : Type) where
  holds : Block H → Prop
  down : ∀ {B C}, Sub B C → holds C → holds B

namespace Demand
variable {H V W : Type} (P Q R : Demand H)

def Le := ∀ B, P.holds B → Q.holds B

def meet : Demand H where
  holds B := P.holds B ∧ Q.holds B
  down s h := ⟨P.down s h.1, Q.down s h.2⟩

/-- The greatest permission that can be combined with P to obtain Q. -/
def residual : Demand H where
  holds B := ∀ C, Sub C B → P.holds C → Q.holds C
  down s h C t := h C (fun x a => s x (t x a))

theorem adjunction : (R.meet P).Le Q ↔ R.Le (P.residual Q) := by
  constructor
  · exact fun f _ r C s p => f C ⟨R.down s r,p⟩
  · exact fun f B h => f B h.1 B (fun _ a => a) h.2

def view (v : H → V) : Demand H where
  holds B := ∀ x y, B x → B y → v x = v y
  down s h x y a b := h x y (s x a) (s y b)

def fibre (B : Block H) (v : H → V) (i : V) : Block H := fun h => B h ∧ v h = i

/-- The empty block discharges any unreachable observation. -/
theorem observe (v : H → V) (B : Block H) (empty : Q.holds (fun _ => False)) :
    ((view v).residual Q).holds B ↔ ∀ i, Q.holds (fibre B v i) := by
  constructor
  · exact fun p i => p _ (fun _ h => h.1) (fun _ _ a b => a.2.trans b.2.symm)
  · intro p C s t
    by_cases h : ∃ x, C x
    · obtain ⟨x,hx⟩ := h
      exact Q.down (fun y a => ⟨s y a, t y x a hx⟩) (p (v x))
    · exact Q.down (fun x a => h ⟨x,a⟩) empty

@[ext] theorem ext {P Q : Demand H} (e : ∀ B, P.holds B ↔ Q.holds B) : P = Q := by
  cases P; cases Q
  congr
  exact funext fun B => propext (e B)

theorem stack : P.residual (Q.residual R) = (P.meet Q).residual R := by
  ext B
  constructor
  · exact fun f C s a => f C s a.1 C (fun _ x => x) a.2
  · exact fun f C s a D t b => f D (fun x h => s x (t x h)) ⟨P.down t a,b⟩

theorem distribute : P.residual (Q.meet R) = (P.residual Q).meet (P.residual R) := by
  ext B
  exact ⟨fun f => ⟨fun C s a => (f C s a).1,fun C s a => (f C s a).2⟩,
    fun f C s a => ⟨f.1 C s a,f.2 C s a⟩⟩

def push (stack : List (Demand H)) (D : Demand H) := stack.foldr residual D

theorem append (s t : List (Demand H)) :
    push (s ++ t) Q = push s (push t Q) := by simp [push]

/-- One common encoder, selected before the received word is inspected. -/
def send (u : H → V) (W : Type) (D : Demand H) : Demand H where
  holds B := ∃ e : V → W, ∀ w, D.holds (fibre B (e ∘ u) w)
  down s := fun ⟨e,h⟩ => ⟨e,fun w => D.down (fun x a => ⟨s x a.1,a.2⟩) (h w)⟩

end Demand

/-- Each subtree inherits exactly the visible branch and the public past.
A step can change the hidden state. A send hands off only the selected word. -/
inductive Tree (H : Type) : Type 1 where
  | answer {A : Type} (law : H → A → Prop)
  | step {O : Type} (next : H → O → H → Prop) (after : O → Tree H)
  | publish {X : Type} (word : Type) (key : H → X) (after : Tree H)

namespace Tree
variable {H O X W : Type}

/-- No search or information set in the type of an endpoint. -/
def Plan : Tree H → Type
  | .answer (A := A) _ => A
  | .step (O := O) _ k => (o : O) → (k o).Plan
  | .publish (X := X) W _ k => (X → W) × (W → k.Plan)

def runs : (t : Tree H) → t.Plan → H → Prop
  | .answer r, a, h => r h a
  | .step r k, p, h => ∀ o h', r h o h' → (k o).runs (p o) h'
  | .publish _ u k, p, h => k.runs (p.2 (p.1 (u h))) h

def post (r : H → O → H → Prop) (B : Block H) (o : O) : Block H :=
  fun y => ∃ x, B x ∧ r x o y

def infer : Tree H → Demand H
  | .answer r =>
    ⟨fun B => ∃ a, ∀ h, B h → r h a,fun s ⟨a,f⟩ => ⟨a,fun h e => f h (s h e)⟩⟩
  | .step r k =>
    ⟨fun B => ∀ o, (k o).infer.holds (post r B o),
     fun s h o => (k o).infer.down (fun _ ⟨x,b,y⟩ => ⟨x,s x b,y⟩) (h o)⟩
  | .publish W u k => Demand.send u W k.infer

/-- Backward inference is exact for all trees, including infinitely branching ones. -/
theorem adequacy (t : Tree H) (B : Block H) :
    t.infer.holds B ↔ ∃ p : t.Plan, ∀ h, B h → t.runs p h := by
  induction t generalizing B with
  | answer r => exact Iff.rfl
  | step r k ih =>
    constructor
    · intro f
      have plans := fun o => (ih o (post r B o)).mp (f o)
      exact ⟨fun o => (plans o).choose, fun x b o y s =>
        (plans o).choose_spec y ⟨x,b,s⟩⟩
    · rintro ⟨p,h⟩ o
      exact (ih o _).mpr ⟨p o,fun y ⟨x,b,s⟩ => h x b o y s⟩
  | publish W u k ih =>
    constructor
    · rintro ⟨e,h⟩
      have plans := fun w => (ih _).mp (h w)
      exact ⟨(e,fun w => (plans w).choose),fun x b =>
        (plans (e (u x))).choose_spec x ⟨b,rfl⟩⟩
    · rintro ⟨p,h⟩
      refine ⟨p.1,fun w => (ih _).mpr ⟨p.2 w,?_⟩⟩
      rintro x ⟨b,rfl⟩
      exact h x b

def read (v : H → O) (t : Tree H) : Tree H :=
  .step (fun h o h' => v h = o ∧ h' = h) (fun _ => t)

theorem read_iff (v : H → O) (t : Tree H) (B : Block H) :
    (read v t).infer.holds B ↔ ∀ o, t.infer.holds (Demand.fibre B v o) := by
  have eq (o : O) : post (fun h i h' => v h = i ∧ h' = h) B o = Demand.fibre B v o := by
    funext x
    exact propext ⟨fun ⟨y,b,a,e⟩ => e.symm ▸ And.intro b a, fun ⟨b,a⟩ => ⟨x,b,a,rfl⟩⟩
  change (∀ o, t.infer.holds (post _ B o)) ↔ _
  simp only [eq]

theorem shallow (v : H → O) (t : Tree H) (e : Nonempty t.Plan) :
    (read v t).infer = (Demand.view v).residual t.infer := by
  apply Demand.ext
  intro B
  exact (read_iff v t B).trans (Demand.observe _ _ _ ((adequacy t _).mpr
    ⟨Classical.choice e,fun _ h => False.elim h⟩)).symm

end Tree
end Koto.Atlas
