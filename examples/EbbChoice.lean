import EbbCost

/-! Decide whether a live placement policy needs an extra coordination
signal. The hidden worlds need not be valuations or independent. -/
namespace Koto.EbbChoice
open EbbCost MovingNeeds
variable {A W O V R : Type} (σ : Rotation A) (see : A → W → O)
  (permit : A × W → Bool → Prop)

/-- Force equal decisions along a sponsor edge within a world and
along a local observation fiber across worlds. -/
inductive Link : A × W → A × W → Prop where
  | refl (x) : Link x x
  | sponsor (i w) : Link (i,w) (σ.next i,w)
  | hidden (i w v) : see i w = see i v → Link (i,w) (i,v)
  | symm {x y} : Link x y → Link y x
  | trans {x y z} : Link x y → Link y z → Link x z

def Safe := ∀ x y, Link σ see x y → ¬ permit x false → permit y true

def Must (x : A × W) := ∃ y, Link σ see y x ∧ ¬ permit y false

def Uniform (policy : A × W → Bool) :=
  ∀ x y, Link σ see x y → policy x = policy y

theorem propagate (x y : A × W) (h : Link σ see x y) :
    Must σ see permit x ↔ Must σ see permit y := by
  constructor
  · rintro ⟨z,l,b⟩
    exact ⟨z,.trans l h,b⟩
  rintro ⟨z,l,b⟩
  exact ⟨z,.trans l (.symm h),b⟩

theorem least (safe : Safe σ see permit) :
    ∃ policy, Uniform σ see policy ∧ (∀ x, permit x (policy x)) ∧
      ∀ alt, Uniform σ see alt → (∀ x, permit x (alt x)) →
        ∀ x, policy x = true → alt x = true := by
  classical
  let policy := fun x => decide (Must σ see permit x)
  refine ⟨policy,fun x y l => ?_,fun x => ?_,?_⟩
  · simp only [policy,propagate σ see permit x y l]
  · by_cases h : Must σ see permit x
    · simp only [policy,h,decide_true]
      obtain ⟨y,l,b⟩ := h
      exact safe y x l b
    simp only [policy,h,decide_false]
    exact Classical.byContradiction fun b => h ⟨x,.refl _,b⟩
  intro alt u a x picked
  obtain ⟨y,l,b⟩ : Must σ see permit x := of_decide_eq_true picked
  rw [← u y x l]
  cases e : alt y
  · exact False.elim (b (e ▸ a y))
  rfl

/-- Extract local decoders. Values of an observation outside its
image are unconstrained. -/
theorem factor (policy : A × W → Bool) (h : Uniform σ see policy) :
    ∃ localBit : A → O → Bool, ∀ i w, localBit i (see i w) = policy (i,w) := by
  classical
  let positive := fun i o => ∃ w, see i w = o ∧ policy (i,w) = true
  refine ⟨fun i o => decide (positive i o),fun i w => ?_⟩
  cases e : policy (i,w)
  · apply decide_eq_false
    rintro ⟨v,l,t⟩
    have eq := h _ _ (.hidden i v w l)
    simp [e,t] at eq
  exact decide_eq_true ⟨w,rfl,e⟩

variable [DecidableEq A]

/-- Quantify over actual output homes computed from local information.
No coherence, two-way choice or shared decision bit in the premise. -/
def Implements (V R : Type) (home : A → O → A) :=
  ∀ w, let atW := fun i => home i (see i w)
       ((∃ inv, Inverse atW inv) ∧ ∀ i, ∃ j,
         Reads (result (V:=V) (R:=R) σ i) (fun a => a = atW i ∨ a = j)) ∧
       ∀ i, permit (i,w) (decide (atW i ≠ i))

theorem synthesis (away : ∀ i, i ≠ σ.next i) (x y : V) (diff : x ≠ y) (d : R) :
    (∃ home, Implements σ see permit V R home) ↔ Safe σ see permit := by
  constructor
  · rintro ⟨home,g⟩
    let moved := fun z : A × W => decide (home z.1 (see z.1 z.2) ≠ z.1)
    have equal : Uniform σ see moved := by
      intro a b l
      induction l with
      | refl => rfl
      | hidden _ _ _ e => simp only [moved,e]
      | symm _ ih => exact ih.symm
      | trans _ _ l r => exact l.trans r
      | sponsor i w =>
        obtain ⟨side,ok,e⟩ := (frontier σ _ away x y diff d).mp (g w).1
        have bit (j) : moved (j,w) = side j := by
          have eq := congrFun e j
          cases t : side j <;> simp [moved,eq,choose,t,Ne.symm (away j)]
        rw [bit,bit,ok]
    intro a b l blocked
    have legal (z : A × W) : permit z (moved z) := (g z.2).2 z.1
    have first := legal a
    have second := legal b
    rw [← equal a b l] at second
    cases ea : moved a
    · exact False.elim (blocked (ea ▸ first))
    exact ea ▸ second
  intro safe
  obtain ⟨policy,u,good,_⟩ := least σ see permit safe
  obtain ⟨bit,eq⟩ := factor σ see policy u
  refine ⟨fun i o => if bit i o then σ.next i else i,?_⟩
  intro w
  let side := fun i => policy (i,w)
  have ok : Coherent σ side := fun i => (u _ _ (.sponsor i w)).symm
  refine ⟨(frontier σ _ away x y diff d).mpr ⟨side,ok,?_⟩,fun i => ?_⟩
  · funext i
    simp only [choose,eq,side]
  have legal := good (i,w)
  cases h : policy (i,w) <;> simpa [eq,h,Ne.symm (away i)] using legal


/-- If any added information can realize the constraints, one
coherent bit per orbit suffices. No algorithm for computing this bit
from distributed observations is assumed. -/
theorem advice (away : ∀ i, i ≠ σ.next i) (x y : V) (diff : x ≠ y) (d : R)
    (possible : ∃ home, Implements σ see permit V R home) :
    ∃ bit : A → W → Bool, (∀ w, Coherent σ (fun i => bit i w)) ∧
      Implements σ bit permit V R (fun i b => if b then σ.next i else i) := by
  obtain ⟨policy,u,legal,_⟩ := least σ see permit
    ((synthesis σ see permit away x y diff d).mp possible)
  let bit := fun i w => policy (i,w)
  have ok (w) : Coherent σ (fun i => bit i w) :=
    fun i => (u _ _ (.sponsor i w)).symm
  refine ⟨bit,ok,fun w => ⟨(frontier σ _ away x y diff d).mpr ⟨_,ok w,rfl⟩,fun i => ?_⟩⟩
  cases h : policy (i,w) <;> simpa [bit,h,Ne.symm (away i)] using legal (i,w)

end Koto.EbbChoice
