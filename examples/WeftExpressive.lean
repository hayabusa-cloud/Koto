import WeftMachine

namespace Koto.Weft

/-! How restrictive is the clause semantics? A single sender knows a
single optional index. A link may reveal the index when it is incident
and otherwise has to identify it with absence. There is one world per
clause and one additional world for absence. -/

variable {E J : Type} (edge : J → E → Prop) (want : J → Prop) (A : E → Prop)

noncomputable def probe (x : Option J) (j : J) : Bool := by
  classical
  exact decide (x = some j)

def projection (edge : J → E → Prop) : Plant Bool E (Option J) where
  seen := fun i _ x y => i = false → x = y
  retains := fun _ _ _ _ _ _ h => h
  src := fun _ => false
  dst := fun _ => true
  delay := fun _ => 1
  positive := fun _ => Nat.zero_lt_one
  guard := fun e x y => ∀ j, edge j e → probe x j = probe y j

def once (A : E → Prop) : Calendar E := fun e t => A e ∧ t = 0

def request (want : J → Prop) : Demand Bool (Option J) :=
  fun i t x y => i = true → t = 1 → ∀ j, want j → probe x j = probe y j

theorem coverage :
    Possible (projection edge) (once A) (request want) ↔
    ∀ j, want j → ∃ e, A e ∧ edge j e := by
  classical
  constructor
  · rintro ⟨_,m,h,k⟩ j g
    apply Classical.byContradiction
    intro z
    let x : Option J := none
    let y : Option J := some j
    have u : same (projection edge) (once A) m true 1 x y := by
      refine ⟨by simp [projection],?_⟩
      intro e s a _ _
      apply h e s a x y
      refine .inr ?_
      intro l r
      have v : l ≠ j := by
        rintro rfl
        exact z ⟨e,a.1,r⟩
      simp [x,y,probe,Ne.symm v]
    have q := k true 1 x y u rfl rfl j g
    simp [x,y,probe] at q
  intro cover
  apply criterion.mpr
  intro i t x y n
  have diff : ∃ j, want j ∧ probe x j ≠ probe y j := by
    apply Classical.byContradiction
    intro z
    exact n fun _ _ j w => Classical.byContradiction fun g => z ⟨j,w,g⟩
  obtain ⟨j,w,k⟩ := diff
  obtain ⟨e,on,l⟩ := cover j w
  have dst : i = true := Classical.byContradiction fun m => n fun g => False.elim (m g)
  have time : t = 1 := Classical.byContradiction fun m => n fun _ g => False.elim (m g)
  subst i t
  refine .route e 0 (fun u => probe u j) ⟨on,rfl⟩ rfl (Nat.le_refl _) (fun _ _ g => g j l) k ?_
  intro u v g
  exact .read fun h => g (congrArg (fun w => probe w j) (h rfl))

/-- A fixed two-site plant for a given vocabulary. Only the required
output relation changes with the scheduling predicate. -/
def allCuts (E : Type) := projection (fun (z : E → Prop) e => ¬ z e)

def increasing (P : (E → Prop) → Prop) :=
  ∀ a b, (∀ e, a e → b e) → P a → P b

theorem expressive (P : (E → Prop) → Prop) (up : increasing P) :
    Possible (allCuts E) (once A) (request (fun z => ¬ P z)) ↔ P A := by
  rw [allCuts,coverage]
  constructor
  · intro h
    exact Classical.byContradiction fun n =>
      let ⟨_,a,g⟩ := h A n
      g a
  intro h z k
  exact Classical.byContradiction fun n =>
    k (up A z (fun e a => Classical.byContradiction fun g => n ⟨e,a,g⟩) h)

theorem characterization (P : (E → Prop) → Prop) : increasing P ↔
    ∃ (S W : Type) (p : Plant S E W) (d : Demand S W),
      ∀ a, Possible p (once a) d ↔ P a := by
  constructor
  · exact fun h => ⟨_,_,allCuts E,_,fun a => expressive a P h⟩
  rintro ⟨_,_,p,d,h⟩ a b inc k
  exact (h b).mp (extend ((h a).mpr k) (fun e _ v => ⟨inc e v.1,v.2⟩))

end Koto.Weft
