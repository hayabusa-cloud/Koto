import TernArity

/-! Hiding a table of private Boolean decisions. Finitely many
negative equalities on installation names suffice to refute a policy,
even when the table and the space of executions are infinite. -/
namespace Koto.Tern
open Loom
variable {E I J : Type}

def Apart (r : Scope E) (l : List (E × E)) :=
  ∀ p ∈ l, ¬r.tie p.1 p.2

def Closed (P : Scope E → Prop) :=
  ∀ r, ¬P r → ∃ l, Apart r l ∧ ∀ q, Apart q l → ¬P q

def FiniteFailure (P : Scope E → (I → Bool) → Prop) :=
  ∀ r f, ¬P r f → ∃ l d, Apart r l ∧
    ∀ q g, Apart q l → Same d f g → ¬P q g

theorem cover (d : (I → Bool) → List I) :
    ∃ fs : List (I → Bool), ∀ g : I → Bool, ∃ f ∈ fs, Same (d f) f g := by
  classical
  let test := fun (f g : I → Bool) => ¬Same (d f) f g
  have localTest (f) : Local (test f) := by
    refine ⟨d f,?_⟩
    intro g h s t eq
    exact t (fun i m => (eq i m).trans (s i m).symm)
  have bound (i : I) : ∃ f, ∀ g, test f g → g i ∈ [true,false] :=
    ⟨fun _ => false,fun g _ => by cases g i <;> simp⟩
  have all := compact test localTest (fun _ => [true,false]) bound
  apply Classical.byContradiction
  intro no
  have finite (fs : List (I → Bool)) : ∃ g, ∀ f ∈ fs, test f g := by
    obtain ⟨g,u⟩ := Classical.not_forall.mp (show ¬∀ g, ∃ f ∈ fs, Same (d f) f g from
      fun h => no ⟨fs,h⟩)
    exact ⟨g,fun f h e => u ⟨f,h,e⟩⟩
  obtain ⟨g,h⟩ := all.mpr finite
  exact h g (fun _ _ => rfl)

theorem eliminate {P : Scope E → (I → Bool) → Prop} (h : FiniteFailure P) :
    Closed (fun r => ∃ f, P r f) := by
  classical
  intro r n
  have witness (f : I → Bool) := h r f (fun t => n ⟨f,t⟩)
  let l := fun f => (witness f).choose
  let d := fun f => (witness f).choose_spec.choose
  have use (f : I → Bool) : Apart r (l f) ∧
      ∀ q g, Apart q (l f) → Same (d f) f g → ¬P q g :=
    (witness f).choose_spec.choose_spec
  obtain ⟨fs,k⟩ := cover d
  refine ⟨fs.flatMap l,?_,?_⟩
  · intro p m
    obtain ⟨f,_,t⟩ := List.mem_flatMap.mp m
    exact (use f).1 p t
  rintro q a ⟨g,b⟩
  obtain ⟨f,m,s⟩ := k g
  exact (use f).2 q g (fun p v => a p (List.mem_flatMap.mpr ⟨f,m,v⟩)) s b

/-- Public cells can remain shared across any family of components. -/
theorem hide {P : Scope E → (J → Bool) → (I → Bool) → Prop}
    (h : ∀ r f g, ¬P r f g → ∃ l a b, Apart r l ∧ ∀ q u v,
      Apart q l → Same a f u → Same b g v → ¬P q u v) :
    FiniteFailure (fun r f => ∃ g, P r f g) := by
  classical
  intro r f n
  have z (g : I → Bool) := h r f g (fun t => n ⟨g,t⟩)
  let l := fun g => (z g).choose
  let a := fun g => (z g).choose_spec.choose
  let b := fun g => (z g).choose_spec.choose_spec.choose
  have use (g) : Apart r (l g) ∧ ∀ q u v, Apart q (l g) → Same (a g) f u →
      Same (b g) g v → ¬P q u v := (z g).choose_spec.choose_spec.choose_spec
  obtain ⟨gs,k⟩ := cover b
  refine ⟨gs.flatMap l,gs.flatMap a,?_,?_⟩
  · intro p m
    obtain ⟨g,_,t⟩ := List.mem_flatMap.mp m
    exact (use g).1 p t
  rintro q u hl ha ⟨v,y⟩
  obtain ⟨g,m,s⟩ := k v
  exact (use g).2 q u v (fun p t => hl p (List.mem_flatMap.mpr ⟨g,m,t⟩))
    (fun p t => ha p (List.mem_flatMap.mpr ⟨g,m,t⟩)) s y

end Koto.Tern
