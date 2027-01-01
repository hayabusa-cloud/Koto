import CairnSolve

namespace Koto.Cairn
variable {W X R A B J : Type}

/-- A sender has one private observation. Reader r retains its own data
and must receive the answer for this history. -/
structure Task (W X R A B : Type) where
  sense : W → X
  view : Stream R W A
  answer : Stream R W B

namespace Task
variable (p : Task W X R A B)

def conflict (x y : X) := ∃ r w z, p.sense w = x ∧ p.sense z = y ∧
  p.view r w = p.view r z ∧ p.answer r w ≠ p.answer r z

def theory : Theory X := fun x y d => d = true ∧ p.conflict x y

def Decodes (f : X → Bool) :=
  ∃ g : R → A × Bool → B, ∀ r w, g r (p.view r w, f (p.sense w)) = p.answer r w

def Valid (f : X → Bool) :=
  ∀ r w z, p.view r w = p.view r z → f (p.sense w) = f (p.sense z) →
    p.answer r w = p.answer r z

theorem paired (f : X → Bool) :
    p.Valid f ↔ obey p.theory f := by
  constructor
  · rintro h _ _ _ ⟨rfl,r,w,z,rfl,rfl,eq,ne⟩
    have diff : f (p.sense w) ≠ f (p.sense z) := fun t => ne (h r w z eq t)
    revert diff
    cases f (p.sense w) <;> cases f (p.sense z) <;> decide
  intro h r w z eq t
  apply Classical.byContradiction
  intro bad
  have k := h _ _ _ ⟨rfl,r,w,z,rfl,rfl,eq,bad⟩
  rw [t] at k
  cases r' : f (p.sense z) <;> simp [r'] at k

theorem decoded [Inhabited B] (f : X → Bool) :
    p.Decodes f ↔ p.Valid f := by
  constructor
  · rintro ⟨g,h⟩ r w z eq t
    rw [← h r w,← h r z,eq,t]
  intro h
  have one (r : R) := (factor (fun w => (p.view r w,f (p.sense w))) (p.answer r)).mpr
    (fun x y eq => h r x y (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  exact ⟨fun r => (one r).choose,fun r => (one r).choose_spec⟩

theorem handoff [Inhabited B] (port : J → X) (bits : J → Bool) :
    (∃ f, p.Decodes f ∧ ∀ j, f (port j) = bits j) ↔
      Clean p.theory ∧ obey (included p.theory port) bits := by
  simp only [decoded,paired,extension]

/-- A direct connection to the fixed-support semantics. The only
external observation of a reader is its port, including its own sensor. -/
def relay : Net R Unit W Bool X Unit where
  level _ := 0
  past _ := []
  before _ _ h := (List.not_mem_nil h).elim
  hear _ := []
  sense _ := p.sense
  menu _ := [false,true]
  need q := ∃ r x y, p.answer r x ≠ p.answer r y ∧ q = ⟨[r],[()],x,y⟩
  expose := id

theorem installed :
    p.relay.Runs p.view ↔ ∃ f, p.Valid f := by
  constructor
  · rintro ⟨c,_,loc,req⟩
    obtain ⟨f,h⟩ := (factor p.sense (fun w => c ((),w))).mpr
      (fun x y e => loc () x y e (by simp [relay,holds,ask]) (by simp [relay,EqualOn]))
    refine ⟨f,fun r w z a b => Classical.byContradiction fun diff => ?_⟩
    rw [h,h] at b
    exact req _ ⟨r,w,z,diff,rfl⟩ (by simpa [holds,ask,same] using a)
      (fun e _ => by cases e; exact b)
  rintro ⟨f,h⟩
  refine ⟨fun a => f (p.sense a.2),?_,fun _ _ _ t _ _ => congrArg f t,?_⟩
  · intro e w
    change f (p.sense w) ∈ [false,true]
    cases f (p.sense w) <;> simp
  rintro _ ⟨r,w,z,diff,rfl⟩ obs k
  exact diff (h r w z (asking.mp obs _ List.mem_cons_self) (k _ List.mem_cons_self))

theorem criterion : p.relay.Runs p.view ↔ Clean p.theory := by
  rw [installed]
  simp only [paired]
  exact ⟨fun ⟨_,h⟩ => clean h,sectionOf _⟩

end Task
end Koto.Cairn
