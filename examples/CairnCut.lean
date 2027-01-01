import CairnCompile

namespace Koto.Cairn

variable {X Y J : Type}

def Entails (g : Theory X) (x y : X) (b : Bool) :=
  ∀ f, obey g f → f y = (f x ^^ b)

/-- If every solution relates two reports, a path explains it. Outside
the component of x one can independently reverse a whole component. -/
theorem explained {g : Theory X} (h : Clean g) {x y : X} {b : Bool} :
    Entails g x y b ↔ Path g x y b := by
  classical
  refine ⟨fun t => ?_,fun w f u => along u _ _ _ w⟩
  obtain ⟨f,u⟩ := sectionOf g h
  let part := fun z => ∃ d, Path g x z d
  have v : obey g (fun z => f z ^^ decide (part z)) := by
    intro a z d e
    have eq : part a ↔ part z :=
      ⟨fun ⟨_,p⟩ => ⟨_,.step p (.edge e)⟩,
       fun ⟨_,p⟩ => ⟨_,.step p (.back (.edge e))⟩⟩
    dsimp only
    simp only [u _ _ _ e,eq]
    cases d <;> simp
  have e := t f u
  by_cases k : part y
  · obtain ⟨d,p⟩ := k
    have m := (along u _ _ _ p).symm.trans e
    have eq : d = b := by cases f x <;> simp_all
    exact eq ▸ p
  have a := t _ v
  have start : part x := ⟨_,.idle _⟩
  simp only [decide_eq_true start,decide_eq_false k,e] at a
  cases d : f x <;> cases b <;> simp [d] at a

def extendsBits (g : Theory X) (s : J → X) (a : J → Bool) :=
  ∃ f, obey g f ∧ ∀ i, f (s i) = a i

/-- The negative case has an empty interface language even if the
inconsistent component never reaches a port. -/
theorem substitution (g : Theory X) (s : J → X) (k : Theory Y) (r : J → Y) :
    (∀ a, extendsBits g s a → extendsBits k r a) ↔
      (Clean g → Clean k ∧ ∀ i j b, included k r i j b → included g s i j b) := by
  constructor
  · intro h c
    obtain ⟨f,u⟩ := sectionOf g c
    have live := h (f ∘ s) ⟨f,u,fun _ => rfl⟩
    refine ⟨(extension _ _ _).mp live |>.1,fun i j b p => (explained c).mp ?_⟩
    intro d w
    exact ((extension k r (d ∘ s)).mp (h _ ⟨d,w,fun _ => rfl⟩)).2 i j b p
  intro h a u
  obtain ⟨c,w⟩ := (extension _ _ _).mp u
  exact (extension _ _ _).mpr ⟨(h c).1,fun i j b p => w _ _ _ ((h c).2 i j b p)⟩

/-- Any incompatibility on one particular published assignment
already occurs on zero or two names. -/
theorem pairTest {g : Theory X} {s : J → X} {a : J → Bool} :
    extendsBits g s a ↔ Clean g ∧ ∀ i j : J, ∃ f, obey g f ∧
      f (s i) = a i ∧ f (s j) = a j := by
  constructor
  · rintro ⟨f,h,u⟩
    exact ⟨clean h,fun i j => ⟨f,h,u i,u j⟩⟩
  rintro ⟨c,h⟩
  apply (extension _ _ _).mpr
  refine ⟨c,fun i j b p => ?_⟩
  obtain ⟨f,u,v,w⟩ := h i j
  rw [← v,← w]
  exact along u _ _ _ p

end Koto.Cairn
