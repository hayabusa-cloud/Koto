import CairnJoin

/-! Signed dependencies. A visible port can name an input already
committed by a previous installation. Hidden inputs need not be finite. -/
namespace Koto.Cairn

abbrev Theory (X : Type) := X → X → Bool → Prop
variable {X Y : Type} {g : Theory X} {x y z : X} {d e : Bool}

def obey (g : Theory X) (f : X → Bool) :=
  ∀ x y d, g x y d → f y = (f x ^^ d)

inductive Path (g : Theory X) : Theory X where
  | idle (x : X) : Path g x x false
  | edge {x y b} : g x y b → Path g x y b
  | back {x y b} : Path g x y b → Path g y x b
  | step {x y z a b} : Path g x y a → Path g y z b → Path g x z (a ^^ b)

def Clean (g : Theory X) := ∀ x, ¬Path g x x true

theorem along {f : X → Bool} (h : obey g f) : obey (Path g) f := by
  intro a b p r
  induction r with
  | idle => simp
  | edge w => exact h _ _ _ w
  | @back x y b _ ih => rw [ih]; cases b <;> simp
  | @step x y z a b _ _ u v => rw [v,u,Bool.xor_assoc]

theorem clean {f : X → Bool} (h : obey g f) : Clean g := by
  intro a p
  have t := along h _ _ _ p
  cases f a <;> simp_all

theorem unique (c : Clean g) (p : Path g x y d) (q : Path g x y e) : d = e := by
  cases d <;> cases e
  · rfl
  · exact (c _ (.step p (.back q))).elim
  · exact (c _ (.step p (.back q))).elim
  rfl

def included (g : Theory X) (atPort : Y → X) : Theory Y :=
  fun i j => Path g (atPort i) (atPort j)

/-- Pick the same justified Boolean value everywhere in a component
after transport to x. The predicate itself is independent of path choice. -/
theorem sectionOf (g : Theory X) (c : Clean g) :
    ∃ f, obey g f := by
  classical
  let near := fun x y => ∃ d, Path g y x d
  have existsNear (x) : ∃ y, near x y := ⟨x,false,.idle x⟩
  let root := fun x => Classical.choose (existsNear x)
  have any (x) : ∃ d, Path g (root x) x d := Classical.choose_spec (existsNear x)
  refine ⟨fun x => (any x).choose,fun x y d edge => ?_⟩
  have eq : near x = near y := by
    funext a
    exact propext ⟨fun ⟨_,p⟩ => ⟨_,.step p (.edge edge)⟩,
      fun ⟨_,p⟩ => ⟨_,.step p (.back (.edge edge))⟩⟩
  have sameRoot : root x = root y := by
    unfold root
    exact (show ∀ (p q : X → Prop) (u : ∃ x, p x) (v : ∃ x, q x),
      p = q → Classical.choose u = Classical.choose v from
      fun _ _ _ _ e => by cases e; rfl) _ _ _ _ eq
  have t : Path g (root y) x (any x).choose := sameRoot ▸ (any x).choose_spec
  exact unique c (any y).choose_spec (.step t (.edge edge))

/-- Eliminate all private vertices. Even an unobserved inconsistent
component prevents extension. Multiple port names may alias. -/
theorem extension (g : Theory X) (port : Y → X) (a : Y → Bool) :
    (∃ f, obey g f ∧ ∀ i, f (port i) = a i) ↔ Clean g ∧ obey (included g port) a := by
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨clean h,fun i j b p => by rw [← k i,← k j]; exact along h _ _ b p⟩
  classical
  rintro ⟨c,h⟩
  obtain ⟨f,w⟩ := sectionOf g c
  let flip := fun x => ∃ i b, Path g (port i) x b ∧ f (port i) ≠ a i
  refine ⟨fun x => f x ^^ decide (flip x),?_,?_⟩
  · intro x y b u
    have eq : flip x ↔ flip y :=
      ⟨fun ⟨i,_,p,k⟩ => ⟨i,_,.step p (.edge u),k⟩,
       fun ⟨i,_,p,k⟩ => ⟨i,_,.step p (.back (.edge u)),k⟩⟩
    dsimp only
    rw [w _ _ _ u,propext eq]
    cases b <;> simp
  intro i
  have iff' : flip (port i) ↔ f (port i) ≠ a i := by
    constructor
    · rintro ⟨j,b,p,k⟩
      rw [along w _ _ _ p,h _ _ _ p]
      cases b <;> simpa using k
    exact fun v => ⟨i,_,.idle _,v⟩
  dsimp only
  rw [propext iff']
  cases f (port i) <;> cases a i <;> simp

end Koto.Cairn
