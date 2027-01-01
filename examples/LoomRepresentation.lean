import LoomProfile

/-! Every hereditary profile of finite character has a presentation
with a single Boolean offer per future and three histories in total.
The set of mandatory readers can be infinite. -/
namespace Koto.Loom

open Chain

inductive History where
  | base
  | mark
  | spare

open History

variable {I E W D : Type}

def present (p : Profile I) : Network I I History Bool where
  stage _ := 0
  past _ := []
  before := by simp
  raw _ := Eq
  hold _ := Eq
  menu _ := [false,true]
  fixed q := (∃ i, q = ⟨[i],base,mark⟩) ∨
    ∃ l, ¬p (members l) ∧ q = ⟨l,mark,spare⟩
  want i q := q = ⟨[i],base,spare⟩

theorem singleton (c : Code I History Bool) (i : I) (x y : History) :
    Sep c ⟨[i],x,y⟩ ↔ c (i,x) ≠ c (i,y) := by simp [Sep]

theorem clash (a b c : Bool) (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem sound {p : Profile I} (f : Finitary p) : sub (present p).admits p := by
  rintro s ⟨c,legal,use⟩
  apply f s
  intro l m
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,k,d⟩ := legal.2.2 _ (.inr ⟨l,bad,rfl⟩)
  have x := (singleton c i base mark).mp (legal.2.2 _ (.inl ⟨i,rfl⟩))
  have y := (singleton c i base spare).mp (use i (m i k) _ rfl)
  exact d (clash _ _ _ x y)

theorem complete {p : Profile I} (d : Hereditary p) : sub p (present p).admits := by
  classical
  intro s ok
  let c : Code I History Bool := fun a => match a.2 with
    | base => false
    | mark => true
    | spare => decide (s a.1)
  refine ⟨c,⟨?_,?_,?_⟩,?_⟩
  · intro i x
    change c (i,x) ∈ [false,true]
    cases c (i,x) <;> simp
  · rintro i x y (rfl|⟨rfl,_⟩) <;> rfl
  · rintro q (⟨i,rfl⟩|⟨l,bad,rfl⟩)
    · exact (singleton c i base mark).mpr Bool.false_ne_true
    apply Classical.byContradiction
    intro no
    apply bad
    refine d _ s ?_ ok
    intro i h
    apply Classical.byContradiction
    intro hi
    apply no
    exact ⟨i,h,by simp [c,hi]⟩
  rintro i m q rfl
  exact ⟨i,List.mem_cons_self,by simp [c,m]⟩

theorem representation (p : Profile I) :
    Hereditary p ∧ Finitary p ↔ ∃ n : Network I I History Bool, n.admits = p := by
  constructor
  · rintro ⟨d,f⟩
    exact ⟨present p,equal (sound f) (complete d)⟩
  rintro ⟨n,rfl⟩
  exact ⟨n.down,n.finite⟩

theorem compress (n : Network I E W D) : (present n.admits).admits = n.admits :=
  equal (sound n.finite) (complete n.down)

end Koto.Loom
