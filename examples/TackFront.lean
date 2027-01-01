import TackSpan

/-! The maximal period of indecision is an ideal, not a single
deadline. Its minimal excluded instructions are precisely the gates
needed to enforce that ideal by waiting before local instructions. -/
namespace Koto.TackFront
open RippleCut RippleClock RippleClock.Event RipplePorts RippleExec TackDelta TackSpan

variable {A V W R : Type} [DecidableEq A] (p q : Program A V W R)
  (l : Cut A)

def Free (e : Event A) := l e ∨ effect p e = effect q e

def Region (e : Event A) :=
  ∃ t : Cut A, Closed (Dep p.src) t ∧ Sub t (Free p q l) ∧ t e

theorem closed : Closed (Dep p.src) (Region p q l) := by
  rintro a b ⟨t,c,s,h⟩ edge
  exact ⟨t,c,s,c _ _ h edge⟩

theorem free : Sub (Region p q l) (Free p q l) := by
  rintro e ⟨_,_,s,h⟩
  exact s e h

theorem includes (cl : Closed (Dep p.src) l) : Sub l (Region p q l) :=
  fun _ h => ⟨l,cl,fun _ a => Or.inl a,h⟩

theorem greatest {t : Cut A} (cl : Closed (Dep p.src) t) :
    Sub t (Region p q l) ↔ Agree p q l t := by
  constructor
  · intro sub e h a
    exact (free p q l _ (sub _ h)).resolve_left a
  intro eq e h
  refine ⟨t,cl,?_,h⟩
  intro a g
  by_cases m : l a
  · exact .inl m
  exact .inr (eq a g m)

theorem equation (e : Event A) :
    Region p q l e ↔ Free p q l e ∧ ∀ a, Dep p.src a e → Region p q l a := by
  refine ⟨fun h => ⟨free _ _ _ _ h,fun a => closed p q l a e h⟩,?_⟩
  rintro ⟨f,d⟩
  refine ⟨RippleCut.insert (Region p q l) e,?_,?_,.inl rfl⟩
  · rintro i j (rfl|h) a
    · exact .inr (d _ a)
    exact .inr (closed p q l _ _ h a)
  rintro i (rfl|h)
  · exact f
  exact free _ _ _ _ h

def Gate (e : Event A) :=
  ¬ Region p q l e ∧ ∀ a, Dep p.src a e → Region p q l a

theorem mismatch (e) (stop : Gate p q l e) :
    ¬ l e ∧ effect p e ≠ effect q e := by
  have bad : ¬ Free p q l e := fun h => stop.1 ((equation _ _ _ _).mpr ⟨h,stop.2⟩)
  exact ⟨fun h => bad (.inl h),fun h => bad (.inr h)⟩

/-- Any exact implementation by blocking instructions must block all
the minimal failures. Every additional block lies outside the region. -/
def ExactGates (block : Cut A) :=
  ∀ t : Cut A, Closed (Dep p.src) t → Sub l t →
    ((∀ e, t e → ¬ block e) ↔ Sub t (Region p q l))

theorem minimal (cl : Closed (Dep p.src) l) (block : Cut A) :
    ExactGates p q l block ↔
      Sub (Gate p q l) block ∧ ∀ e, Region p q l e → ¬ block e := by
  constructor
  · intro h
    have ok := (h _ (closed p q l) (includes p q l cl)).mpr (fun _ => id)
    refine ⟨?_,ok⟩
    intro e g
    apply Classical.byContradiction
    intro passes
    have add := extend (closed p q l) (b:=e) g
    have safe := (h _ add (fun i m => .inr (includes p q l cl i m))).mp
      (by
        rintro i (rfl|a)
        · exact passes
        exact ok i a)
    exact g.1 (safe e (.inl rfl))
  rintro ⟨gates,away⟩ t down _
  refine ⟨?_,fun h e m => away e (h e m)⟩
  intro passes i hi
  apply Classical.byContradiction
  intro no
  obtain ⟨e,m,g⟩ := enabled rank (strict p.src) down i hi (s:=Region p q l) no
  exact passes _ m (gates _ g)

variable {l}

theorem characterize {x : State A V W} (a : Related p x l) (b : Related q x l)
    {es u} (path : Steps (Dep p.src) l es u) :
    Robust p q l u ↔ Sub u (Region p q l) := by
  rw [TackSpan.exact p q a path,greatest _ _ _ (RippleCut.closed a.closed path)]
  exact and_iff_right b

theorem mirror {x : State A V W} (a : Related p x l) (b : Related q x l)
    (xs : List A) (all : ∀ i, i ∈ xs) (e : Event A) (h : Region p q l e) :
    Region q p l e := by
  let t := fun i => Region p q l i ∧ (l i ∨ rank i ≤ rank e)
  have down : Closed (Dep p.src) t := by
    rintro i j ⟨g,m⟩ edge
    refine ⟨closed p q l _ _ g edge,?_⟩
    exact m.elim (fun u => Or.inl (a.closed _ _ u edge))
      (fun le => Or.inr (Nat.le_trans (Nat.le_of_lt (strict _ _ _ edge)) le))
  have lowerCut : Sub l t := fun i m => ⟨includes p q l a.closed _ m,.inl m⟩
  obtain ⟨order,path⟩ := complete (xs:=universeOf xs (rank e+1))
    rank (strict p.src) down lowerCut (by
      intro i m ne
      have le := m.2.resolve_left ne
      apply (covers xs all _ _).mpr
      cases i <;> simp only [rank,before] at * <;> omega)
  have safe := (characterize p q a b path).mpr (fun _ m => m.1)
  obtain ⟨_,_,rel⟩ := lower p a path
  have after := (safe _ _ path (fun _ => id)).2 _ rel
  refine ⟨t,after.closed,?_,h,.inr (Nat.le_refl _)⟩
  intro i m
  exact (free p q l i m.1).imp_right Eq.symm

theorem symmetric {x : State A V W} (a : Related p x l) (b : Related q x l)
    (xs : List A) (all : ∀ i, i ∈ xs) : Region p q l = Region q p l :=
  funext fun e => propext ⟨mirror p q a b xs all e,mirror q p b a xs all e⟩

end Koto.TackFront
