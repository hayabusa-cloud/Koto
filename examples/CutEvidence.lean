import Init

/-! Which existing writes can carry enough evidence to let a survivor
resume? A state can be a history. A crash observation may depend on the
survivor. The demanded result can quotient histories by client behavior. -/
namespace Koto.CutEvidence
open scoped Classical

structure World (X A I O D : Type) where
  edge : X → X → Prop
  writes : X → X → A → Prop
  live : I → X → Prop
  sees : I → X → O
  reads : I → A → Prop
  need : X → D

variable {X A I O D : Type} (w : World X A I O D)
  {L : A → Type}

abbrev Mark (X : Type) {A : Type} (L : A → Type) := X → (a : A) → L a

def Frame (f : Mark X L) :=
  ∀ x y, w.edge x y → ∀ a, ¬ w.writes x y a → f x a = f y a

def Clash (i : I) (x y : X) :=
  w.live i x ∧ w.live i y ∧ w.sees i x = w.sees i y ∧ w.need x ≠ w.need y

def Separates (f : Mark X L) :=
  ∀ i x y, Clash w i x y → ∃ a, w.reads i a ∧ f x a ≠ f y a

def Works (f : Mark X L) := Frame w f ∧ Separates w f

noncomputable def view (f : Mark X L) (i : I) (x : X) (a : A) :=
  if w.reads i a then some (f x a) else none

def Recovers (f : Mark X L) :=
  ∃ dec : I → O → ((a : A) → Option (L a)) → Option D,
    ∀ i x, w.live i x → dec i (w.sees i x) (view w f i x) = some (w.need x)

def Feasible (L : A → Type) := ∃ f : Mark X L, Frame w f ∧ Recovers w f

theorem decoder (f : Mark X L) : Recovers w f ↔ Separates w f := by
  constructor
  · rintro ⟨dec,ok⟩ i x y ⟨u,v,eq,ne⟩
    apply Classical.byContradiction
    intro no
    have common : view w f i x = view w f i y := by
      funext a
      by_cases h : w.reads i a
      · have e : f x a = f y a := Classical.byContradiction fun d => no ⟨a,h,d⟩
        simp [view,h,e]
      simp [view,h]
    have t := ok i x u
    rw [eq,common,ok i y v] at t
    exact ne (Option.some.inj t.symm)
  intro sep
  let cell (i : I) (o : O) (p : (a : A) → Option (L a)) (x : X) :=
    w.live i x ∧ w.sees i x = o ∧ view w f i x = p
  refine ⟨fun i o p => if g : ∃ x, cell i o p x then some (w.need g.choose) else none,?_⟩
  intro i x onPath
  have m : ∃ y, cell i (w.sees i x) (view w f i x) y := ⟨x,onPath,rfl,rfl⟩
  dsimp only
  rw [dite_eq_left m]
  apply congrArg some
  apply Classical.byContradiction
  intro ne
  obtain ⟨live,eq,e⟩ := m.choose_spec
  obtain ⟨a,r,h⟩ := sep i m.choose x ⟨live,onPath,eq,ne⟩
  exact h (by simpa [view,r] using congrFun e a)

theorem existence : Feasible w L ↔ ∃ f : Mark X L, Works w f := by
  unfold Feasible Works
  exact exists_congr fun f => and_congr_right fun _ => decoder w f

/-- At field a take undirected components after removing the edges
where an effective write to that field is possible. -/
inductive Tied (a : A) : X → X → Prop
  | refl (x) : Tied a x x
  | stay {x y} : w.edge x y → ¬ w.writes x y a → Tied a x y
  | symm {x y} : Tied a x y → Tied a y x
  | trans {x y z} : Tied a x y → Tied a y z → Tied a x z

theorem constant {f : Mark X L} (ok : Frame w f) {a x y}
    (e : Tied w a x y) : f x a = f y a := by
  induction e with
  | refl => rfl
  | stay step absent => exact ok _ _ step a absent
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r

def component (x : X) (a : A) := Tied w a x

theorem connected (x y : X) (a : A) :
    component w x a = component w y a ↔ Tied w a x y := by
  constructor
  · intro h
    change component w x a y
    rw [h]
    exact .refl y
  intro h
  funext z
  exact propext ⟨Tied.trans (Tied.symm h),Tied.trans h⟩

theorem universal : Frame w (L := fun _ => X → Prop) (component w) :=
  fun x y e a away => (connected w x y a).mpr (.stay e away)

/-- Every field can be colored independently on its forced components.
The decoder only imposes joint inequalities at observable conflicts. -/
theorem coloring :
    Feasible w L ↔ ∃ paint : (a : A) → (X → Prop) → Option (L a),
      (∀ x a, (paint a (component w x a)).isSome) ∧
      ∀ i x y, Clash w i x y → ∃ a, w.reads i a ∧
        paint a (component w x a) ≠ paint a (component w y a) := by
  rw [existence]
  constructor
  · rintro ⟨f,frame,sep⟩
    let P (a : A) (c : X → Prop) :=
      if e : ∃ x, component w x a = c then some (f e.choose a) else none
    have eq (x a) : P a (component w x a) = some (f x a) := by
      have h : ∃ y, component w y a = component w x a := ⟨x,rfl⟩
      unfold P
      rw [dite_eq_left h,constant w frame ((connected w _ _ _).mp h.choose_spec)]
    refine ⟨P,by intro x a; rw [eq]; rfl,?_⟩
    intro i x y bad
    obtain ⟨a,m,ne⟩ := sep i x y bad
    exact ⟨a,m,by rw [eq,eq]; exact mt Option.some.inj ne⟩
  rintro ⟨paint,has,sep⟩
  let f := fun x a => (paint a (component w x a)).get (has x a)
  have eq (x a) : some (f x a) = paint a (component w x a) := Option.some_get _
  refine ⟨f,?_,?_⟩
  · intro x y e a away
    apply Option.some.inj
    rw [eq,eq,universal w _ _ e a away]
  intro i x y bad
  obtain ⟨a,r,ne⟩ := sep i x y bad
  exact ⟨a,r,fun h => ne ((eq _ _).symm.trans ((congrArg some h).trans (eq _ _)))⟩

theorem possible :
    (∃ L, Feasible w L) ↔ ∀ i x y, Clash w i x y → ∃ a, w.reads i a ∧ ¬ Tied w a x y := by
  constructor
  · rintro ⟨L,ok⟩ i x y bad
    obtain ⟨f,frame,sep⟩ := (existence w).mp ok
    obtain ⟨a,m,ne⟩ := sep i x y bad
    exact ⟨a,m,mt (constant w frame) ne⟩
  intro test
  refine ⟨fun _ => X → Prop,(existence w).mpr ⟨_,universal w,?_⟩⟩
  intro i x y bad
  obtain ⟨a,r,ne⟩ := test i x y bad
  exact ⟨a,r,mt (connected w x y a).mp ne⟩

end Koto.CutEvidence
