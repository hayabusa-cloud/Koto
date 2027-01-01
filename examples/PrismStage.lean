import PrismFactor

/-! A finite local observation language. The residual grammar has just
two instructions. All inference of earlier causes and excluded futures
happens at construction time. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

inductive Script (E Y : Type) where
  | ret (y : Y)
  | probe (i : E) (yes no : Script E Y)

def Script.bind (t : Script E Y) (k : Y → Script E Z) : Script E Z := match t with
  | .ret y => k y
  | .probe i l r => .probe i (l.bind k) (r.bind k)

def bit (i : E) : Script E Bool := .probe i (.ret true) (.ret false)

def eval (w : World E) [DecidablePred w] : Script E Y → Y
  | .ret y => y
  | .probe i l r => if w i then eval w l else eval w r

theorem sequencing (w : World E) [DecidablePred w] (s : Script E Y)
    (k : Y → Script E Z) : eval w (s.bind k) = eval w (k (eval w s)) := by
  induction s with
  | ret => rfl
  | probe i l r a b => by_cases h : w i <;> simp [eval,Script.bind,h,a,b]

structure Context (E : Type) where
  pos : E → Bool
  neg : E → Bool

def initial (E : Type) : Context E := ⟨fun _ => false,fun _ => false⟩
def Context.Fits (g : Context E) (w : World E) :=
  (∀ i, g.pos i = true → w i) ∧ (∀ i, g.neg i = true → ¬ w i)

def Context.openAt (g : Context E) (i : E) := g.pos i = false ∧ g.neg i = false

variable [DecidableRel p.rel]

def Context.hit (g : Context E) (p : Order E) [DecidableRel p.rel] (i : E) : Context E :=
  ⟨fun j => g.pos j || decide (p.rel j i),g.neg⟩

def Context.miss (g : Context E) (p : Order E) [DecidableRel p.rel] (i : E) : Context E :=
  ⟨g.pos,fun j => g.neg j || decide (p.rel i j)⟩

def stage (p : Order E) [DecidableRel p.rel] (g : Context E) : Script E Y → Script E Y
  | .ret y => .ret y
  | .probe i l r =>
    if g.pos i then stage p g l
    else if g.neg i then stage p g r
    else .probe i (stage p (g.hit p i) l) (stage p (g.miss p i) r)

variable {g : Context E} {t : Script E Y}

theorem hitFits (cut : p.Cut w) (h : g.Fits w) (b : w i) : (g.hit p i).Fits w := by
  refine ⟨?_,h.2⟩
  intro j x
  simp [Context.hit] at x
  exact x.elim (h.1 _) (fun e => cut e b)

theorem missFits (cut : p.Cut w) (h : g.Fits w) (b : ¬ w i) : (g.miss p i).Fits w := by
  refine ⟨h.1,?_⟩
  intro j x
  simp [Context.miss] at x
  exact x.elim (h.2 _) (fun e a => b (cut e a))

theorem specializes [DecidablePred w] (cut : p.Cut w) (h : g.Fits w) (s : Script E Y) :
    eval w (stage p g s) = eval w s := by
  induction s generalizing g with
  | ret => rfl
  | probe j l r a b =>
    rw [stage,eval]
    split
    next e => simpa [h.1 _ e] using a h
    next =>
      split
      next e => simpa [h.2 _ e] using b h
      next =>
        rw [eval]
        split
        next e => exact a (hitFits cut h e)
        next e => exact b (missFits cut h e)

/-- An invariant on the emitted control graph. No run-time copy of g. -/
inductive Direct (p : Order E) [DecidableRel p.rel] : Context E → Script E Y → Prop
  | ret {g : Context E} {y : Y} : Direct p g (.ret y)
  | probe {g : Context E} {i : E} {l r : Script E Y} (fresh : g.openAt i)
      (left : Direct p (g.hit p i) l) (right : Direct p (g.miss p i) r) :
      Direct p g (.probe i l r)

theorem emitted (p : Order E) [DecidableRel p.rel] (g : Context E) (s : Script E Y) :
    Direct p g (stage p g s) := by
  induction s generalizing g with
  | ret => exact .ret
  | probe j l r a b =>
    rw [stage]
    cases x : g.pos j
    · cases y : g.neg j
      · exact .probe ⟨x,y⟩ (a _) (b _)
      · exact b _
    · exact a _

structure Sound (p : Order E) (g : Context E) : Prop where
  down : p.Cut (fun i => g.pos i = true)
  up : Upward p (fun i => g.neg i = true)
  disjoint : ∀ i, g.pos i = true → g.neg i = true → False

omit [DecidableRel p.rel] in
theorem emptySound (p : Order E) : Sound p (initial E) :=
  ⟨fun _ _ _ h => h,fun _ _ _ h => h,by simp [initial]⟩

theorem Sound.hit (s : Sound p g) (o : g.openAt i) : Sound p (g.hit p i) := by
  constructor
  · intro j k r h
    simp [Context.hit] at h ⊢
    exact h.imp (s.down r) (p.trans r)
  · exact s.up
  · intro j h b
    simp [Context.hit] at h
    rcases h with a|a
    · exact s.disjoint j a b
    have e := s.up a b
    simp [o.2] at e

theorem Sound.miss (s : Sound p g) (o : g.openAt i) : Sound p (g.miss p i) := by
  constructor
  · exact s.down
  · intro j k r h
    simp [Context.miss] at h ⊢
    exact h.imp (s.up r) (fun a => p.trans a r)
  · intro j h b
    simp [Context.miss] at b
    rcases b with a|a
    · exact s.disjoint j h a
    have e := s.down a h
    simp [o.1] at e

omit [DecidableRel p.rel] in
theorem freedom (s : Sound p g) :
    g.openAt i ↔ ∃ x y, p.Cut x ∧ g.Fits x ∧ p.Cut y ∧ g.Fits y ∧ ¬ x i ∧ y i := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,fun j => ¬g.neg j = true,s.down,
      ⟨fun _ h => h,fun j h t => s.disjoint j t h⟩,
      fun _ _ r h t => h (s.up r t),
      ⟨s.disjoint,fun _ h t => t h⟩,by simp [a],by simp [b]⟩
  · rintro ⟨x,y,_,a,_,b,k,l⟩
    exact ⟨Bool.eq_false_iff.mpr (fun h => k (a.1 _ h)),Bool.eq_false_iff.mpr (fun h => b.2 _ h l)⟩

end Koto.Prism
