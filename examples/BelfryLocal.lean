import BelfryContext

/-! One endpoint can switch before the other. A row is a *possible*
receipt, rather than an agreed version. The two endpoints get their
respective keys only. Old bits are literals with no encoder request. -/
namespace Koto.Belfry
open Cairn
variable {F W X S V B : Type}

structure View (F X S : Type) where
  key : Policy F → X → S
  apart : X → X → List F → Prop
  law : ∀ p x y, key p x = key p y ↔ ∃ l, apart x y l ∧ misses p l

structure Scene (F W X S V B : Type) where
  source : W → Sum Bool X
  issue : View F X S
  read : View F W V
  answer : W → B
  exclude : W → List F

def value (send : X → Bool) : Sum Bool X → Bool := Sum.elim id send

namespace Scene
variable (q : Scene F W X S V B) (p : Policy F)

def live (w : W) := misses p (q.exclude w)

def Local (f : S → Bool) (d : V → Bool → B) :=
  ∀ w, q.live p w →
    d (q.read.key p w) (value (fun x => f (q.issue.key p x)) (q.source w)) = q.answer w

def feasible := ∃ f d, q.Local p f d

def Valid (f : X → Bool) :=
  (∀ x y, q.issue.key p x = q.issue.key p y → f x = f y) ∧
  ∀ w z, q.live p w → q.live p z → q.read.key p w = q.read.key p z →
    value f (q.source w) = value f (q.source z) → q.answer w = q.answer z

theorem localize [Inhabited B] :
    q.feasible p ↔ ∃ f, q.Valid p f := by
  constructor
  · rintro ⟨f,d,h⟩
    refine ⟨fun x => f (q.issue.key p x),fun _ _ e => congrArg f e,?_⟩
    intro w z a b v t
    rw [← h w a,← h z b,v,t]
  rintro ⟨f,g,h⟩
  obtain ⟨s,hs⟩ := (factor (q.issue.key p) f).mpr g
  let key := fun w : {w // q.live p w} =>
    (q.read.key p w.val,value f (q.source w.val))
  obtain ⟨d,hd⟩ := (factor key (fun w => q.answer w.val)).mpr
    (fun a b e => h _ _ a.property b.property (congrArg Prod.fst e) (congrArg Prod.snd e))
  refine ⟨s,fun a b => d (a,b),fun w u => ?_⟩
  have b : (fun x => s (q.issue.key p x)) = f := funext hs
  rw [b]
  exact hd ⟨w,u⟩

inductive rule (q : Scene F W X S V B) : List F → Theory (Sum Bool X) where
  | literal : rule q [] (.inl false) (.inl true) true
  | same (x y l) (e : q.issue.apart x y l) : rule q l (.inr x) (.inr y) false
  | clash (w z l) (e : q.read.apart w z l) (ne : q.answer w ≠ q.answer z) :
      rule q (q.exclude w ++ q.exclude z ++ l) (q.source w) (q.source z) true

theorem sound {f : X → Bool} (h : q.Valid p f) : obey (active q.rule p) (value f) := by
  rintro _ _ _ ⟨l,k,u⟩
  cases k with
  | literal => rfl
  | same x y l e =>
    simpa [value] using (h.1 x y ((q.issue.law p x y).mpr ⟨l,e,u⟩)).symm
  | clash w z l e ne =>
    obtain ⟨a,d⟩ := append.mp u
    have t : value f (q.source w) ≠ value f (q.source z) :=
      fun b => ne (h.2 _ _ (append.mp a).1 (append.mp a).2
        ((q.read.law p _ _).mpr ⟨l,e,d⟩) b)
    revert t
    cases value f (q.source w) <;> cases value f (q.source z) <;> decide

def normal (g : Sum Bool X → Bool) (x : X) := g (.inr x) ^^ g (.inl false)

theorem recover {g : Sum Bool X → Bool} (h : obey (active q.rule p) g) :
    q.Valid p (normal g) := by
  have v : ∀ i, value (normal g) i = (g i ^^ g (.inl false)) := by
    rintro (b|x)
    · have e := h _ _ _ ⟨[],.literal,by simp [misses]⟩
      cases b <;> simp [value,e]
    rfl
  constructor
  · intro x y e
    obtain ⟨l,u,d⟩ := (q.issue.law p x y).mp e
    have a := h _ _ _ ⟨l,.same x y l u,d⟩
    simp [normal,a]
  intro w z a b e t
  apply Classical.byContradiction
  intro ne
  obtain ⟨l,u,d⟩ := (q.read.law p w z).mp e
  have r := h _ _ _ ⟨_,.clash w z l u ne,append.mpr ⟨append.mpr ⟨a,b⟩,d⟩⟩
  rw [v,v,r] at t
  revert t
  cases g (q.source w) <;> cases g (.inl false) <;> decide

theorem criterion [Inhabited B] : q.feasible p ↔ meets p (loss q.rule) := by
  rw [q.localize,← obstruction]
  constructor
  · rintro ⟨f,u⟩
    exact clean (q.sound p u)
  intro ok
  obtain ⟨g,h⟩ := sectionOf _ ok
  exact ⟨normal g,q.recover p h⟩

end Scene
end Koto.Belfry
