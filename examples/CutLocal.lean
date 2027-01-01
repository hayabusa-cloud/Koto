import CutEvidence

/-! A writer sees its immediate local input and a grant of old fields.
The least equations imposed by its ignorance propagate across addresses.
No enumeration of histories, roles, payloads or fan-in. -/
namespace Koto.CutLocal
open CutEvidence
open scoped Classical

structure Port (X A P : Type) where
  input : A → X → X → P
  grant : A → A → Prop

variable {X A I O D P : Type} (w : World X A I O D) (p : Port X A P)
  {L : A → Type}

def Put (a : A) (x y : X) := w.edge x y ∧ w.writes x y a

def Same (a : A) (x y u v : X) :=
  Put w a x y ∧ Put w a u v ∧ p.input a x y = p.input a u v

def Determined (f : Mark X L) :=
  ∀ a x y u v, Same w p a x y u v →
    (∀ b, p.grant a b → f x b = f u b) → f y a = f v a

noncomputable def before (f : Mark X L) (a : A) (x : X) (b : A) :=
  if p.grant a b then some (f x b) else none

def Local (f : Mark X L) :=
  ∃ emit : (a : A) → P → ((b : A) → Option (L b)) → Option (L a),
    ∀ a x y, Put w a x y → emit a (p.input a x y) (before p f a x) = some (f y a)

def Installed (L : A → Type) :=
  ∃ f : Mark X L, Frame w f ∧ Local w p f ∧ Recovers w f

theorem writer (f : Mark X L) : Local w p f ↔ Determined w p f := by
  constructor
  · rintro ⟨emit,ok⟩ a x y u v ⟨e,d,eq⟩ h
    have same : before p f a x = before p f a u := by
      funext b
      by_cases r : p.grant a b
      · simp [before,r,h b r]
      simp [before,r]
    have t := ok a x y e
    rw [eq,same,ok a u v d] at t
    exact Option.some.inj t.symm
  intro det
  let fits (a : A) (l : P) (z : (b : A) → Option (L b)) (y : X) :=
    ∃ x, Put w a x y ∧ p.input a x y = l ∧ before p f a x = z
  refine ⟨fun a l z => if h : ∃ y, fits a l z y then some (f h.choose a) else none,?_⟩
  intro a x y e
  have h : ∃ v, fits a (p.input a x y) (before p f a x) v := ⟨y,x,e,rfl,rfl⟩
  dsimp only
  rw [dite_eq_left h]
  obtain ⟨u,d,eq,same⟩ := h.choose_spec
  exact congrArg some (det a u _ x y ⟨d,e,eq⟩ fun b r => by
    simpa [before,r] using congrFun same b)

theorem test : Installed w p L ↔ ∃ f : Mark X L, Works w f ∧ Determined w p f := by
  unfold Installed Works
  apply exists_congr
  intro f
  rw [decoder,writer]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

inductive Forced : A → X → X → Prop
  | keep {a x y} : Tied w a x y → Forced a x y
  | symm {a x y} : Forced a x y → Forced a y x
  | trans {a x y z} : Forced a x y → Forced a y z → Forced a x z
  | copy {a x y u v} : Same w p a x y u v →
      (∀ b, p.grant a b → Forced b x u) → Forced a y v

theorem necessary {f : Mark X L} (hold : Frame w f) (det : Determined w p f)
    {a x y} (proof : Forced w p a x y) : f x a = f y a := by
  induction proof with
  | keep h => exact constant w hold h
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | copy e _ ih => exact det _ _ _ _ _ e ih

def label (x : X) (a : A) := Forced w p a x

theorem criterion (a : A) (x y : X) :
    label w p x a = label w p y a ↔ Forced w p a x y := by
  constructor
  · intro e
    change label w p x a y
    rw [e]
    exact .keep (.refl y)
  intro d
  funext z
  exact propext ⟨Forced.trans (Forced.symm d),Forced.trans d⟩

theorem principal :
    (∃ L, Installed w p L) ↔
      ∀ i x y, Clash w i x y → ∃ a, w.reads i a ∧ ¬ Forced w p a x y := by
  constructor
  · rintro ⟨L,ok⟩ i x y bad
    obtain ⟨f,⟨hold,sep⟩,det⟩ := (test w p).mp ok
    obtain ⟨a,r,ne⟩ := sep i x y bad
    exact ⟨a,r,mt (necessary w p hold det) ne⟩
  intro sep
  refine ⟨fun _ => X → Prop,(test _ _).mpr ⟨label w p,⟨?_,?_⟩,?_⟩⟩
  · exact fun x y h a no => (criterion w p a x y).mpr (.keep (.stay h no))
  · intro i x y e
    obtain ⟨a,r,ne⟩ := sep i x y e
    exact ⟨a,r,mt (criterion w p a x y).mp ne⟩
  exact fun a x y u v h same => (criterion w p a y v).mpr
    (.copy h fun b r => (criterion w p b x u).mp (same b r))

end Koto.CutLocal
