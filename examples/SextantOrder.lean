import SextantResponse

namespace Koto.Sextant
open Sounding

variable {Q R X S A B : Type}

/-- One label per hidden responder. The label is immutable, but
every question moves to a new private continuation. -/
def mirror : Game (Bool × Response Q R) Q R where
  due := Prod.fst
  step x q r y := r = x.2 [] q ∧ y = (x.1,rest x.2 q)
  total x q := ⟨_,_,rfl,rfl⟩
  keep := by rintro _ _ _ _ ⟨_,rfl⟩; rfl

theorem reflected {b : Bool} {p : Code Q R} {t : Response Q R} :
    Safe mirror p (b,t) ↔ value p t = b := by
  induction p generalizing t with
  | give d => exact eq_comm
  | ask a k ih =>
    constructor
    · intro h
      exact (ih _).mp (h _ _ ⟨rfl,rfl⟩)
    intro h
    rintro _ _ ⟨rfl,rfl⟩
    exact (ih _).mpr h

def Same (p q : Code Q R) := ∀ t, value p t = value q t

theorem fullyAbstract (p q : Code Q R) :
    (∀ (X : Type) (g : Game X Q R) (x : X), Safe g p x → Safe g q x) ↔
      Same p q := by
  constructor
  · intro h t
    exact (reflected.mp (h _ mirror (value p t,t) (reflected.mpr rfl))).symm
  intro same X g x h
  exact (resolution q).mpr fun t ok => (same t).symm.trans ((resolution p).mp h t ok)

def Handles (g : Game X Q R) (cut : S → X → Prop) (p : S → Code Q R) :=
  ∀ s x, cut s x → Safe g (p s) x

def Tests (p : S → Code Q R) (s : S) (x : Bool × Response Q R) :=
  x.1 = value (p s) x.2

theorem characteristic {p q : S → Code Q R} :
    Handles mirror (Tests p) q ↔ ∀ s, Same (p s) (q s) := by
  constructor
  · intro h s t
    exact (reflected.mp (h s (value (p s) t,t) rfl)).symm
  rintro h s ⟨b,t⟩ k
  exact reflected.mpr ((h s t).symm.trans (Eq.symm k))

/-- A menu includes all permitted local choices and all deployed
decoder choices. Universality keeps Q and R fixed on both sides. -/
def Includes (p : A → S → Code Q R) (q : B → S → Code Q R) :=
  ∀ (X : Type) (g : Game X Q R) (cut : S → X → Prop),
    (∃ a, Handles g cut (p a)) → ∃ b, Handles g cut (q b)

theorem uniform {p : A → S → Code Q R} {q : B → S → Code Q R} :
    Includes p q ↔ ∀ a, ∃ b, ∀ s, Same (p a s) (q b s) := by
  constructor
  · intro h a
    have old : Handles mirror (Tests (p a)) (p a) :=
      characteristic.mpr (fun _ _ => rfl)
    obtain ⟨b,k⟩ := h _ _ _ ⟨a,old⟩
    exact ⟨b,characteristic.mp k⟩
  rintro h X g cut ⟨a,ok⟩
  obtain ⟨b,l⟩ := h a
  exact ⟨b,fun s x e => (fullyAbstract _ _).mpr (l s) _ g x (ok s x e)⟩

theorem cascade {C : Type} {p : A → S → Code Q R} {q : B → S → Code Q R}
    {v : C → S → Code Q R} (left : Includes p q) (right : Includes q v) :
    Includes p v :=
  fun X g cut h => right X g cut (left X g cut h)

end Koto.Sextant
