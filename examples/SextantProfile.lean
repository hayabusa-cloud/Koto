import SextantSignal

namespace Koto.Sextant
open Sounding

variable {A B S Q R M N I : Type} {n : Nat}

abbrev Profile (I Q R : Type) (n : Nat) := I → Signal Q R n

def Live (c : Profile I Q R n) := ∃ i, Active (c i)

/-- Sites see a common local report. Only the decoder can specialize
to a public client. The question itself is absent from its input. -/
noncomputable def strategy (p : S → Q × M) (c : M → Profile I Q R n) :
    S × I → Code Q R :=
  fun z => issue (p z.1).1 (c (p z.1).2 z.2)

noncomputable def compile (I R : Type) (n : Nat) (P : A → S → Q × M) :
    A × (M → Profile I Q R n) → S × I → Code Q R :=
  fun v => strategy (P v.1) v.2

def Match (p : S → Q × M) (q : S → Q × N) (c : M → Profile I Q R n) :=
  (∀ s, Live (c (p s).2) → (p s).1 = (q s).1) ∧
    ∀ s t, (q s).2 = (q t).2 → c (p s).2 = c (p t).2

theorem factorThrough {X Y : Type} (f : S → X) (g : S → Y) (defaultY : Y)
    (h : ∀ s t, f s = f t → g s = g t) : ∃ d : X → Y, ∀ s, g s = d (f s) := by
  classical
  refine ⟨fun x => if k : ∃ s, f s = x then g (Classical.choose k) else defaultY,?_⟩
  intro s
  have k : ∃ t, f t = f s := ⟨s,rfl⟩
  simp only [dite_eq_left k]
  exact h _ _ (Classical.choose_spec k).symm

theorem matchIff {p : S → Q × M} {q : S → Q × N} {c : M → Profile I Q R n} :
    (∃ d : N → Profile I Q R n, ∀ z, Same (strategy p c z) (strategy q d z)) ↔
      Match p q c := by
  constructor
  · rintro ⟨d,h⟩
    have e (s : S) : c (p s).2 = d (q s).2 :=
      funext fun i => diagonal (h (s,i))
    refine ⟨?_,fun s t k => (e s).trans ((congrArg d k).trans (e t).symm)⟩
    rintro s ⟨i,a⟩
    exact forced (h (s,i)) a
  rintro ⟨l,k⟩
  obtain ⟨d,e⟩ := factorThrough (fun s => (q s).2) (fun s => c (p s).2)
    (fun _ _ => constant false) k
  refine ⟨d,?_⟩
  rintro ⟨s,i⟩
  exact sameIssue.mpr ⟨congrFun (e s) i,fun a => l s ⟨i,a⟩⟩

theorem fixed {P : A → S → Q × M} {D : B → S → Q × N} :
    Includes (compile I R n P) (compile I R n D) ↔
      ∀ a (c : M → Profile I Q R n), ∃ b, Match (P a) (D b) c := by
  rw [uniform]
  constructor
  · intro h a c
    obtain ⟨⟨b,d⟩,k⟩ := h (a,c)
    exact ⟨b,matchIff.mp ⟨d,k⟩⟩
  rintro h ⟨a,c⟩
  obtain ⟨b,k⟩ := h a c
  obtain ⟨d,e⟩ := matchIff.mpr k
  exact ⟨(b,d),e⟩

end Koto.Sextant
