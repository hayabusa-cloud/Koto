import CairnCut

namespace Koto.Cairn

variable {I W A : Type}

/-- With no auxiliary senders, a sink can test any finite set of
ports, but only at one pair of histories. -/
def plain (P : Stream I W A → Prop) : Net I Empty W Bool Bool Empty where
  level := Empty.elim
  past := Empty.elim
  before e := e.elim
  hear := Empty.elim
  sense := Empty.elim
  menu := Empty.elim
  need r := ∀ d, P d → ¬holds (same d) (ask r.ports r.x r.y)
  expose := Empty.elim

theorem plainSimple (P : Stream I W A → Prop) : Simple (plain P) :=
  ⟨fun e => e.elim,fun e => e.elim,fun e => e.elim⟩

theorem direct (P : Stream I W A → Prop) :
    (plain P).Runs = P ↔ pointwise P := by
  classical
  constructor
  · intro h
    exact h ▸ splice (plainSimple P)
  intro k
  funext a
  apply propext
  constructor
  · rintro ⟨_,_,_,r⟩
    apply k
    intro x y is
    let row := (is.filter fun i => decide (a i x = a i y))
    have covers : holds (same a) (ask row x y) :=
      asking.mpr fun i m => of_decide_eq_true (List.mem_filter.mp m).2
    apply Classical.byContradiction
    intro no
    apply r ⟨row,[],x,y⟩ _ covers (by simp [EqualOn])
    exact fun d h v => no ⟨d,h,fun i m b =>
      asking.mp v i (List.mem_filter.mpr ⟨m,decide_eq_true b⟩)⟩
  intro g
  exact ⟨fun _ => false,fun e => e.elim,fun e => e.elim,fun _ bad h _ => bad a g h⟩

end Koto.Cairn
