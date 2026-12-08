import Proof.Audit

/-! A pending exception in the finite open-frame model. The choice of a
    public exit label is independent of the permission to take that exit. -/
namespace Koto.Examples.Pending

open OpenHandler (Frames erase quiet)
open EffectHandler (Tree)

inductive Use (Answer Disposition : Type) where
  | resume (answer : Answer)
  | discard
  | abort (disposition : Disposition)

variable {Op : Type} {R : Op → Type} {E A X V D : Type}

/-- Observe one use of a fresh suspension under a fixed environment.
    A resume exposes the selected continuation. Each permitted disposal
    consumes the suspension without producing another frontier. -/
def observe (p : Frames Op R (E × A) X) (env : E)
    (permit : D → Prop) (view : Tree Op R X → V) :
    Use A D → Option V → Prop
  | .resume a, result => result = some (view (erase p (env,a)))
  | .discard, result => quiet p = true ∧ result = none
  | .abort d, result => permit d ∧ result = none

theorem observations_iff (p q : Frames Op R (E × A) X) (env : E)
    (left right : D → Prop) (view : Tree Op R X → V) :
    (∀ u result, observe p env left view u result ↔ observe q env right view u result) ↔
      (∀ a, view (erase p (env,a)) = view (erase q (env,a))) ∧
      quiet p = quiet q ∧ (∀ d, left d ↔ right d) := by
  constructor
  · intro h
    refine ⟨fun a => Option.some.inj ((h (.resume a) _).mp rfl), ?_, ?_⟩
    · have same := h .discard none
      cases hp : quiet p <;> cases hq : quiet q <;> simp_all [observe]
    · intro d
      simpa [observe] using h (.abort d) none
  · rintro ⟨resume,discard,abort⟩ u result
    cases u <;> simp [observe,resume,discard,abort]

/-- The local exception has one parameter and no possible answer.
    Its caller may have already arranged to close the session after it. -/
def tail (close : Bool) : Frames Unit (fun _ => Empty) (Unit × Empty) Unit :=
  let done := Frames.ret (fun _ => ())
  if close then .act (fun _ => .close) done else done

def request (close : Bool) : Frames Unit (fun _ => Empty) Unit Unit :=
  .ask () (tail close)

private def denied (_ : Unit) := False
private def label (_ : Tree Unit (fun _ => Empty) Unit) := ()

/-- The event and its continuation as a function on actual answers coincide.
    The runner still has different open code to account for at disposal. -/
theorem same_request : erase (request true) () = erase (request false) () := by
  apply congrArg (Tree.ask ())
  exact funext (fun (a : Empty) => a.elim)

theorem saved_close : Sequence.Action.Valid .close ⟨[],some .end⟩ ⟨[],none⟩ :=
  .close

theorem old_exit_impossible :
    ¬ (Nonempty Empty ∨ ∃ d, denied d) := by
  intro possible
  rcases possible with answers | exits
  · exact answers.elim (fun a => a.elim)
  · obtain ⟨_,h⟩ := exits
    exact h

theorem no_exit (u : Use Empty Unit) (result : Option Unit) :
    ¬ observe (tail true) () denied label u result := by
  cases u with
  | resume a => exact a.elim
  | discard => simp [observe,tail,quiet]
  | abort d => simp [observe,denied]

theorem disposal_observable :
    observe (tail false) () denied label .discard none ∧
    ¬ observe (tail true) () denied label .discard none :=
  ⟨⟨rfl,rfl⟩,no_exit .discard none⟩

/-- A named disposition is a separate input of the allowed exit. -/
theorem named_exit (permit : D → Prop) (d : D) :
    observe (tail true) () permit label (.abort d) none ↔ permit d := by
  simp [observe]

/-- The event is already visible even when the runner admits no exit. -/
theorem pending_without_exit :
    (∃ k, erase (request true) () = Tree.ask () k) ∧
    (∀ u result, ¬ observe (tail true) () denied label u result) :=
  ⟨⟨_,rfl⟩,no_exit⟩

private def booleanTail (echo : Bool) : Frames Unit (fun _ => Empty) (Unit × Bool) Bool :=
  .ret fun (_,b) => echo && b

private def returned : Tree Unit (fun _ => Empty) Bool → Bool
  | .ret b => b
  | _ => false

/-- Sharing one possible resume does not settle the choice of answer. -/
theorem choice_of_answer :
    observe (booleanTail true) () denied returned (.resume false) (some false) ∧
    observe (booleanTail false) () denied returned (.resume false) (some false) ∧
    observe (booleanTail true) () denied returned (.resume true) (some true) ∧
    ¬ observe (booleanTail false) () denied returned (.resume true) (some true) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change some true ≠ some false
  decide

#koto_audit observations_iff
#koto_audit same_request
#koto_audit saved_close
#koto_audit old_exit_impossible
#koto_audit no_exit
#koto_audit disposal_observable
#koto_audit named_exit
#koto_audit pending_without_exit
#koto_audit choice_of_answer

end Koto.Examples.Pending
