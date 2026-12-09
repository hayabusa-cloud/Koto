import Proof.HandlerObservation

/-! An operation with an empty answer type can be forwarded or stopped.
    Once it has appeared, another occurrence can be removed from a symbolic
    path without changing ordinary discard, even across other operations. -/
namespace Koto.OpenHandler.Discard
open SavedStack (Stack OpenFrame)

variable {Op : Type} {R : Op → Type}
local notation "Test" => List Op → Bool

private def Ignores (o : Op) (k : Test) : Prop :=
  ∀ before tail, k (before ++ o :: tail) = k (before ++ tail)

/-- Only the first occurrence can affect the test. The intervening
    operations may include arbitrary answerable requests. -/
def FirstOnly (o : Op) (k : Test) : Prop :=
  ∀ before middle tail, k (before ++ o :: (middle ++ o :: tail)) =
    k (before ++ o :: (middle ++ tail))

private theorem skip_suffix {o : Op} {k : Test} (h : Ignores o k) (q : Frames Op R X Y) :
    Ignores o (fun u => test q (fun v => k (u ++ v))) := by
  intro pre tail
  apply congrArg (test q)
  funext v
  simpa only [List.append_assoc,List.cons_append] using h pre (tail ++ v)

private theorem first_suffix {o : Op} {k : Test} (h : FirstOnly o k) (q : Frames Op R X Y) :
    FirstOnly o (fun u => test q (fun v => k (u ++ v))) := by
  intro pre mid tail
  apply congrArg (test q)
  funext v
  simpa only [List.append_assoc,List.cons_append] using h pre mid (tail ++ v)

private theorem forwarded {o : Op} (deep : Bool) (h : Handler Op R X Y Z)
    (pass : h.clause o = none) (k : Test) (skip : Ignores o k) :
    Ignores o (fun w => handleWord deep h w k) := by
  intro pre tail
  induction pre generalizing k with
  | nil =>
    simp only [List.nil_append,handleWord,pass]
    exact congrArg (handleWord deep h tail) (funext (skip []))
  | cons a pre ih =>
    cases hit : h.clause a with
    | none =>
      simp only [List.cons_append,handleWord,hit]
      exact ih _ (fun p t => skip (a::p) t)
    | some choice =>
      cases choice with
      | stop _ =>
        cases deep <;> simp [handleWord,hit,ih (fun _ => true) (fun _ _ => rfl)]
      | resume _ after =>
        cases deep <;> simp only [List.cons_append,handleWord,hit,Bool.false_eq_true,↓reduceIte]
        · exact skip_suffix skip after pre tail
        · exact ih _ (skip_suffix skip after)

private theorem reject_word (deep : Bool) (h : Handler Op R X Y Z) (w : List Op) :
    handleWord deep h w (fun _ => false) = false := by
  induction w with
  | nil => exact test_false _
  | cons a w ih =>
    cases hit : h.clause a with
    | none => simpa [handleWord,hit] using ih
    | some choice => cases choice <;> cases deep <;> simp [handleWord,hit,test_false,ih]

/-- A deep stop inspects its saved suffix for compulsory work. Additional
    stops on the same label do not add any such work. -/
private theorem deep_stopped {o : Op} (h : Handler Op R X Y Z)
    (hit : h.clause o = some (.stop v)) (pre tail : List Op) (b : Bool) :
    handleWord true h (pre ++ o::tail) (fun _ => b) =
    handleWord true h (pre ++ tail) (fun _ => b) := by
  induction pre generalizing b with
  | nil => cases b <;> simp [handleWord,hit,reject_word]
  | cons a pre ih =>
    cases choice : h.clause a with
    | none => simpa [handleWord,choice] using ih b
    | some c =>
      cases c with
      | stop _ => simp [handleWord,choice,ih]
      | resume _ after =>
        simpa only [List.cons_append,handleWord,choice,ite_true] using
          ih (test after (fun _ => b))

private theorem handler_first {o : Op} (empty : R o → False) (deep : Bool)
    (h : Handler Op R X Y Z) (k : Test) (first : FirstOnly o k) :
    FirstOnly o (fun w => handleWord deep h w k) := by
  intro pre mid tail
  induction pre generalizing k with
  | nil =>
    cases hit : h.clause o with
    | none =>
      simp only [List.nil_append,handleWord,hit]
      exact forwarded deep h hit (fun w => k (o::w)) (first []) mid tail
    | some c =>
      cases c with
      | resume a _ => exact (empty a).elim
      | stop _ => cases deep <;> simp [handleWord,hit,deep_stopped h hit]
  | cons a pre ih =>
    cases hit : h.clause a with
    | none =>
      simp only [List.cons_append,handleWord,hit]
      exact ih _ (fun p m t => first (a::p) m t)
    | some c =>
      cases c with
      | stop _ => cases deep <;> simp [handleWord,hit,ih (fun _ => true) (fun _ _ _ => rfl)]
      | resume _ after =>
        cases deep <;> simp only [List.cons_append,handleWord,hit,Bool.false_eq_true,↓reduceIte]
        · exact first_suffix first after pre mid tail
        · exact ih _ (first_suffix first after)

theorem stack_first {o : Op} (empty : R o → False) (s : Stack (OpenFrame Op R) X Y)
    {k : Test} (first : FirstOnly o k) : FirstOnly o (pull s k) := by
  induction s with
  | done => exact first
  | push f rest ih =>
    cases f with
    | bind q => exact first_suffix ih q
    | delimiter m h => exact handler_first empty _ h _ ih

end Koto.OpenHandler.Discard
