import Proof.SavedStack

/-! Ordinary discard of a pending open computation after another stack is
    installed. A word records the operations on one symbolic path to return.
    A branch contributes both paths, even at a known value environment. -/
namespace Koto.OpenHandler.Discard
open EffectHandler (Mode)
open SavedStack (Stack OpenFrame)

variable {Op : Type} {R : Op → Type}
local notation "F" => Frames Op R
local notation "Test" => List Op → Bool

/-- Check every symbolic path and the intrinsic disposition of its frames. -/
def test (p : F E X) (accept : Test) : Bool :=
  match p with
  | .ret _ => accept []
  | .act .. | .recv _ => false
  | .ask o t => test t (fun w => accept (o :: w))
  | .branch _ yes no => test yes accept && test no accept
  | .guard b t => b && test t accept

theorem test_true (p : F E X) : test p (fun _ => true) = quiet p := by
  induction p <;> simp_all [test, quiet]

theorem test_false (p : F E X) : test p (fun _ => false) = false := by
  induction p <;> simp_all [test]

private theorem test_and_const (p : F E X) (accept : Test) (b : Bool) :
    test p (fun w => accept w && b) = (test p accept && b) := by
  cases b <;> simp [test_false]

private theorem test_const (p : F E X) (b : Bool) :
    test p (fun _ => b) = (quiet p && b) := by
  cases b <;> simp [test_false, test_true]

theorem test_rename (p : F E X) (f : D → E) (accept : Test) :
    test (rename f p) accept = test p accept := by
  induction p generalizing D accept <;> simp_all [rename, test]

theorem test_seq (p : F E X) (q : F X Y) (accept : Test) :
    test (seq p q) accept = test p (fun u => test q (fun v => accept (u ++ v))) := by
  induction p generalizing accept <;> simp_all [seq, test, test_rename]

def reinstalls : Mode X Y Z → Bool
  | .deep => true
  | .shallow => false

/-- Run one delimiter on a symbolic word. A stop still accounts for its
    saved tail. Frames following a resume execute outside this delimiter. -/
def handleWord (deep : Bool) (h : Handler Op R X Y Z) : List Op → Test → Bool
  | [], accept => test h.onReturn accept
  | o::w, accept =>
    let saved := fun t => if deep then handleWord deep h w t else t w
    match h.clause o with
    | none => handleWord deep h w (fun u => accept (o::u))
    | some (.stop _) => saved (fun _ => true) && accept []
    | some (.resume _ after) => saved (fun u => test after (fun v => accept (u ++ v)))

theorem test_handle (m : Mode X Y Z) (h : Handler Op R X Y Z) (p : F E X) (accept : Test) :
    test (handle m h p) accept = test p (fun w => handleWord (reinstalls m) h w accept) := by
  induction p generalizing accept with
  | ret => simp [handle, test, handleWord, test_rename]
  | act | recv => rfl
  | guard | branch => simp_all [handle, test]
  | ask o t ih =>
    cases hit : h.clause o with
    | none => simp [handle, hit, test, handleWord, ih]
    | some choice =>
      cases m with
      | deep =>
        cases choice with
        | stop v =>
          simp only [handle, hit, dispatch, test, handleWord, reinstalls, ite_true, test_and_const]
          exact congrArg (· && accept []) ((test_true _).symm.trans (ih .deep h _))
        | resume a after =>
          simp only [handle, hit, dispatch, test, handleWord, reinstalls, ite_true, test_seq, test_rename]
          exact ih .deep h _
      | shallow =>
        cases choice with
        | stop v => simp [handle, hit, dispatch, test, handleWord, reinstalls, test_const]; rfl
        | resume a after =>
          simp only [handle, hit, dispatch, test, handleWord, reinstalls, test_seq, test_rename]
          rfl

/-- Pull a test at the outside of a typed stack back to its input. -/
def pull : Stack (OpenFrame Op R) X Y → Test → Test
  | .done, accept => accept
  | .push (.bind q) rest, accept => fun u => test q (fun v => pull rest accept (u ++ v))
  | .push (.delimiter m h) rest, accept => fun u => handleWord (reinstalls m) h u (pull rest accept)

theorem test_plug (stack : Stack (OpenFrame Op R) X Y) (p : F E X) (accept : Test) :
    test (SavedStack.plug stack p) accept = test p (pull stack accept) := by
  induction stack with
  | done => rfl
  | push f rest ih =>
    change test (SavedStack.plug rest (f.plug p)) accept = _
    rw [ih]
    cases f with
    | bind q => exact test_seq p q _
    | delimiter m h => exact test_handle m h p _

/-- A changed stack can decide an ordinary discard from the symbolic paths
    of the old frames, even when one of their operations has no answer. -/
theorem discard_plug (stack : Stack (OpenFrame Op R) X Y) (p : F E X) :
    quiet (SavedStack.plug stack p) = test p (pull stack (fun _ => true)) := by
  rw [← test_true, test_plug]

/-- Enumerate the words of a quiet computation. On a computation with a
    compulsory action the discard decision is already fixed. -/
def words : F E X → List (List Op)
  | .ret _ => [[]]
  | .act .. | .recv _ => []
  | .ask o t => (words t).map (o :: ·)
  | .branch _ yes no => words yes ++ words no
  | .guard _ t => words t

private theorem words_rename (p : Frames Op R E X) (f : D → E) : words (rename f p) = words p := by
  induction p generalizing D <;> simp_all [rename,words]

theorem words_seq (p : Frames Op R E X) (q : Frames Op R X Y) :
    words (seq p q) = (words p).flatMap (fun u => (words q).map (u ++ ·)) := by
  induction p <;> simp_all [seq,words,words_rename,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem mem_words_seq (p : Frames Op R E X) (q : Frames Op R X Y) (w : List Op) :
    w ∈ words (seq p q) ↔ ∃ u ∈ words p, ∃ v ∈ words q, u ++ v = w := by
  simp [words_seq,List.mem_flatMap,List.mem_map]

theorem test_words (p : F E X) (accept : Test) :
    test p accept = (quiet p && (words p).all accept) := by
  induction p generalizing accept <;>
    simp_all [test, quiet, words, List.all_map, Function.comp_def,
      Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-- Duplicating a whole path, or changing the order of branch alternatives,
    does not change a discard test. Order within a word is observable. -/
def Same (p : F E X) (q : F D Y) : Prop :=
  quiet p = quiet q ∧ (quiet p = true → ∀ w, w ∈ words p ↔ w ∈ words q)

theorem Same.tests {p : F E X} {q : F D Y} (h : Same p q) (accept : Test) :
    test p accept = test q accept := by
  rw [test_words, test_words, ← h.1]
  cases ok : quiet p with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    exact ⟨fun g w hw => g w ((h.2 ok w).mpr hw), fun g w hw => g w ((h.2 ok w).mp hw)⟩

end Koto.OpenHandler.Discard
