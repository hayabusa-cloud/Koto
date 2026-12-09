import Proof.HandlerContraction

/-! Separating stacks for ordinary discard. A fresh operation lets the
    test tell a whole source word from a proper prefix of another word. -/
namespace Koto.OpenHandler.Discard
open SavedStack (Stack OpenFrame)
variable {Op : Type} {R : Op → Type}
local notation "F" => Frames Op R

def Reply (R : Op → Type) : Option Op → Type
  | .some o => R o
  | .none => Unit

/-- Weaken the original effect row with an answerable end marker. -/
def mark : F E X → Frames (Option Op) (Reply R) E X
  | .ret v => .ret v
  | .act a t => .act a (mark t)
  | .recv t => .recv (mark t)
  | .ask o t => .ask (some o) (mark t)
  | .branch b p q => .branch b (mark p) (mark q)
  | .guard ok t => .guard ok (mark t)

theorem test_mark (p : F E X) (accept : List (Option Op) → Bool) :
    test (mark p) accept = test p (fun w => accept (w.map some)) := by
  induction p generalizing accept <;> simp_all [mark, test]
  case ask o t ih => exact ih _

abbrev TestStack (R : Op → Type) := Stack (OpenFrame (Option Op) (Reply R))
private abbrev Stage (R : Op → Type) := Handler (Option Op) (Reply R) Unit Unit Unit

def letter [DecidableEq Op] (o : Op) (answer : R o) : Stage R where
  onReturn := .ret id
  clause
    | none => some (.stop ())
    | some a => if eq : o = a then some (.resume (eq ▸ answer) (.ret id)) else some (.stop ())

def endMarker : Stage R where
  onReturn := .ret id
  clause
    | none => some (.resume () (.act (fun _ => .close) (.ret id)))
    | some _ => some (.stop ())

private def letters [DecidableEq Op] : List (Sigma R) → TestStack R Unit Unit
  | [] => .push (.delimiter .shallow endMarker) .done
  | ⟨o,r⟩::w => .push (.delimiter .shallow (letter o r)) (letters w)

/-- Append a fresh end marker; consume matching letters with actual one-shot
    clauses. A mismatch returns immediately. A matching end retains a close. -/
def probeReplies [DecidableEq Op] (w : List (Sigma R)) : TestStack R X Unit :=
  .push (.bind (.ask none (.ret fun _ => ()))) (letters w)

def probe [DecidableEq Op] (answer : ∀ o, R o) (w : List Op) : TestStack R X Unit :=
  probeReplies (w.map fun o => ⟨o,answer o⟩)

private theorem letters_empty [DecidableEq Op] (w : List (Sigma R)) :
    pull (letters w) (fun _ => true) [] = true := by
  induction w <;> simp_all [letters, pull, handleWord, letter, endMarker, test]

private theorem letters_word [DecidableEq Op] (w : List (Sigma R)) (u : List Op) :
    pull (letters w) (fun _ => true) (u.map some ++ [none]) = decide (u ≠ w.map Sigma.fst) := by
  induction w generalizing u with
  | nil =>
    cases u <;> simp [letters, pull, handleWord, endMarker, test, reinstalls]
  | cons a w ih =>
    obtain ⟨a,r⟩ := a
    cases u with
    | nil => simp [letters, pull, handleWord, letter, reinstalls, letters_empty]
    | cons b u =>
      by_cases eq : a = b
      · subst b
        simp [letters, pull, handleWord, letter, test, reinstalls, ih]
      · simp [letters, pull, handleWord, letter, reinstalls, eq, Ne.symm eq, letters_empty]

/-- The observer needs replies only for the word it recognizes. The rest
    of the effect row can include requests with an empty answer type. -/
theorem pull_probeReplies [DecidableEq Op] (w : List (Sigma R)) (u : List Op) :
    pull (probeReplies (X := X) w) (fun _ => true) (u.map some) = decide (u ≠ w.map Sigma.fst) :=
  letters_word w u

theorem probe_exact [DecidableEq Op] (answer : ∀ o, R o) (w : List Op) (p : F E X) :
    quiet (SavedStack.plug (probe answer w) (mark p)) = test p (fun u => decide (u ≠ w)) := by
  rw [discard_plug, test_mark]
  apply congrArg (test p)
  funext u
  simp [probe,pull_probeReplies,List.map_map,Function.comp_def]

theorem probe_allows [DecidableEq Op] (answer : ∀ o, R o) (w : List Op) (p : F E X)
    (ready : quiet p = true) :
    quiet (SavedStack.plug (probe answer w) (mark p)) = true ↔ w ∉ words p := by
  rw [probe_exact, test_words, ready]
  simp only [Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h hw => h w hw rfl, fun h u hu eq => h (eq ▸ hu)⟩

/-- The observer independently installs any well-typed stack of bindings
    and handlers in the extended row, then tries ordinary discard. -/
def Clients (p : F E X) (q : F D X) : Prop :=
  ∀ {Y} (s : TestStack R X Y), quiet (SavedStack.plug s (mark p)) = quiet (SavedStack.plug s (mark q))

theorem sufficient {p : F E X} {q : F D X} (h : Same p q) : Clients p q := by
  intro Y s
  rw [discard_plug, discard_plug, test_mark, test_mark]
  exact h.tests _

theorem clients_iff [DecidableEq Op] (answer : ∀ o, R o) (p : F E X) (q : F D X) :
    Clients p q ↔ Same p q := by
  refine ⟨fun allTests => ?_, sufficient⟩
  have base := allTests (.done : TestStack R X X)
  change quiet (mark p) = quiet (mark q) at base
  simp only [← test_true, test_mark] at base
  have ready : quiet p = quiet q := by simpa only [test_true] using base
  refine ⟨ready,fun hp w => ?_⟩
  have compare := allTests (probe answer w)
  have absent : w ∉ words p ↔ w ∉ words q := by
    rw [← probe_allows answer _ p hp, ← probe_allows answer _ q (ready ▸ hp), compare]
  exact ⟨fun hp => Classical.byContradiction (fun hq => absent.mpr hq hp),
    fun hq => Classical.byContradiction (fun hp => absent.mp hp hq)⟩

/-- Visible requests in a word, followed by a fixed computation. -/
def requests (w : List Op) (tail : EffectHandler.Tree Op R X) : EffectHandler.Tree Op R X :=
  match w with
  | [] => tail
  | o::us => .ask o fun _ => requests us tail

private theorem requests_bind (w : List Op) (tail : EffectHandler.Tree Op R X)
    (k : X → EffectHandler.Tree Op R Y) :
    (requests w tail).bind k = requests w (tail.bind k) := by
  induction w <;> simp_all [requests, EffectHandler.Tree.bind]

private abbrev evalStack (s : TestStack R X Y) (t : EffectHandler.Tree (Option Op) (Reply R) X) :=
  (s.map OpenFrame.lower).interpret (V := EffectHandler.Tree (Option Op) (Reply R)) SavedStack.Frame.plug t

private theorem forwardReturn [DecidableEq Op] (w : List (Sigma R)) :
    evalStack (letters w) (.ret ()) = .ret () := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem evalLetters [DecidableEq Op] (w : List (Sigma R)) (u : List Op) :
    evalStack (letters w) (requests (u.map some) (.ask none (fun _ => .ret ()))) =
      if u = w.map Sigma.fst then .act .close (.ret ()) else .ret () := by
  induction w generalizing u with
  | nil =>
    cases u <;> rfl
  | cons a w ih =>
    obtain ⟨a,r⟩ := a
    cases u with
    | nil => exact forwardReturn w
    | cons b u =>
      by_cases same : a = b
      · subst b
        simp only [List.map_cons,List.cons.injEq, true_and, eq_self]
        change evalStack (letters w) ((EffectHandler.handle .shallow (letter a r).tree
          (.ask (some a) fun _ => requests (u.map some) (.ask none fun _ => .ret ()))).code) = _
        have step : (EffectHandler.handle .shallow (letter a r).tree
            (.ask (some a) fun _ => requests (u.map some) (.ask none fun _ => .ret ()))).code =
            (requests (u.map some) (.ask none fun _ => .ret ())).bind
              (fun v => EffectHandler.Tree.ret (Op := Option Op) (Answer := Reply R) v) := by
          simp only [EffectHandler.handle, Handler.tree, letter, dite_true, eq_self, Option.map_some]
          rfl
        rw [step, requests_bind]
        exact ih u
      · simp only [List.map_cons,List.cons.injEq, Ne.symm same, false_and, ↓reduceIte]
        change evalStack (letters w) ((EffectHandler.handle .shallow (letter a r).tree
          (.ask (some b) fun _ => requests (u.map some) (.ask none fun _ => .ret ()))).code) = _
        have step : (EffectHandler.handle .shallow (letter a r).tree
            (.ask (some b) fun _ => requests (u.map some) (.ask none fun _ => .ret ()))).code =
            EffectHandler.Tree.ret () := by
          simp only [EffectHandler.handle, Handler.tree, letter, same, dite_false, Option.map_some]
          rfl
        rw [step]
        exact forwardReturn w

/-- On an actual run, the distinguishing client performs the close exactly
    on a matching word. Its separate discard check covers every symbolic word. -/
theorem probeReplies_execution [DecidableEq Op] (w : List (Sigma R)) (u : List Op)
    (p : Frames (Option Op) (Reply R) E X) (env : E) (x : X)
    (run : erase p env = requests (u.map some) (.ret x)) :
    erase (SavedStack.plug (probeReplies w) p) env =
      if u = w.map Sigma.fst then .act .close (.ret ()) else .ret () := by
  rw [SavedStack.erase_plug, SavedStack.run_plug, run]
  change evalStack (letters w) ((requests (u.map some) (.ret x)).bind _) = _
  rw [requests_bind]
  exact evalLetters w u

theorem probe_execution [DecidableEq Op] (answer : ∀ o, R o) (w u : List Op)
    (p : Frames (Option Op) (Reply R) E X) (env : E) (x : X)
    (run : erase p env = requests (u.map some) (.ret x)) :
    erase (SavedStack.plug (probe answer w) p) env =
      if u = w then .act .close (.ret ()) else .ret () := by
  simpa [probe,List.map_map,Function.comp_def] using
    probeReplies_execution (w.map fun o => ⟨o,answer o⟩) u p env x run

/-- Some distinct word sets are interchangeable in an effect row containing
    an empty answer type, even with the fresh test marker available. -/
theorem empty_repeat (o : Op) (empty : R o → False) (x : X) :
    let one : F Unit X := .ask o (.ret fun _ => x)
    let two : F Unit X := .ask o (.ask o (.ret fun _ => x))
    Clients two one ∧ ¬ Same two one := by
  dsimp only
  constructor
  · intro Y s
    rw [discard_plug, discard_plug, test_mark, test_mark]
    exact stack_first (o := some o) (R := Reply R) empty s (k := fun _ => true)
      (fun _ _ _ => rfl) [] [] []
  · intro eq
    have bad := (eq.2 rfl [o,o]).mp (by simp [words])
    simp [words] at bad

end Koto.OpenHandler.Discard
