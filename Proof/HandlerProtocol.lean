import Proof.SavedStack

/-! Moving fixed clause work past a session tail. Protocol states may
recur. Only successful, peer-visible actions enter the word. -/
namespace Koto.HandlerProtocol
open SavedStack (Stack Frame)
open EffectHandler (Tree)

/-- The remaining prefix after crossing a tail. At a matching letter the
head of the prefix becomes its last letter. -/
def pass [DecidableEq α] : List α → List α → Option (List α)
  | pre, [] => some pre
  | [], _ :: _ => some []
  | a :: as, b :: bs => if a = b then pass (as ++ [a]) bs else none

@[simp] theorem pass_empty [DecidableEq α] (w : List α) : pass [] w = some [] := by
  cases w <;> rfl

theorem pass_exact [DecidableEq α] (pre w post extra : List α) :
    (pass pre w).map (· ++ post) = some extra ↔ pre ++ w ++ post = w ++ extra := by
  induction w generalizing pre with
  | nil => simp [pass]
  | cons b bs ih =>
    cases pre with
    | nil => simp [pass]
    | cons a as =>
      by_cases eq : a = b
      · subst b
        simpa [pass, List.append_assoc] using ih (as ++ [a])
      · simp [pass, eq]

theorem pass_append [DecidableEq α] (pre u v : List α) :
    pass pre (u ++ v) = (pass pre u).bind (fun r => pass r v) := by
  induction u generalizing pre with
  | nil => simp [pass]
  | cons a as ih =>
    cases pre with
    | nil => simp
    | cons b bs => by_cases eq : b = a <;> simp [pass, eq, ih]

def walk (step : S → α → Option S) (s : S) : List α → Option S
  | [] => some s
  | a :: w => (step s a).bind fun t => walk step t w

theorem walk_append (step : S → α → Option S) (s : S) (u v : List α) :
    walk step s (u ++ v) = (walk step s u).bind (fun t => walk step t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a as ih => cases h : step s a <;> simp [walk, h, ih]

/-- Every legal finite path from this state admits a suffix. -/
def Fits [DecidableEq α] (step : S → α → Option S) (s : S) (pre : List α) :=
  ∀ w t, walk step s w = some t → ∃ r, pass pre w = some r

theorem fits_step [DecidableEq α] (step : S → α → Option S) (s : S) (pre : List α) :
    Fits step s pre ↔ ∀ a t, step s a = some t →
      ∃ r, pass pre [a] = some r ∧ Fits step t r := by
  constructor
  · intro fits a t next
    obtain ⟨r, moved⟩ := fits [a] t (by simp [walk, next])
    refine ⟨r, moved, ?_⟩
    intro w u legal
    have path : walk step s ([a] ++ w) = some u := by simpa [walk, next] using legal
    obtain ⟨rest, ok⟩ := fits _ _ path
    exact ⟨rest, by simpa only [pass_append, moved, Option.bind_some] using ok⟩
  · intro each w u legal
    cases w with
    | nil => exact ⟨pre, rfl⟩
    | cons a w =>
      cases next : step s a with
      | none => simp [walk, next] at legal
      | some t =>
        obtain ⟨r, moved, fits⟩ := each a t next
        obtain ⟨rest, ok⟩ := fits w u (by simpa [walk, next] using legal)
        refine ⟨rest, ?_⟩
        change pass pre ([a] ++ w) = some rest
        rw [pass_append pre [a] w, moved]
        exact ok

/-- External wire operations are interpreted only by the protocol below.
The local handler matches one Unit question and forwards the other. -/
inductive Request (α : Type) where | wire (label : α) | question | pause
abbrev Program (α X : Type) := Tree (Request α) (fun _ => Unit) X

def emit (word : List α) (p : Program α X) : Program α X :=
  match word with
  | [] => p
  | a :: w => .ask (.wire a) fun _ => emit w p

private theorem emit_append (a b : List α) (p : Program α X) :
    emit (a ++ b) p = emit a (emit b p) := by
  induction a with
  | nil => rfl
  | cons h t ih => exact congrArg (fun z => Tree.ask (.wire h) (fun _ => z)) ih

private theorem emit_bind (a : List α) (p : Program α X) (k : X → Program α Y) :
    (emit a p).bind k = emit a (p.bind k) := by
  induction a with
  | nil => rfl
  | cons h t ih => exact congrArg (fun z => Tree.ask (.wire h) (fun _ => z)) ih

def around (pre post : List α) : EffectHandler.Handler (Request α) (fun _ => Unit) Unit Unit Unit where
  onReturn := Tree.ret
  clause
    | .question => some (emit pre (.ret (.resume () fun _ => emit post (.ret ()))))
    | .wire _ | .pause => none

abbrev Frames (α : Type) := Stack (Frame (Request α) (fun _ => Unit))

def cut (pre w post : List α) : Frames α Unit Unit :=
  .push (.bind fun _ => .ask .question fun _ => emit w (.ret ()))
    (.push (.delimiter .shallow (around pre post)) .done)

def run (s : Frames α X Y) (p : Program α X) : Program α Y :=
  s.interpret (V := Program α) Frame.run p

theorem run_cut (pre w post : List α) :
    run (cut pre w post) (.ret ()) = emit (pre ++ w ++ post) (.ret ()) := by
  simp only [run, SavedStack.run_plug, cut, Stack.interpret, Frame.plug, Tree.bind,
    EffectHandler.handle, around, emit_append]
  change (emit pre (.ret (.resume () (fun _ => emit post (.ret ())) :
    EffectHandler.Use (Request α) (fun _ => Unit) Unit Unit Unit))).bind _ = _
  rw [emit_bind]
  change emit pre ((emit w (.ret ())).bind (fun _ => emit post (.ret ()))) = _
  rw [emit_bind]
  rfl

theorem forwarded_cut (pre w post : List α) :
    run (cut pre w post) (.ask .pause fun _ => .ret ()) =
      .ask .pause (fun _ => emit (pre ++ w ++ post) (.ret ())) := by
  rw [← run_cut]
  rfl

/-- Read each wire request at its actual protocol state. The external
driver answers forwarded local questions with Unit. -/
def observe (step : S → α → Option S) (p : Program α X) (s : S) : Option (List α × S × X) :=
  match p with
  | .ret x => some ([], s, x)
  | .ask (.wire a) k => do
    let t ← step s a
    let (rest, u, x) ← observe step (k ()) t
    return (a :: rest, u, x)
  | .ask .question k | .ask .pause k => observe step (k ()) s
  | .recv _ | .act .. => none

theorem observe_emit (step : S → α → Option S) (w : List α) (x : X) (s : S) :
    observe step (emit w (.ret x)) s = (walk step s w).map (fun u => (w, u, x)) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases next : step s a with
    | none => simp [emit, observe, walk, next]
    | some t => cases rest : walk step t w <;> simp [emit, observe, walk, next, ih, rest]

/-- At a one-shot resume, the prefix must revisit the captured state.
The test computes exactly the suffixes that reproduce both the peer word
and the final state from the original tail's actual exit. -/
theorem suffix_at_cut [DecidableEq α] (step : S → α → Option S) (pre w post extra : List α)
    (loop : walk step s pre = some s) (tail : walk step s w = some t)
    (after : walk step t post = some u) :
    (pass pre w).map (· ++ post) = some extra ↔
      observe step (run (cut pre w post) (.ask .pause fun _ => .ret ())) s =
        some (w ++ extra, u, ()) ∧ walk step t extra = some u := by
  have full : walk step s (pre ++ w ++ post) = some u := by simp [walk_append, loop, tail, after]
  rw [pass_exact, forwarded_cut]
  simp only [observe, observe_emit, full, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    and_true]
  constructor
  · intro eq
    refine ⟨eq, ?_⟩
    rw [eq, walk_append, tail] at full
    exact full
  · exact And.left

inductive Tag where | left | right | close
  deriving DecidableEq, Repr
inductive Node where | root | inner | ending | closed
  deriving DecidableEq, Repr

/-- μX.(end ⊕ (X ⊕ X)) and the matching offers at its peer. -/
def advance : Node → Tag → Option Node
  | .root, .left => some .ending
  | .root, .right => some .inner
  | .inner, .left | .inner, .right => some .root
  | .ending, .close => some .closed
  | _, _ => none

theorem closing_order :
    let pre := [Tag.right, .left]
    let w := [Tag.right, .right]
    let exitFrame : Frames Tag Unit Unit :=
      .push (.bind fun _ => emit [.left, .close] (.ret ())) .done
    let stack := (cut pre w []).append exitFrame
    walk advance .root pre = some .root ∧ walk advance .root w = some .root ∧
      observe advance (run stack (.ask .pause fun _ => .ret ())) .root =
        some ([.right, .left, .right, .right, .left, .close], .closed, ()) ∧
      pass pre w = none := by decide

end Koto.HandlerProtocol
