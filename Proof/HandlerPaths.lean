import Proof.HandlerTests

/-! Observing a symbolic operation path under a change of handlers. -/
namespace Koto.OpenHandler.Discard
open SavedStack (OpenFrame Stack)

variable {Op : Type} {R : Op → Type}
local notation "Test" => List Op → Bool

/-- An open continuation that asks the listed questions in order. -/
def path (w : List Op) (result : E → X) : Frames Op R E X :=
  match w with
  | [] => .ret result
  | a::us => .ask a (path us (result ∘ Prod.fst))

theorem test_path (w : List Op) (result : E → X) (k : Test) :
    test (path (R := R) w result) k = k w := by
  induction w generalizing E k <;> simp_all [path,test]

theorem word_path (w : List Op) (result : E → X) : words (path (R := R) w result) = [w] := by
  induction w generalizing E <;> simp_all [path,words]

theorem quiet_path (w : List Op) (result : E → X) : quiet (path (R := R) w result) = true :=
  (test_true (path w result)).symm.trans (test_path w result _)

private theorem test_mono (p : Frames Op R E X) {k l : Test} (incl : ∀ w, k w = true → l w = true)
    (safe : test p k = true) : test p l = true := by
  simp only [test_words,Bool.and_eq_true_iff,List.all_eq_true] at safe ⊢
  exact ⟨safe.1,fun w mem => incl w (safe.2 w mem)⟩

private theorem as_frames (m : EffectHandler.Mode X Y Z) (h : Handler Op R X Y Z)
    (w : List Op) (k : Test) : handleWord (reinstalls m) h w k =
    test (handle m h (path (R := R) w (id : X → X))) k := by
  rw [test_handle,test_path]

/-- A test either rejects every path starting with this operation, or
    it accepts that prefix on every suffix that already passes the test. -/
private def Stops (o : Op) (k : Test) : Prop :=
  (∀ w, k (o::w) = false) ∨ (∀ w, k w = true → k (o::w) = true)

private theorem stops_bind {o : Op} {k : Test} (stops : Stops o k) (q : Frames Op R X Y) :
    Stops o (fun u => test q (fun v => k (u ++ v))) := by
  rcases stops with reject | incl
  · left
    intro w
    simp only [List.cons_append,reject,test_false]
  · right
    intro w yes
    exact test_mono q (fun v => incl (w++v)) yes

private theorem stops_handler {o : Op} (empty : R o → False)
    (m : EffectHandler.Mode X Y Z) (h : Handler Op R X Y Z) {k : Test} (stops : Stops o k) :
    Stops o (fun w => handleWord (reinstalls m) h w k) := by
  cases hit : h.clause o with
  | none =>
    rcases stops with reject | incl
    · left
      intro w
      simp only [handleWord,hit,as_frames,reject,test_false]
    · right
      intro w yes
      simp only [handleWord,hit,as_frames] at yes ⊢
      exact test_mono _ incl yes
  | some choice =>
    cases choice with
    | resume a _ => exact (empty a).elim
    | stop _ =>
      cases ok : k [] with
      | false =>
        left
        intro w
        simp [handleWord,hit,ok]
      | true =>
        right
        intro w yes
        cases m with
        | shallow => simp [handleWord,hit,reinstalls,ok]
        | deep =>
          simp only [handleWord,hit,reinstalls,ite_true,ok,Bool.and_true]
          have safe := (as_frames .deep h w k).symm.trans yes
          exact (as_frames .deep h w (fun _ => true)).trans (test_mono _ (fun _ _ => rfl) safe)

private theorem stops_stack {o : Op} (empty : R o → False) (s : Stack (OpenFrame Op R) X Y)
    {k : Test} (stops : Stops o k) : Stops o (pull s k) := by
  induction s with
  | done => exact stops
  | push f rest ih =>
    cases f with
    | bind q => exact stops_bind ih q
    | delimiter m h => exact stops_handler empty m h ih

/-- If one branch already starts with an unanswerable operation and a
    second branch is safe, placing that operation before the second branch
    cannot introduce a new observable refusal. -/
theorem mix_paths {o : Op} (empty : R o → False) (s : Stack (OpenFrame Op R) X Y)
    (u v : List Op) (first : pull s (fun _ => true) (o::u) = true)
    (second : pull s (fun _ => true) v = true) : pull s (fun _ => true) (o::v) = true := by
  rcases stops_stack empty s (k := fun _ => true) (Or.inr (fun _ _ => rfl)) with reject | incl
  · rw [reject] at first
    contradiction
  · exact incl v second

/-- Inside an existing branch that raises an unanswerable request, the
    program may instead raise it with the other branch as its saved suffix.
    A single installed stack gives the same ordinary discard decision. -/
theorem stopped_branch {o : Op} (empty : R o → False) (choose extra : E → Bool)
    (p : Frames Op R (E × R o) X) (q : Frames Op R E X) :
    Clients (.branch choose (.ask o p) q)
      (.branch choose (.branch extra (.ask o p) (.ask o (rename Prod.fst q))) q) := by
  intro Y s
  rw [discard_plug,discard_plug,test_mark,test_mark]
  simp only [test,test_rename,List.map_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff]
  constructor
  · rintro ⟨first,second⟩
    refine ⟨⟨first,?_⟩,second⟩
    rcases stops_stack (o := some o) (R := Reply R) empty s
      (k := fun _ => true) (Or.inr (fun _ _ => rfl)) with reject | incl
    · simp only [reject,test_false] at first
      contradiction
    · exact test_mono q (fun w => incl (w.map some)) second
  · exact fun h => ⟨h.1.1,h.2⟩

variable [DecidableEq Op]

/-- Preserve every answerable request. Keep the first mention of each
    unanswerable request, even when its next occurrence lies much later. -/
def normal (answers : Op → Bool) : List Op → List Op
  | [] => []
  | a::w => a :: normal answers (if answers a then w else w.filter (· != a))
termination_by w => w.length
decreasing_by
  split <;> simp_all
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem remove_later {o : Op} {k : Test} (first : FirstOnly o k)
    (pre mid tail : List Op) :
    k (pre ++ o :: (mid ++ tail)) = k (pre ++ o :: (mid ++ tail.filter (· != o))) := by
  induction tail generalizing mid with
  | nil => rfl
  | cons a tail ih =>
    by_cases eq : a = o
    · subst a
      simpa using (first pre mid tail).trans (ih mid)
    · simpa [eq,List.append_assoc] using ih (mid ++ [a])

private theorem at_normal (answers : Op → Bool) (k : Test)
    (first : ∀ a, answers a = false → FirstOnly a k) (pre w : List Op) :
    k (pre ++ w) = k (pre ++ normal answers w) := by
  cases w with
  | nil => simp [normal]
  | cons a tail =>
    rw [normal]
    cases ha : answers a with
    | true =>
      simpa [ha] using at_normal answers k first (pre ++ [a]) tail
    | false =>
      have drop := remove_later (first a ha) pre [] tail
      have rest := at_normal answers k first (pre ++ [a]) (tail.filter (· != a))
      simpa [ha] using drop.trans (by simpa using rest)
termination_by w.length
decreasing_by all_goals simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

omit [DecidableEq Op] in
private theorem first_mark (empty : R o → False) (s : TestStack R X Y) :
    FirstOnly o (fun w => pull s (fun _ => true) (w.map some)) := by
  intro pre mid tail
  simpa only [List.map_append,List.map_cons] using
    stack_first (R := Reply R) (o := some o) empty s (k := fun _ => true)
      (fun _ _ _ => rfl) (pre.map some) (mid.map some) (tail.map some)

/-- Once this withdrawal has occurred, a typed stack cannot observe later
    occurrences of the same label, even across other withdrawal reasons. -/
theorem filter_after (empty : R o → False) (s : TestStack R X Y) (pre tail : List Op) :
    pull s (fun _ => true) ((pre ++ o :: tail).map some) =
      pull s (fun _ => true) ((pre ++ o :: tail.filter (· != o)).map some) :=
  remove_later (first_mark empty s) pre [] tail

theorem stack_normal (answers : Op → Bool) (empty : ∀ a, answers a = false → R a → False)
    (s : TestStack R X Y) (w : List Op) :
    pull s (fun _ => true) (w.map some) = pull s (fun _ => true) ((normal answers w).map some) :=
  at_normal answers _ (fun a ha => first_mark (empty a ha) s) [] w

end Koto.OpenHandler.Discard
