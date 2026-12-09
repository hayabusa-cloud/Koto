import Proof.HandlerPaths

/-! Typed discard clients that distinguish individual paths. -/
namespace Koto.OpenHandler.Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

/-- Inspect presence, cut at a label or supply one actual answer. -/
inductive Query (R : Op → Type) where
  | constant (answer : Bool)
  | member (label : Op) (onHit : Bool)
  | before (label : Op) (rest : Query R)
  | remove (label : Op) (reply : R label) (rest : Query R)

def Query.read : Query R → List Op → Bool
  | .constant b, _ => b
  | .member a b, w => if a ∈ w then b else !b
  | .before a q, w => q.read (w.takeWhile (fun x => !decide (x = a)))
  | .remove a _ q, w => q.read (w.eraseP (fun x => decide (x = a)))

private abbrev Stage (R : Op → Type) := Handler Op R Unit Unit Unit

private def cut (a : Op) (atEnd : Frames Op R Unit Unit) : Stage R where
  onReturn := atEnd
  clause b := if b = a then some (.stop ()) else none

private theorem cut_word (a : Op) (atEnd : Frames Op R Unit Unit) (w : List Op) (k : List Op → Bool) :
    handleWord false (cut a atEnd) w k =
      if a ∈ w then k (w.takeWhile (fun x => !decide (x = a))) else test atEnd (fun u => k (w ++ u)) := by
  induction w generalizing k with
  | nil => simp [cut,handleWord]
  | cons b w ih =>
    by_cases same : b = a
    · subst b; simp [cut,handleWord]
    · simpa [handleWord,cut,same,Ne.symm same] using ih (fun u => k (b::u))

private def consume (a : Op) (r : R a) : Stage R where
  onReturn := .ret id
  clause b := if eq : a = b then some (.resume (eq ▸ r) (.ret id)) else none

private theorem consume_word (a : Op) (r : R a) (w : List Op) (k : List Op → Bool) :
    handleWord false (consume a r) w k = k (w.eraseP (fun x => decide (x = a))) := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    by_cases same : b = a
    · subst b; simp [consume,handleWord,test]
    · simpa [consume,handleWord,Ne.symm same,same] using ih (fun u => k (b::u))

private def closes : Frames Op R Unit Unit := .act (fun _ => .close) (.ret id)

private def stages : Query R → TestStack R Unit Unit
  | .constant true => .done
  | .constant false => .push (.bind closes) .done
  | .member a true => .push (.delimiter .shallow (cut (some a) closes)) .done
  | .member a false =>
    .push (.delimiter .shallow (cut (some a) (.ask none (.ret fun _ => ()))))
      (.push (.delimiter .shallow (cut none closes)) .done)
  | .before a q => .push (.delimiter .shallow (cut (some a) (.ret id))) (stages q)
  | .remove a r q => .push (.delimiter .shallow (consume (R := Reply R) (some a) r)) (stages q)

private theorem map_before (a : Op) (w : List Op) :
    (w.map some).takeWhile (fun x => !decide (x = some a)) = (w.takeWhile (fun x => !decide (x = a))).map some := by
  induction w with
  | nil => rfl
  | cons b w ih => by_cases eq : b = a <;> simp_all

private theorem map_remove (a : Op) (w : List Op) :
    (w.map some).eraseP (fun x => decide (x = some a)) = (w.eraseP (fun x => decide (x = a))).map some := by
  induction w with
  | nil => rfl
  | cons b w ih => by_cases eq : b = a <;> simp_all

private theorem no_cut (a : Op) (w : List Op) (missing : a ∉ w) :
    w.takeWhile (fun x => !decide (x = a)) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp_all [Ne.symm]

private theorem read_stages (q : Query R) (w : List Op) :
    pull (stages q) (fun _ => true) (w.map some) = q.read w := by
  induction q generalizing w with
  | constant b => cases b <;> rfl
  | member a b =>
    cases b <;> by_cases hit : a ∈ w <;>
      simp [stages,Query.read,pull,reinstalls,cut_word,test,closes,hit,map_before]
  | before a q ih =>
    by_cases hit : a ∈ w
    · simp [stages,Query.read,pull,reinstalls,cut_word,hit,map_before,ih]
    · simp [stages,Query.read,pull,reinstalls,cut_word,hit,test,ih,no_cut a w hit]
  | remove a r q ih =>
    change handleWord false (consume (R := Reply R) (some a) r) (w.map some) _ = _
    rw [consume_word (R := Reply R) (some a) r, map_remove, ih]
    rfl

/-- The client can be installed at any return type. The initial pure binding
    makes the following delimiters independent of the returned value. -/
def Query.stack (q : Query R) : TestStack R X Unit :=
  .push (.bind (.ret fun _ => ())) (stages q)

theorem Query.realizes (q : Query R) (w : List Op) :
    pull (q.stack (X := X)) (fun _ => true) (w.map some) = q.read w := by
  simp [Query.stack,pull,test,read_stages]

private def Query.ignoring (a : Op) : Query R → Query R
  | .constant b => .constant b
  | .member x b => if x = a then .constant (!b) else .member x b
  | .before x q => if x = a then q.ignoring a else .before x (q.ignoring a)
  | .remove x r q => if x = a then q.ignoring a else .remove x r (q.ignoring a)

private theorem filter_before (a b : Op) (neq : b ≠ a) (w : List Op) :
    (w.filter (· != a)).takeWhile (fun x => !decide (x = b)) = (w.takeWhile (fun x => !decide (x = b))).filter (· != a) := by
  induction w with
  | nil => rfl
  | cons x w ih => by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [Ne.symm neq]

private theorem filter_remove (a b : Op) (neq : b ≠ a) (w : List Op) :
    (w.filter (· != a)).eraseP (fun x => decide (x = b)) = (w.eraseP (fun x => decide (x = b))).filter (· != a) := by
  induction w with
  | nil => rfl
  | cons x w ih => by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [Ne.symm neq]

private theorem read_ignoring (a : Op) (q : Query R) (w : List Op) :
    (q.ignoring a).read w = q.read (w.filter (· != a)) := by
  induction q generalizing w with
  | constant => rfl
  | member x b => by_cases eq : x = a <;> simp_all [Query.ignoring,Query.read]
  | before x q ih =>
    by_cases eq : x = a
    · subst x
      simp [Query.ignoring,Query.read,ih,no_cut a (w.filter (· != a)) (by simp)]
    · simp [Query.ignoring,Query.read,eq,ih,filter_before a x eq]
  | remove x r q ih =>
    by_cases eq : x = a
    · subst x
      have absent : (w.filter (· != a)).eraseP (fun x => decide (x = a)) = w.filter (· != a) := by
        apply List.eraseP_of_forall_not
        intro b hb
        have neq := (List.mem_filter.mp hb).2
        simpa using neq
      simp [Query.ignoring,Query.read,ih,absent]
    · simp [Query.ignoring,Query.read,eq,ih,filter_remove a x eq]

/-- Construct a typed client for the first observable difference. A missing
    reply declares the label unanswerable. -/
def distinguish (reply : (a : Op) → Option (R a)) : (u v : List Op) → Option (Query R)
  | [], [] => none
  | [], b::_ => some (.member b false)
  | a::_, [] => some (.member a true)
  | a::u, b::v =>
    if a = b then
      match reply a with
      | some r => (distinguish reply u v).map (.remove a r)
      | none => (distinguish reply (u.filter (· != a)) (v.filter (· != a))).map (Query.ignoring a)
    else some (.before b (.member a true))
termination_by u _ => u.length
decreasing_by all_goals simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- With any declared replies the comparison gives a verifiable yes or no.
    Every returned client accepts the first path and rejects the second. -/
theorem distinguish_spec (reply : (a : Op) → Option (R a)) (u v : List Op) :
    let form := normal (fun a => (reply a).isSome)
    match distinguish reply u v with
    | none => form u = form v
    | some q => form u ≠ form v ∧ q.read u = true ∧ q.read v = false := by
  dsimp only
  cases u with
  | nil =>
    cases v with
    | nil => rw [distinguish]
    | cons b v => simp [distinguish,normal,Query.read]
  | cons a u =>
    cases v with
    | nil => simp [distinguish,normal,Query.read]
    | cons b v =>
      by_cases same : a = b
      · subst b
        rw [distinguish]
        simp only [eq_self,ite_true]
        cases offered : reply a with
        | some r =>
          have sub := distinguish_spec reply u v
          cases answer : distinguish reply u v with
          | none => simpa [answer,normal,offered] using sub
          | some q => simpa [answer,normal,offered,Query.read] using sub
        | none =>
          have sub := distinguish_spec reply (u.filter (· != a)) (v.filter (· != a))
          cases answer : distinguish reply (u.filter (· != a)) (v.filter (· != a)) with
          | none => simpa [answer,normal,offered] using sub
          | some q => simpa [answer,normal,offered,read_ignoring] using sub
      · simp [distinguish,same,normal,Query.read]
termination_by u.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem distinguishes (answers : Op → Bool) (supply : ∀ a, answers a = true → Nonempty (R a))
    (u v : List Op) (diff : normal answers u ≠ normal answers v) :
    ∃ q : Query R, q.read u = true ∧ q.read v = false := by
  let reply := fun a => if h : answers a = true then some (Classical.choice (supply a h)) else none
  have classify : (fun a => (reply a).isSome) = answers := by
    funext a
    cases given : answers a <;> simp [reply,given]
  have spec := distinguish_spec reply u v
  cases compare : distinguish reply u v with
  | none => exact (diff (by simpa [compare,classify] using spec)).elim
  | some q =>
    simp only [compare] at spec
    exact ⟨q,spec.2⟩

theorem Query.decision (q : Query R) (p : Frames Op R E X) :
    quiet (SavedStack.plug q.stack (mark p)) = (quiet p && (words p).all q.read) := by
  rw [discard_plug,test_mark,test_words]
  simp only [Query.realizes]

theorem normalized_decision (answers : Op → Bool) (empty : ∀ a, answers a = false → R a → False)
    (s : TestStack R X Y) (p : Frames Op R E X) :
    quiet (SavedStack.plug s (mark p)) =
      (quiet p && ((words p).map (normal answers)).all (fun w => pull s (fun _ => true) (w.map some))) := by
  rw [discard_plug,test_mark,test_words,List.all_map]
  exact congrArg (fun f => quiet p && (words p).all f) (funext (stack_normal answers empty s))

/-- Equality of the sets of normalized paths suffices for arbitrary branch
    alternatives. Alternatives can share observations. -/
theorem normalized_sufficient (answers : Op → Bool) (empty : ∀ a, answers a = false → R a → False)
    {p : Frames Op R E X} {q : Frames Op R D X} (ready : quiet p = quiet q)
    (paths : quiet p = true → ∀ w,
      w ∈ (words p).map (normal answers) ↔ w ∈ (words q).map (normal answers)) : Clients p q := by
  intro Y s
  rw [normalized_decision answers empty,normalized_decision answers empty,← ready]
  cases hp : quiet p with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    exact ⟨fun h w hw => h w ((paths hp w).mpr hw),fun h w hw => h w ((paths hp w).mp hw)⟩

/-- Against a single path the report is exact, also when the proposed
    replacement itself branches. Every alternative must yield the same word. -/
theorem clients_path_iff (answers : Op → Bool) (classified : ∀ a, answers a = true ↔ Nonempty (R a))
    (p : Frames Op R E X) (w : List Op) (result : D → X) :
    Clients p (path w result) ↔ quiet p = true ∧ ∀ u ∈ words p, normal answers u = normal answers w := by
  constructor
  · intro clients
    have both := clients (.done : TestStack R X X)
    change quiet (mark p) = quiet (mark (path w result)) at both
    simp only [← test_true,test_mark] at both
    have ready : quiet p = true := by simpa only [test_true,quiet_path] using both
    refine ⟨ready,fun u hu => Classical.byContradiction fun diff => ?_⟩
    obtain ⟨q,yes,no⟩ := distinguishes answers (fun a => (classified a).mp) w u (Ne.symm diff)
    have all := clients q.stack
    rw [q.decision,q.decision,ready,quiet_path,word_path] at all
    have accept : (words p).all q.read = true := by simpa [yes] using all
    exact Bool.noConfusion (no.symm.trans ((List.all_eq_true.mp accept) u hu))
  · rintro ⟨ready,agree⟩
    have existsPath : (words p).isEmpty = false := by
      cases eq : words p with
      | cons => rfl
      | nil =>
        have possible := test_words p (fun _ => false)
        simp [test_false,ready,eq] at possible
    obtain ⟨one,mem⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp existsPath)
    apply normalized_sufficient answers (fun a no r => by have := (classified a).mpr ⟨r⟩; simp_all)
      (ready.trans (quiet_path w result).symm)
    intro _ u
    simp only [word_path,List.map_cons,List.map_nil,List.mem_singleton,List.mem_map]
    exact ⟨fun ⟨v,hv,eq⟩ => eq ▸ agree v hv,fun eq => ⟨one,mem,(agree one mem).trans eq.symm⟩⟩

theorem paths_iff (answers : Op → Bool) (classified : ∀ a, answers a = true ↔ Nonempty (R a))
    (u v : List Op) (left : E → X) (right : D → X) :
    Clients (R := R) (path u left) (path v right) ↔ normal answers u = normal answers v := by
  simp [clients_path_iff answers classified,quiet_path,word_path]

end Koto.OpenHandler.Discard
