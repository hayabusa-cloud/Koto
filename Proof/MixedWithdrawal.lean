import Proof.HandlerPathTest
import Proof.WithdrawalCoverage

/-! Every possible first withdrawal and the end of a path give a typed test.
    Their witnesses may come from different alternatives in a branching source. -/
namespace Koto.OpenHandler.MixedReplies
open Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

/-- One test for each distinct unanswerable label, followed by one for
    normal return. Answerable requests supply their actual typed replies. -/
def requirements (reply : (a : Op) → Option (R a)) : List Op → List (PathTest R)
  | [] => [.first none]
  | a::w => match reply a with
    | some r => (requirements reply w).map (.answer a r)
    | none => .first (some a) :: (requirements reply (w.filter (· != a))).map (.ignoreLabel a)
termination_by w => w.length
decreasing_by all_goals simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- The source of a test always matches it. -/
theorem detects_own (reply : (a : Op) → Option (R a)) (w : List Op) (t : PathTest R)
    (ht : t ∈ requirements reply w) : t.detects w = true := by
  cases w with
  | nil =>
    obtain rfl : t = .first none := by simpa [requirements] using ht
    rfl
  | cons a w =>
    rw [requirements] at ht
    cases h : reply a with
    | some r =>
      simp only [h,List.mem_map] at ht
      obtain ⟨q,hq,rfl⟩ := ht
      simp [detects_own reply w q hq]
    | none =>
      simp only [h,List.mem_cons,List.mem_map] at ht
      rcases ht with rfl | ⟨q,hq,rfl⟩
      · simp
      · simpa using detects_own reply (w.filter (· != a)) q hq
termination_by w.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Labels without supplied replies must be unanswerable on the path whose
    coverage is justified. Unused labels in the effect row need no evidence. -/
def Classified (reply : (a : Op) → Option (R a)) (w : List Op) : Prop :=
  ∀ a ∈ w, reply a = none → R a → False

/-- An independent source alternative may witness each requirement. -/
def Covers (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op) : Prop :=
  ∀ t ∈ requirements reply w, ∃ v ∈ ws, t.detects v = true

private def tails (a : Op) (ws : List (List Op)) : List (List Op) :=
  ws.filterMap fun w => match w with
    | b::v => if b = a then some v else none
    | [] => none

private theorem mem_tails (a : Op) (v : List Op) (ws : List (List Op)) : v ∈ tails a ws ↔ a::v ∈ ws := by
  simp only [tails,List.mem_filterMap]
  constructor
  · rintro ⟨w,hw,eq⟩
    cases w with
    | nil => contradiction
    | cons b w => by_cases ba : b = a <;> simp_all
  · intro hw; exact ⟨a::v,hw,by simp⟩

private abbrev allows (s : TestStack R X Y) (w : List Op) := pull s (fun _ => true) (w.map some)

/-- Coverage suffices under every common prefix and every finite typed
    installation, including deep handlers that check their saved suffix. -/
theorem covered (reply : (a : Op) → Option (R a)) (s : TestStack R X Y)
    (w : List Op) (ws : List (List Op)) (pre : List Op) (sound : Classified reply w)
    (cover : Covers reply ws w) (pass : ∀ v ∈ ws, allows s (pre ++ v) = true) :
    allows s (pre ++ w) = true := by
  cases w with
  | nil =>
    obtain ⟨v,hv,yes⟩ := cover (.first none) (by simp [requirements])
    cases v with
    | nil => exact pass [] hv
    | cons => simp at yes
  | cons a w =>
    cases offered : reply a with
    | some r =>
      have rest : Covers reply (tails a ws) w := by
        intro t ht
        obtain ⟨v,hv,hit⟩ := cover (.answer a r t) (by simp [requirements,offered,ht])
        cases v with
        | nil => simp at hit
        | cons b v =>
          obtain ⟨rfl,yes⟩ : b = a ∧ t.detects v = true := by simpa using hit
          exact ⟨v,(mem_tails _ _ _).mpr hv,yes⟩
      have yes := covered reply s w (tails a ws) (pre ++ [a])
        (fun b hb => sound b (List.mem_cons_of_mem _ hb)) rest (fun v hv => by
          simpa using pass (a::v) ((mem_tails a v ws).mp hv))
      simpa using yes
    | none =>
      have empty := sound a (by simp) offered
      obtain ⟨v,hv,yes⟩ := cover (.first (some a)) (by simp [requirements,offered])
      obtain ⟨u,hu⟩ : ∃ u, a::u ∈ ws := by
        cases v with
        | nil => simp at yes
        | cons b u =>
          have ba : b = a := by simpa using yes
          exact ⟨u,ba ▸ hv⟩
      have rest : Covers reply (ws.map (List.filter (· != a))) (w.filter (· != a)) := by
        intro t ht
        obtain ⟨z,hz,hit⟩ := cover (.ignoreLabel a t) (by simp [requirements,offered,ht])
        exact ⟨_,List.mem_map_of_mem hz,by simpa using hit⟩
      have later := covered reply s _ _ (pre ++ [a])
        (fun b hb => sound b (List.mem_cons_of_mem _ (List.mem_filter.mp hb).1)) rest (fun v hv => by
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
          have inserted := MixedSchedule.shared_prefix (R := Reply R) (a := some a) empty s
            (pre.map some) (u.map some) (t.map some) (by simpa [allows] using pass _ hu) (by simpa [allows] using pass t ht)
          have yes : allows s (pre ++ a::t) = true := by simpa [allows] using inserted
          simpa only [List.append_assoc,List.singleton_append] using (filter_after empty s pre t).symm.trans yes)
      exact (filter_after empty s pre w).trans (by simpa only [List.append_assoc,List.singleton_append] using later)
termination_by w.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Failure returns a concrete typed test. Its installation refuses the
    target path and permits every candidate alternative. -/
def separate (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op) : Option (PathTest R) :=
  (requirements reply w).find? fun t => !ws.any t.detects

theorem none_iff (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op) :
    separate reply ws w = none ↔ Covers reply ws w := by
  simp [separate,Covers,List.find?_eq_none]

theorem separates (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op)
    (found : separate reply ws w = some t) : t.detects w = true ∧ ∀ v ∈ ws, t.detects v = false := by
  exact ⟨detects_own reply w t (List.mem_of_find?_eq_some found),by
    simpa [List.any_eq_false] using List.find?_some found⟩

/-- Each missing answer used on a symbolic return path has an empty type. -/
def Supported (reply : (a : Op) → Option (R a)) (p : Frames Op R E X) : Prop :=
  ∀ w ∈ words p, Classified reply w

private abbrev outcome (s : TestStack R X Y) (p : Frames Op R E X) := quiet (SavedStack.plug s (mark p))

theorem observation (t : PathTest R) (p : Frames Op R E X) :
    quiet (SavedStack.plug t.stack (mark p)) = (quiet p && !(words p).any t.detects) := by
  rw [discard_plug,test_mark,test_words]
  simp only [PathTest.realizes,List.not_any_eq_all_not]

private theorem needed (reply : (a : Op) → Option (R a)) {p : Frames Op R E X} {q : Frames Op R D X}
    (clients : Clients p q) (hp : quiet p = true) (hq : quiet q = true) (w : List Op) (hw : w ∈ words p) :
    Covers reply (words q) w := by
  intro t ht
  have yes := List.any_eq_true.mpr ⟨w,hw,detects_own reply w t ht⟩
  have eq := clients t.stack
  simpa [observation,hp,hq,yes] using eq

private theorem all_agree (reply : (a : Op) → Option (R a)) (s : TestStack R X Y) (pre : List Op)
    {p : Frames Op R E X} {q : Frames Op R D X} (ps : Supported reply p) (qs : Supported reply q)
    (pq : ∀ w ∈ words p, Covers reply (words q) w) (qp : ∀ w ∈ words q, Covers reply (words p) w) :
    (words p).all (fun w => pull s (fun _ => true) ((pre ++ w).map some)) =
      (words q).all (fun w => pull s (fun _ => true) ((pre ++ w).map some)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun pass w hw => covered reply s w _ pre (qs w hw) (qp w hw) pass,
    fun pass w hw => covered reply s w _ pre (ps w hw) (pq w hw) pass⟩

/-- Exact ordinary-discard equivalence for arbitrary finite branch schedules
    and any number of distinct unanswerable requests. -/
theorem exact (reply : (a : Op) → Option (R a)) {p : Frames Op R E X} {q : Frames Op R D X}
    (ps : Supported reply p) (qs : Supported reply q) : Clients p q ↔
    quiet p = quiet q ∧ (quiet p = true →
      (∀ w ∈ words p, Covers reply (words q) w) ∧ (∀ w ∈ words q, Covers reply (words p) w)) := by
  constructor
  · intro eq
    have hq := MixedSchedule.clients_quiet eq
    exact ⟨hq,fun hp => ⟨needed reply eq hp (hq ▸ hp),needed reply (fun s => (eq s).symm) (hq ▸ hp) hp⟩⟩
  · rintro ⟨eq,paths⟩ Y s
    rw [discard_plug,discard_plug,test_mark,test_mark,test_words,test_words,← eq]
    cases hp : quiet p with
    | false => rfl
    | true =>
      obtain ⟨pq,qp⟩ := paths hp
      simpa only [Bool.true_and,List.nil_append] using all_agree reply s [] ps qs pq qp

/-- The identity check distinguishes compulsory work. A path test explains
    which review or withdrawal distinguishes two discardable alternatives. -/
inductive Witness (R : Op → Type) where
  | entry
  | path (test : PathTest R)

def Witness.stack : Witness R → TestStack R X Unit
  | .entry => .push (.bind (.ret fun _ => ())) .done
  | .path t => t.stack

private def side (reply : (a : Op) → Option (R a)) (xs ys : List (List Op)) := xs.findSome? (separate reply ys)

/-- `none` certifies agreement. A returned witness can be installed on both sources. -/
def compare (reply : (a : Op) → Option (R a)) (p : Frames Op R E X) (q : Frames Op R D X) : Option (Witness R) :=
  if quiet p != quiet q then some .entry else if quiet p then
    ((side reply (words p) (words q)).orElse (fun _ => side reply (words q) (words p))).map .path
  else none

theorem compare_none (reply : (a : Op) → Option (R a)) {p : Frames Op R E X} {q : Frames Op R D X}
    (ps : Supported reply p) (qs : Supported reply q) : compare reply p q = none ↔ Clients p q := by
  rw [exact reply ps qs]
  cases hp : quiet p <;> cases hq : quiet q <;> simp [compare,hp,hq,side,none_iff]

private theorem found_side (reply : (a : Op) → Option (R a)) {p : Frames Op R E X} {q : Frames Op R D X}
    (hp : quiet p = true) (hq : quiet q = true) (hit : side reply (words p) (words q) = some t) :
    outcome t.stack p = false ∧ outcome t.stack q = true := by
  obtain ⟨w,hw,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨yes,no⟩ := separates reply _ _ found
  simpa [outcome,observation,hp,hq,List.any_eq_true.mpr ⟨w,hw,yes⟩] using no

private theorem at_entry (p : Frames Op R E X) : outcome (Witness.entry (R := R)).stack p = quiet p := by
  rw [outcome,discard_plug,test_mark]
  exact test_true p

/-- Every counterexample changes the result on the original saved frames.
    This direction needs no classification assumptions. -/
theorem compare_some (reply : (a : Op) → Option (R a)) {p : Frames Op R E X} {q : Frames Op R D X}
    (found : compare reply p q = some t) :
    quiet (SavedStack.plug t.stack (mark p)) ≠ quiet (SavedStack.plug t.stack (mark q)) := by
  change outcome t.stack p ≠ outcome t.stack q
  unfold compare at found
  split at found
  · next diff => cases found; simpa [at_entry] using diff
  · next same =>
      have eq : quiet p = quiet q := by simpa using same
      split at found
      · next hp =>
          have hq := eq ▸ hp
          cases h : side reply (words p) (words q) with
          | some s =>
            simp only [h,Option.orElse_some,Option.map_some,Option.some.injEq] at found
            obtain rfl := found
            obtain ⟨no,yes⟩ := found_side reply hp hq h
            change outcome s.stack p ≠ outcome s.stack q
            simp [no,yes]
          | none =>
            simp only [h,Option.orElse_none,Option.map_eq_some_iff] at found
            obtain ⟨s,hit,rfl⟩ := found
            obtain ⟨no,yes⟩ := found_side reply hq hp hit
            change outcome s.stack p ≠ outcome s.stack q
            simp [no,yes]
      · contradiction

/-- Adding an alternative to a discardable source preserves every ordinary
    discard decision exactly when the old alternatives cover that path. Only
    the proposed word needs a reply classification. -/
theorem add_path_iff (reply : (a : Op) → Option (R a)) (p : Frames Op R E X) (choose : E → Bool)
    (w : List Op) (result : E → X) (hp : quiet p = true) (sound : Classified reply w) :
    Clients p (.branch choose p (path w result)) ↔ Covers reply (words p) w := by
  constructor
  · intro eq
    exact needed reply (p := .branch choose p (path w result)) (fun s => (eq s).symm)
      (by simp [quiet,hp,quiet_path]) hp w (by simp [words,word_path])
  · intro cover Y s
    rw [discard_plug,discard_plug,test_mark,test_mark]
    simp only [test]
    rw [test_path,test_words,hp,Bool.true_and]
    cases pass : (words p).all (fun v => pull s (fun _ => true) (v.map some)) with
    | false => rfl
    | true =>
      have yes := covered reply s w (words p) [] sound cover (List.all_eq_true.mp pass)
      simpa only [Bool.true_and,List.nil_append] using yes.symm

omit [DecidableEq Op] in
/-- Symbolic discard inspects both arms independently of the branch guard. -/
theorem choice_congr {p q : Frames Op R E X} {p' q' : Frames Op R D X} (lp : Clients p p') (rp : Clients q q')
    (g : E → Bool) (g' : D → Bool) : Clients (.branch g p q) (.branch g' p' q') := by
  intro Y s
  have l := lp s
  have r := rp s
  rw [discard_plug,discard_plug,test_mark,test_mark] at l r ⊢
  simp only [test,l,r]

omit [DecidableEq Op] in
private theorem before_bind {p : Frames Op R E X} {p' : Frames Op R D X} (same : Clients p p')
    (q : Frames Op R X Y) : Clients (seq p q) (seq p' q) := by
  intro Z s
  have eq := same (.push (.bind (mark q)) s)
  rw [discard_plug,discard_plug,test_mark,test_mark] at eq ⊢
  simp only [pull,test_mark] at eq
  simpa only [test_seq,List.map_append] using eq

/-- Sequential composition preserves the equivalence in either argument,
    including when a left stage can withdraw before its right stage runs. -/
theorem sequence_congr {p : Frames Op R E X} {p' : Frames Op R D X} {q q' : Frames Op R X Y}
    (left : Clients p p') (right : Clients q q') : Clients (seq p q) (seq p' q') := by
  classical
  let reply := fun a => if h : Nonempty (R a) then some (Classical.choice h) else none
  have supported : ∀ f : Frames Op R X Y, Supported reply f := by
    intro f w hw a ha noneGiven val
    simp [reply,show Nonempty (R a) from ⟨val⟩] at noneGiven
  obtain ⟨eq,paths⟩ := (exact reply (supported q) (supported q')).mp right
  intro Z s
  refine (before_bind left q s).trans ?_
  rw [discard_plug,discard_plug,test_mark,test_mark,test_seq,test_seq]
  apply congrArg (test p')
  funext u
  rw [test_words,test_words,← eq]
  cases hp : quiet q with
  | false => rfl
  | true =>
    obtain ⟨pq,qp⟩ := paths hp
    exact all_agree reply s u (supported q) (supported q') pq qp

end Koto.OpenHandler.MixedReplies
