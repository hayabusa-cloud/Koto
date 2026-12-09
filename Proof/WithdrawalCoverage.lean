import Proof.HandlerQueries
import Proof.HandlerRouteTests

/-! A common prefix qualifies when two symbolic alternatives can exchange a saved suffix. -/
namespace Koto.OpenHandler.MixedSchedule
open Discard
open SavedStack (Stack OpenFrame)
variable {Op : Type} {R : Op → Type}
local notation "Test" => List Op → Bool

private def Splices (a : Op) (k : Test) : Prop := ∀ pre u v,
  k (pre ++ a::u) = true → k (pre ++ v) = true → k (pre ++ a::v) = true

private theorem splice_bind {a : Op} {k : Test} (closed : Splices a k) (q : Frames Op R X Y) :
    Splices a (fun w => test q (fun t => k (w ++ t))) := by
  intro pre u v first next
  simp only [test_words,Bool.and_eq_true_iff,List.all_eq_true] at first next ⊢
  refine ⟨first.1,?_⟩
  intro t ht
  simpa only [List.append_assoc,List.cons_append] using
    closed pre (u++t) (v++t) (by simpa only [List.append_assoc,List.cons_append] using first.2 t ht)
      (by simpa only [List.append_assoc] using next.2 t ht)

private theorem frame_word (m : EffectHandler.Mode X Y Z) (h : Handler Op R X Y Z) (w : List Op) (k : Test) :
    handleWord (reinstalls m) h w k = test (handle m h (path (R := R) w (id : X → X))) k := by
  rw [test_handle,test_path]

private theorem splice_handler {a : Op} (empty : R a → False) (m : EffectHandler.Mode X Y Z)
    (h : Handler Op R X Y Z) {k : Test} (closed : Splices a k) :
    Splices a (fun w => handleWord (reinstalls m) h w k) := by
  intro pre
  induction pre generalizing k with
  | nil =>
    intro u v first next
    simp only [List.nil_append] at first next ⊢
    cases hit : h.clause a with
    | none =>
      simp only [handleWord,hit,frame_word,test_words,Bool.and_eq_true_iff,List.all_eq_true] at first ⊢
      rw [frame_word,test_words,Bool.and_eq_true_iff,List.all_eq_true] at next
      have existsWord : ∃ w, w ∈ words (handle m h (path u (id : X → X))) := by
        have ne : words (handle m h (path u (id : X → X))) ≠ [] := by
          intro eq
          have e := test_words (handle m h (path u (id : X → X))) (fun _ => false)
          simp [test_false,first.1,eq] at e
        exact List.exists_mem_of_ne_nil _ ne
      obtain ⟨w,hw⟩ := existsWord
      exact ⟨next.1,fun z hz => closed [] w z (first.2 w hw) (next.2 z hz)⟩
    | some c =>
      cases c with
      | resume r _ => exact (empty r).elim
      | stop _ =>
        cases m with
        | shallow => simpa only [handleWord,hit,reinstalls,Bool.false_eq_true,ite_false,Bool.true_and] using first
        | deep =>
          simp only [handleWord,hit,reinstalls,ite_true,Bool.and_eq_true_iff] at first ⊢
          refine ⟨?_,first.2⟩
          rw [frame_word .deep h v k,test_words,Bool.and_eq_true_iff] at next
          rw [show handleWord true h v (fun _ => true) = _ from frame_word .deep h v _,test_true]
          exact next.1
  | cons b pre ih =>
    intro u v first next
    cases hit : h.clause b with
    | none =>
      simp only [List.cons_append,handleWord,hit] at first next ⊢
      exact ih (fun t i j => closed (b::t) i j) u v first next
    | some c =>
      cases c with
      | resume _ after =>
        cases m with
        | shallow =>
          simp only [List.cons_append,handleWord,hit,reinstalls,Bool.false_eq_true,ite_false] at first next ⊢
          exact splice_bind closed after pre u v first next
        | deep =>
          simp only [List.cons_append,handleWord,hit,reinstalls,ite_true] at first next ⊢
          exact ih (splice_bind closed after) u v first next
      | stop _ =>
        cases m with
        | shallow => simpa only [List.cons_append,handleWord,hit,reinstalls,Bool.false_eq_true,ite_false,Bool.true_and] using first
        | deep =>
          simp only [List.cons_append,handleWord,hit,reinstalls,ite_true,Bool.and_eq_true_iff] at first next ⊢
          exact ⟨ih (k := fun _ => true) (fun _ _ _ _ _ => rfl) u v first.1 next.1,first.2⟩

/-- An installation accepting a withdrawal at a prefix and another path through
    the prefix also accepts placing the withdrawal before that other tail. -/
theorem shared_prefix {a : Op} (empty : R a → False) (s : Stack (OpenFrame Op R) X Y) (pre u v : List Op)
    (first : pull s (fun _ => true) (pre ++ a::u) = true) (next : pull s (fun _ => true) (pre ++ v) = true) :
    pull s (fun _ => true) (pre ++ a::v) = true := by
  suffices lift : ∀ {k : Test}, Splices a k → Splices a (pull s k) from
    lift (k := fun _ => true) (fun _ _ _ _ _ => rfl) pre u v first next
  clear first next
  induction s with
  | done => exact fun h => h
  | push frame rest ih =>
    intro k closed
    cases frame with
    | bind q => exact splice_bind (ih closed) q
    | delimiter m h => exact splice_handler empty m h (ih closed)

variable [DecidableEq Op]

omit [DecidableEq Op] in
theorem split_first (a : Op) (w : List Op) (hit : a ∈ w) :
    ∃ pre tail, a ∉ pre ∧ w = pre ++ a::tail := by
  induction w with
  | nil => simp at hit
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; exact ⟨[],w,by simp,rfl⟩
    · obtain ⟨u,v,miss,rfl⟩ := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
      exact ⟨b::u,v,by simp [Ne.symm eq,miss],rfl⟩

theorem before_first (a : Op) (pre v : List Op) (miss : a ∉ pre) :
    (pre ++ a::v).takeWhile (· != a) = pre := by
  have clear : ∀ b ∈ pre, (b != a) = true := fun b hb => bne_iff_ne.mpr (fun eq => miss (eq ▸ hb))
  rw [List.takeWhile_append_of_pos clear]
  simp

private theorem normal_clean (a : Op) (v : List Op) (miss : a ∉ v) : normal (· != a) v = v := by
  induction v with
  | nil => simp [normal]
  | cons b v ih => simp_all [normal,Ne.symm]

private theorem normal_first (a : Op) (pre v : List Op) (miss : a ∉ pre) :
    normal (· != a) (pre ++ a::v) = pre ++ a :: visible a v := by
  induction pre with
  | nil => simp [normal,normal_clean a (visible a v) (by simp [visible]),visible]
  | cons b pre ih => simp_all [normal,Ne.symm]

/-- An answered path must appear verbatim. A withdrawn path needs two
    witnesses, possibly from different alternatives at the same prefix. -/
def Covered (a : Op) (ws : List (List Op)) (w : List Op) : Prop :=
  (a ∉ w ∧ w ∈ ws) ∨ ∃ pre tail, a ∉ pre ∧ w = pre ++ a::tail ∧
    (∃ u, pre ++ a::u ∈ ws) ∧ (∃ v, pre ++ v ∈ ws ∧ visible a v = visible a tail)

/-- Reply evidence is required only on the paths the source actually lists. -/
def Supported (a : Op) (p : Frames Op R E X) : Prop :=
  ∀ w ∈ words p, ∀ b ∈ w, b ≠ a → Nonempty (R b)

private theorem covered_test (a : Op) (empty : R a → False) (s : TestStack R X Y)
    (ws : List (List Op)) (pass : ∀ u ∈ ws, pull s (fun _ => true) (u.map some) = true)
    (w : List Op) (cover : Covered a ws w) : pull s (fun _ => true) (w.map some) = true := by
  rcases cover with ⟨_,hw⟩ | ⟨pre,tail,miss,rfl,⟨u,hu⟩,⟨v,hv,same⟩⟩
  · exact pass _ hw
  · have atStop : ∀ t : List Op, pull s (fun _ => true) ((pre ++ a::t).map some) =
        pull s (fun _ => true) ((pre ++ a::visible a t).map some) := by
      intro t
      have absent : ∀ b, (b != a) = false → R b → False := by
        intro b no r
        have eq : b = a := by simpa using no
        exact empty (eq ▸ r)
      have law := stack_normal (R := R) (· != a) absent s (pre ++ a::t)
      rwa [normal_first a pre t miss] at law
    have combined := shared_prefix (a := some a) (R := Reply R) empty s (pre.map some) (u.map some) (v.map some)
      (by simpa using pass _ hu) (by simpa using pass _ hv)
    have ok : pull s (fun _ => true) ((pre ++ a::v).map some) = true := by simpa using combined
    rw [atStop] at ok ⊢
    rwa [← same]

omit [DecidableEq Op] in
private theorem supply (w : List Op) (ready : ∀ b ∈ w, Nonempty (R b)) :
    ∃ s : List (Sigma R), s.map Sigma.fst = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons b w ih =>
    obtain ⟨r⟩ := ready b (by simp)
    obtain ⟨s,hs⟩ := ih (fun c h => ready c (by simp [h]))
    exact ⟨⟨b,r⟩::s,by simp [hs]⟩

omit [DecidableEq Op] in
private theorem refused {p : Frames Op R E X} {q : Frames Op R D X} (clients : Clients p q)
    (hp : quiet p = true) (hq : quiet q = true) (s : TestStack R X Y) (w : List Op) (hw : w ∈ words p)
    (deny : pull s (fun _ => true) (w.map some) = false) :
    ∃ u ∈ words q, pull s (fun _ => true) (u.map some) = false := by
  apply Classical.byContradiction
  intro no
  have allq : (words q).all (fun u => pull s (fun _ => true) (u.map some)) = true := by
    rw [List.all_eq_true]
    intro v hv
    cases check : pull s (fun _ => true) (v.map some) with
    | false => exact (no ⟨v,hv,check⟩).elim
    | true => rfl
  have eq := clients s
  rw [discard_plug,discard_plug,test_mark,test_mark,test_words,test_words,hp,hq,Bool.true_and,Bool.true_and] at eq
  exact Bool.noConfusion (deny.symm.trans ((List.all_eq_true.mp (eq.trans allq)) w hw))

private theorem clients_cover {p : Frames Op R E X} {q : Frames Op R D X} (a : Op) (empty : R a → False)
    (supported : Supported a p) (clients : Clients p q) (hp : quiet p = true) (hq : quiet q = true)
    (w : List Op) (hw : w ∈ words p) : Covered a (words q) w := by
  by_cases hit : a ∈ w
  · obtain ⟨pre,tail,miss,rfl⟩ := split_first a w hit
    obtain ⟨sp,hsp⟩ := supply pre (fun b hb => supported _ hw b (by simp [hb]) (fun eq => miss (eq ▸ hb)))
    obtain ⟨st,hst⟩ := supply (visible a tail) (fun b hb => by
      obtain ⟨ht,ne⟩ := List.mem_filter.mp hb
      exact supported _ hw b (by simp [ht]) (bne_iff_ne.mp ne))
    right
    refine ⟨pre,tail,miss,rfl,?_,?_⟩
    · obtain ⟨u,hu,rejected⟩ := refused clients hp hq (testPrefix a sp) _ hw (by
        rw [testPrefix_word a empty,hsp,before_first a pre tail miss]
        simp)
      have seen : a ∈ u ∧ u.takeWhile (· != a) = pre := by
        simpa [testPrefix_word a empty,hsp] using rejected
      obtain ⟨u0,v,clean,rfl⟩ := split_first a u seen.1
      have eq := (before_first a u0 v clean).symm.trans seen.2
      exact ⟨v,eq ▸ hu⟩
    · obtain ⟨u,hu,rejected⟩ := refused clients hp hq (testThrough a sp st) _ hw (by
        rw [testThrough_word a empty,hsp,hst]
        have yes := (through_iff a pre (visible a tail) (pre++a::tail)).mpr ⟨a::tail,rfl,by simp [visible]⟩
        simp [yes])
      have yes : through a pre (visible a tail) u = true := by simpa [testThrough_word a empty,hsp,hst] using rejected
      obtain ⟨v,rfl,view⟩ := (through_iff ..).mp yes
      exact ⟨v,hu,view⟩
  · obtain ⟨s,typed⟩ := supply w (fun b hb => supported _ hw b hb (fun eq => hit (eq ▸ hb)))
    obtain ⟨u,hu,deny⟩ := refused clients hp hq (probeReplies s) w hw (by simp [pull_probeReplies,typed])
    have eq : u = w := by simpa [pull_probeReplies,typed] using deny
    exact Or.inl ⟨hit,eq ▸ hu⟩

omit [DecidableEq Op] in
theorem clients_quiet {p : Frames Op R E X} {q : Frames Op R D X} (clients : Clients p q) : quiet p = quiet q := by
  have base := clients (.done : TestStack R X X)
  change quiet (mark p) = quiet (mark q) at base
  simpa only [← test_true,test_mark] using base

theorem clients_covered_iff (a : Op) (empty : R a → False) {p : Frames Op R E X} {q : Frames Op R D X}
    (ps : Supported a p) (qs : Supported a q) : Clients p q ↔
    quiet p = quiet q ∧ (quiet p = true →
      (∀ w ∈ words p, Covered a (words q) w) ∧ (∀ w ∈ words q, Covered a (words p) w)) := by
  constructor
  · intro clients
    have eq := clients_quiet clients
    exact ⟨eq,fun hp => ⟨clients_cover a empty ps clients hp (eq ▸ hp),
      clients_cover a empty qs (fun s => (clients s).symm) (eq ▸ hp) hp⟩⟩
  · rintro ⟨eq,cover⟩ Y s
    rw [discard_plug,discard_plug,test_mark,test_mark,test_words,test_words,← eq]
    cases hp : quiet p with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      obtain ⟨pq,qp⟩ := cover hp
      exact ⟨fun pass w hw => covered_test a empty s _ pass w (qp w hw),
        fun pass w hw => covered_test a empty s _ pass w (pq w hw)⟩

end Koto.OpenHandler.MixedSchedule
