import Proof.MixedWithdrawal
import Proof.CallbackLanguages

/-! Ordinary discard for shallow stacks on callbacks with pending and returning
    paths. Each observable request and each actual return has a typed path test. -/
namespace Koto.OpenHandler.Discard.Recursive.ShallowCuts
open SavedStack (Stack OpenFrame)
variable {A : Type} {R : A → Type}

private def Joins (a : A) (k : Observer A) : Prop := ∀ pre v b,
  k (pre ++ [a]) .pending = true → k (pre ++ v) b = true → k (pre ++ a::v) b = true

private theorem joins_follow (h : Joins a k) (q : Frames A R X Y) : Joins a (follow q k) := by
  intro pre v b first next
  cases b with
  | pending => exact h _ _ _ first next
  | returned =>
    simp only [follow,test_words,Bool.and_eq_true_iff,List.all_eq_true] at next ⊢
    refine ⟨next.1,?_⟩
    intro t ht
    simpa [List.append_assoc] using h pre (v ++ t) .returned first (by simpa [List.append_assoc] using next.2 t ht)

private theorem mono_follow (q : Frames A R X Y) {k l : Observer A}
    (incl : ∀ w b, k w b = true → l w b = true) (w : List A) (b : Boundary)
    (yes : follow q k w b = true) : follow q l w b = true := by
  cases b with
  | pending => exact incl _ _ yes
  | returned =>
    simp only [follow,test_words,Bool.and_eq_true_iff,List.all_eq_true] at yes ⊢
    exact ⟨yes.1,fun t ht => incl _ _ (yes.2 t ht)⟩

private theorem mono_handle (h : Handler A R X Y Z) (w : List A) (b : Boundary) {k l : Observer A}
    (incl : ∀ u e, k u e = true → l u e = true) (yes : handleCut false h w k b = true) :
    handleCut false h w l b = true := by
  induction w generalizing k l with
  | nil =>
    cases b with
    | pending => exact incl _ _ yes
    | returned =>
      exact mono_follow h.onReturn incl [] .returned yes
  | cons a w ih =>
    cases hit : h.clause a with
    | none =>
      simp only [handleCut,hit] at yes ⊢
      exact ih (fun u e => incl (a::u) e) yes
    | some c =>
      cases c with
      | stop _ => simpa [handleCut,hit] using incl [] .returned (by simpa [handleCut,hit] using yes)
      | resume _ q => simpa [handleCut,hit] using mono_follow q incl w b (by simpa [handleCut,hit] using yes)

private theorem joins_handle (empty : R a → False) (h : Handler A R X Y Z) {k : Observer A}
    (join : Joins a k) : Joins a (fun w => handleCut false h w k) := by
  intro pre
  induction pre generalizing k with
  | nil =>
    intro v b first next
    cases hit : h.clause a with
    | none =>
      simp only [List.nil_append,handleCut,hit] at first ⊢
      exact mono_handle h v b (fun u e => join [] u e first) next
    | some c =>
      cases c with
      | resume r _ => exact (empty r).elim
      | stop _ => simpa [handleCut,hit] using first
  | cons x pre ih =>
    intro v b first next
    cases hit : h.clause x with
    | none =>
      simp only [List.cons_append,handleCut,hit] at first next ⊢
      exact ih (fun u => join (x::u)) _ _ first next
    | some c =>
      cases c with
      | stop _ => simpa [handleCut,hit] using first
      | resume _ q =>
        simp only [List.cons_append,handleCut,hit,Bool.false_eq_true,ite_false] at first next ⊢
        exact joins_follow join q _ _ _ first next

/-- At a common prefix the first occurrence of a withdrawal can be placed
    before any admitted continuation, including a permanently waiting one. -/
theorem splice (empty : R a → False) (s : Stack (OpenFrame A R) X Y) (sh : Shallow s) :
    ∀ pre v b, install s (fun _ _ => true) (pre ++ [a]) .pending = true →
      install s (fun _ _ => true) (pre ++ v) b = true → install s (fun _ _ => true) (pre ++ a::v) b = true := by
  change Joins a (install s (fun _ _ => true))
  induction s with
  | done => exact fun _ _ _ _ _ => rfl
  | push f tail ih =>
    cases f with
    | bind q => exact joins_follow (ih sh) q
    | delimiter m h => cases m with
      | deep => exact sh.elim
      | shallow => exact joins_handle empty h (ih sh)

private def Ignores (a : A) (k : Observer A) : Prop := ∀ pre t b, k (pre ++ a::t) b = k (pre ++ t) b
private def First (a : A) (k : Observer A) : Prop := ∀ b, FirstOnly a (fun w => k w b)

private theorem ignores_follow (h : Ignores a k) (q : Frames A R X Y) : Ignores a (follow q k) := by
  intro pre t b
  cases b with
  | pending => exact h _ _ _
  | returned =>
    apply congrArg (test q); funext u
    simpa only [List.append_assoc,List.cons_append] using h pre (t ++ u) .returned

private theorem first_follow (h : First a k) (q : Frames A R X Y) : First a (follow q k) := by
  intro b pre mid t
  cases b with
  | pending => exact h _ _ _ _
  | returned =>
    apply congrArg (test q); funext u
    simpa only [List.append_assoc,List.cons_append] using h .returned pre mid (t ++ u)

private theorem forwarded (h : Handler A R X Y Z) (pass : h.clause a = none) {k : Observer A}
    (skip : Ignores a k) : Ignores a (fun w => handleCut false h w k) := by
  intro pre t b
  induction pre generalizing k with
  | nil =>
    simp only [List.nil_append,handleCut,pass]
    exact congrArg (fun k' => handleCut false h t k' b) (funext fun u => funext fun e => skip [] u e)
  | cons x pre ih =>
    cases hit : h.clause x with
    | none => simpa only [List.cons_append,handleCut,hit] using ih (k := fun u e => k (x::u) e) (fun p => skip (x::p))
    | some c =>
      cases c with
      | stop _ => simp [handleCut,hit]
      | resume _ q => simpa only [List.cons_append,handleCut,hit,Bool.false_eq_true,ite_false] using
          ignores_follow skip q pre t b

private theorem first_handle (empty : R a → False) (h : Handler A R X Y Z) {k : Observer A}
    (first : First a k) : First a (fun w => handleCut false h w k) := by
  intro b pre mid t
  induction pre generalizing k with
  | nil =>
    cases hit : h.clause a with
    | none =>
      simp only [List.nil_append,handleCut,hit]
      exact forwarded h hit (k := fun w e => k (a::w) e) (fun m u e => first e [] m u) mid t b
    | some c =>
      cases c with
      | resume r _ => exact (empty r).elim
      | stop _ => simp [handleCut,hit]
  | cons x pre ih =>
    cases hit : h.clause x with
    | none =>
      simp only [List.cons_append,handleCut,hit]
      exact ih (fun e p => first e (x::p))
    | some c =>
      cases c with
      | stop _ => simp [handleCut,hit]
      | resume _ q => simpa only [List.cons_append,handleCut,hit,Bool.false_eq_true,ite_false] using
          first_follow first q b pre mid t

private theorem first_stack (empty : R a → False) (s : Stack (OpenFrame A R) X Y) (sh : Shallow s) :
    First a (install s (fun _ _ => true)) := by
  induction s with
  | done => exact fun _ _ _ _ => rfl
  | push f tail ih =>
    cases f with
    | bind q => exact first_follow (ih sh) q
    | delimiter m h => cases m with
      | deep => exact sh.elim
      | shallow => exact first_handle empty h (ih sh)

variable [DecidableEq A]
private abbrev admit (s : TestStack R X Y) (w : List A) (b : Boundary) :=
  install s (fun _ _ => true) (w.map some) b

/-- Later copies of the same withdrawal cannot affect a shallow installation
    once the first copy has been seen. The boundary may still be pending. -/
theorem omit_later (empty : R a → False) (s : TestStack R X Y) (sh : Shallow s) (pre t : List A) (b : Boundary) :
    install s (fun _ _ => true) ((pre ++ a::t).map some) b =
      install s (fun _ _ => true) ((pre ++ a::t.filter (· != a)).map some) b := by
  suffices ∀ mid, admit s (pre ++ a::(mid ++ t)) b = admit s (pre ++ a::(mid ++ t.filter (· != a))) b
    from this []
  intro mid
  induction t generalizing mid with
  | nil => rfl
  | cons x t ih =>
    by_cases eq : x = a
    · subst x
      have one := first_stack (R := Reply R) (a := some a) empty s sh b (pre.map some) (mid.map some) (t.map some)
      simpa [admit,List.map_append] using one.trans (by simpa [admit,List.map_append] using ih mid)
    · simpa [eq,List.append_assoc] using ih (mid ++ [x])

/-- A request can be observed as soon as it appears. A supplied reply allows
    the test to continue. After a withdrawal, later tests can hide that label. -/
def requirements (reply : (a : A) → Option (R a)) : List A → Boundary → List (PathTest R)
  | [], .pending => []
  | [], .returned => [.first none]
  | a::w, b => .first (some a) :: (match reply a with
    | some r => (requirements reply w b).map (.answer a r)
    | none => (requirements reply (w.filter (· != a)) b).map (.ignoreLabel a))
termination_by w _ => w.length
decreasing_by all_goals simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem detects_own (reply : (a : A) → Option (R a)) (w : List A) (b : Boundary) (t : PathTest R)
    (mem : t ∈ requirements reply w b) : t.detectsAt w b = true := by
  cases w with
  | nil =>
    cases b with
    | pending => simp [requirements] at mem
    | returned =>
      obtain rfl : t = .first none := by simpa [requirements] using mem
      rfl
  | cons a w =>
    rw [requirements] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · cases e : reply a with
      | some r =>
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (e ▸ mem)
        simp [detects_own reply w b t ht]
      | none =>
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (e ▸ mem)
        simpa using detects_own reply (w.filter (· != a)) b t ht
termination_by w.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Each requirement may use a different alternative and a different boundary. -/
private theorem covered (reply : (a : A) → Option (R a)) (s : TestStack R X Y) (sh : Shallow s)
    (w pre : List A) (b : Boundary) (cl : MixedReplies.Classified reply w)
    (root : admit s pre .pending = true)
    (supports : ∀ t ∈ requirements reply w b, ∃ v e, t.detectsAt v e = true ∧ admit s (pre ++ v) e = true) :
    admit s (pre ++ w) b = true := by
  cases w with
  | nil =>
    cases b with
    | pending => simpa using root
    | returned =>
      obtain ⟨v,e,hit,yes⟩ := supports (.first none) (by simp [requirements])
      cases e <;> cases v <;> simp_all
  | cons a w =>
    obtain ⟨v,e,head,yes⟩ := supports (.first (some a)) (by simp [requirements])
    obtain ⟨u,rfl⟩ : ∃ u, v = a::u := by
      cases v with
      | nil => simp at head
      | cons x u => exact ⟨u,by simpa using head⟩
    have first : admit s (pre ++ [a]) .pending = true := by
      apply install_closed s (k := fun _ _ => true) (by intro _ _ _ _; rfl) _ (u.map some) e
      simpa [admit,List.map_append] using yes
    cases offered : reply a with
    | some r =>
      rw [show pre ++ a::w = (pre ++ [a]) ++ w by simp]
      apply covered reply s sh w (pre ++ [a]) b (fun x hx => cl x (List.mem_cons_of_mem _ hx)) first
      intro t ht
      obtain ⟨v,d,hit,ok⟩ := supports (.answer a r t) (by simp [requirements,offered,ht])
      cases v with
      | nil => simp at hit
      | cons x v =>
        obtain ⟨rfl,ht⟩ : x = a ∧ t.detectsAt v d = true := by simpa using hit
        exact ⟨v,d,ht,by simpa using ok⟩
    | none =>
      have empty := cl a (by simp) offered
      have filtered : admit s (pre ++ a::w) b = admit s (pre ++ a::w.filter (· != a)) b :=
        omit_later empty s sh pre w b
      rw [filtered]
      rw [show pre ++ a::(w.filter (· != a)) = (pre ++ [a]) ++ (w.filter (· != a)) by simp]
      apply covered reply s sh _ (pre ++ [a]) b
        (fun x hx => cl x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)) first
      intro t ht
      obtain ⟨v,d,hit,ok⟩ := supports (.ignoreLabel a t) (by simp [requirements,offered,ht])
      have inserted := splice (R := Reply R) (a := some a) empty s sh (pre.map some) (v.map some) d
        (by simpa [admit,List.map_append] using first) (by simpa [admit,List.map_append] using ok)
      have keep : admit s (pre ++ a::v) d = true := by simpa [admit,List.map_append] using inserted
      exact ⟨_,d,by simpa using hit,by simpa [admit,List.map_append] using (omit_later empty s sh pre v d).symm.trans keep⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

def Matches (p : Source A) (t : PathTest R) : Prop := ∃ w b, p.cut w b ∧ t.detectsAt w b = true

theorem installation (p : Source A) (t : PathTest R) :
    Allows p (t.stack (X := Unit)) ↔ p.permits ∧ ¬Matches p t := by
  simp only [Allows,PathTest.realizesAt,Bool.not_eq_true',Matches,not_exists,not_and,Bool.not_eq_true]

omit [DecidableEq A] in
def Preserves (p q : Source A) (R : A → Type) : Prop :=
  ∀ {Y : Type} (s : TestStack R Unit Y), Shallow s → Allows p s → Allows q s

omit [DecidableEq A] in
private theorem at_root (s : TestStack R X Y) : admit s [] .pending = true := by
  induction s with
  | done => rfl
  | push f tail ih => cases f <;> exact ih

/-- All finite shallow clients preserve ordinary discard exactly when the
    old source witnesses each required path observation. Only changed cuts
    need evidence that a request with no supplied reply has an empty type. -/
theorem exact (reply : (a : A) → Option (R a)) (p q : Source A)
    (classified : ∀ w b, q.cut w b → ¬p.cut w b → MixedReplies.Classified reply w) :
    Preserves p q R ↔ (p.permits → q.permits) ∧
      (p.permits → ∀ w b, q.cut w b → ∀ t ∈ requirements reply w b, Matches p t) := by
  constructor
  · intro all
    constructor
    · intro hp
      exact (all (.done : TestStack R Unit Unit) trivial ⟨hp,fun _ _ _ => rfl⟩).1
    · intro hp w b hw t ht
      apply Classical.byContradiction
      intro miss
      have old := (installation p t).mpr ⟨hp,miss⟩
      exact ((installation q t).mp (all t.stack t.shallow old)).2 ⟨w,b,hw,detects_own reply w b t ht⟩
  · rintro ⟨perm,support⟩ _ s sh old
    refine ⟨perm old.1,?_⟩
    intro w b hw
    by_cases seen : p.cut w b
    · exact old.2 _ _ seen
    · apply covered reply s sh w [] b (classified w b hw seen) (at_root s)
      intro t ht
      obtain ⟨v,e,hv,hit⟩ := support old.1 w b hw t ht
      exact ⟨v,e,hit,old.2 _ _ hv⟩

end Koto.OpenHandler.Discard.Recursive.ShallowCuts
