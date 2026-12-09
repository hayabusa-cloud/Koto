import Proof.CallbackExit

/-! A sequence of shallow replies can postpone a deep close until a selected
    occurrence of a request. A later stop or a real return makes the close due. -/

namespace Koto.OpenHandler.Discard.Recursive.ReviewDepth
open ResumedClose (Probe)
variable {A : Type} [DecidableEq A] {R : A → Type}

private def quiet (p : Probe A) (r : R p.review) : Handler (Option A) (Reply R) Unit Unit Unit where
  onReturn := .ret id
  clause
    | none => none
    | some a => if h : p.review = a then some (.resume (h ▸ r) (.ret id)) else none

/-- Answer the first `skip` reviews quietly. Each later review owes a close
    after its resumption exits. All replies use the supplied typed value. -/
def stack (p : Probe A) (r : R p.review) : Nat → TestStack R Unit Unit
  | 0 => ResumedClose.stack p r
  | n+1 => .push (.delimiter .shallow (quiet p r)) (stack p r n)

/-- A cut exposes an exit after at least `n` reviews. With zero reviews left
    to find, any later stop or the producer's normal return suffices. -/
def exposed (p : Probe A) : Nat → List A → Boundary → Bool
  | 0,w,b => w.any (ResumedClose.stops p) || b == .returned
  | _+1,[],_ => false
  | n+1,a::w,b => if a == p.review then exposed p n w b else exposed p (n+1) w b
termination_by structural _ w _ => w

private theorem quiet_word (p : Probe A) (r : R p.review) (w : List A) (b : Boundary) (k : Observer (Option A)) :
    handleCut false (quiet p r) (w.map some) k b = k ((w.erase p.review).map some) b := by
  induction w generalizing k with
  | nil => cases b <;> rfl
  | cons a w ih =>
    by_cases same : p.review = a
    · subst a
      cases b <;> simp [handleCut,quiet,follow,test]
    · simpa [handleCut,quiet,same,List.erase_cons_head,Ne.symm same] using ih (fun u e => k (some a::u) e)

private theorem first (p : Probe A) (w : List A) (b : Boundary) :
    exposed p 1 w b = ResumedClose.owes (w.foldl (ResumedClose.step p) .idle) b := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w ih =>
    by_cases same : a = p.review
    · simp [exposed,same,ResumedClose.step,ResumedClose.resumed_exit]
    · simpa [exposed,same,ResumedClose.step] using ih

private theorem erase_first (p : Probe A) (n : Nat) (w : List A) (b : Boundary) :
    exposed p (n+2) w b = exposed p (n+1) (w.erase p.review) b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases same : a = p.review
    · simp [exposed,same]
    · simpa [exposed,List.erase_cons_head,same] using ih

theorem stack_exact (p : Probe A) (r : R p.review) (skip : Nat) (w : List A) (b : Boundary) :
    install (stack p r skip) (fun _ _ => true) (w.map some) b = !exposed p (skip+1) w b := by
  induction skip generalizing w with
  | zero => rw [first,stack,ResumedClose.stack_exact]
  | succ n ih =>
    simpa only [stack,install,reinstalls,quiet_word,← erase_first] using ih (w.erase p.review)

theorem lower (p : Probe A) (n : Nat) (w : List A) (b : Boundary) :
    exposed p (n+1) w b = true → exposed p n w b = true := by
  induction w generalizing n with
  | nil => simp [exposed]
  | cons a w ih =>
    cases n with
    | zero =>
      have keep : exposed p 0 w b = true → exposed p 0 (a::w) b = true := by
        simp [exposed,Bool.or_assoc]; grind
      cases h : a == p.review <;> simp only [exposed,h,Bool.false_eq_true,ite_false,ite_true]
      · exact fun yes => keep (ih 0 yes)
      · simpa only [exposed] using keep
    | succ n =>
      cases h : a == p.review <;> simp only [exposed,h,Bool.false_eq_true,ite_false,ite_true]
      · exact ih (n+1)
      · exact ih n

private def tick (p : Probe A) : Option (Fin (limit+1)) → A → Option (Fin (limit+1))
  | none,_ => none
  | some i,a =>
    if i.val = 0 then if ResumedClose.stops p a then none else some i
    else if a == p.review then some ⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ else some i

private def due : Option (Fin (limit+1)) → Boundary → Bool
  | none,_ => true
  | some i,b => i.val == 0 && b == .returned

private theorem counted (p : Probe A) (s : Option (Fin (limit+1))) (w : List A) (b : Boundary) :
    due (w.foldl (tick p) s) b = s.elim true (fun i => exposed p i.val w b) := by
  induction w generalizing s with
  | nil =>
    cases s with
    | none => rfl
    | some i => obtain ⟨n,h⟩ := i; cases n <;> simp [due,exposed]
  | cons a w ih =>
    rw [List.foldl_cons,ih]
    cases s with
    | none => rfl
    | some i =>
      obtain ⟨n,h⟩ := i
      cases n with
      | zero => cases e : ResumedClose.stops p a <;> simp [tick,e,exposed]
      | succ n => cases e : a == p.review <;> simp [tick,e,exposed]

/-- A path from the given state exposes an exit after at least `n` reviews. -/
def Possible (g : Graph A Q) (p : Probe A) (n : Nat) (q : Q) : Prop :=
  ∃ w b, g.visible (w.foldl g.step (some q)) b = true ∧ exposed p n w b = true

theorem allows_iff (g : Graph A Q) (p : Probe A) (r : R p.review) (skip : Nat) :
    Allows g.source (stack p r skip) ↔ ¬Possible g p (skip+1) g.initial := by
  simp only [Allows,Graph.source,Graph.reached,true_and,stack_exact,Possible,Bool.not_eq_true',
    not_exists,not_and,Bool.not_eq_true]

private def advance (g : Graph A Q) (p : Probe A) (s : Option Q × Option (Fin (limit+1))) (a : A) :=
  (g.step s.1 a,tick p s.2 a)

private theorem run (g : Graph A Q) (p : Probe A) (q : Option Q) (s : Option (Fin (limit+1))) (w : List A) :
    w.foldl (advance g p) (q,s) = (w.foldl g.step q,w.foldl (tick p) s) := by
  induction w generalizing q s with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

private def counts (limit : Nat) : Enumeration (Option (Fin (limit+1))) :=
  (⟨List.finRange _,List.mem_finRange⟩ : Enumeration (Fin (limit+1))).option

/-- Find a cut with at least `n` reviews before a stop or return. Zero asks
    whether such an exit exists even without a preceding review. -/
def findingAt [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) (n : Nat) : Option (Search.Finding A) :=
  Search.inspect alphabet (g.states.option.pair (counts n)) (advance g p)
    (some g.initial,some ⟨n,Nat.lt_succ_self _⟩) (fun s b => g.visible s.1 b && due s.2 b)

theorem findingAt_none [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) (n : Nat) :
    findingAt alphabet g p n = none ↔ ¬Possible g p n g.initial := by
  simp only [findingAt,Search.inspect_none,run,counted,Option.elim_some,Possible,not_exists,not_and,Bool.not_eq_true]
  apply forall_congr'; intro w; apply forall_congr'; intro b
  cases g.visible (w.foldl g.step (some g.initial)) b <;> cases exposed p n w b <;> decide

/-- The first `skip` reviews have quiet replies. The next review can owe a close. -/
def finding [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) (skip : Nat) : Option (Search.Finding A) :=
  findingAt alphabet g p (skip+1)

theorem finding_none [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) (skip : Nat) :
    finding alphabet g p skip = none ↔ ¬Possible g p (skip+1) g.initial :=
  findingAt_none alphabet g p (skip+1)

theorem finding_some [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) (skip : Nat)
    (r : R p.review) {d : Search.Finding A} (hit : finding alphabet g p skip = some d) :
    g.source.cut d.word d.boundary ∧ install (stack p r skip) (fun _ _ => true) (d.word.map some) d.boundary = false := by
  have yes := Search.inspect_some _ _ _ _ _ hit
  simpa [run,counted,Graph.source,Graph.reached,stack_exact] using yes

end Koto.OpenHandler.Discard.Recursive.ReviewDepth
