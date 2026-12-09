import Proof.CallbackGraphSearch

/-! A deep receiver can owe a close after a resumed request even while the original
    callback is pending. Its graph test records whether that resumption has exited. -/

namespace Koto.OpenHandler.Discard.Recursive
open SavedStack (Stack OpenFrame)

namespace ResumedClose
variable {A : Type} [DecidableEq A]

/-- Supply a reply at `review` and close after resumption. A distinct `stop` exits
    the delimited computation. Other operations are forwarded. -/
structure Probe (A : Type) where
  review : A
  stop : Option A
  deriving DecidableEq, Repr

/-- A review receives its reply even when the same name was selected as a stop. -/
def stops (p : Probe A) (a : A) := a != p.review && p.stop == some a

private def clause {R : A → Type} (p : Probe A) (r : R p.review) :
    Handler (Option A) (Reply R) Unit Unit Unit where
  onReturn := .ret id
  clause
    | none => none
    | some a => if h : p.review = a then some (.resume (h ▸ r) (.act (fun _ => .close) (.ret id)))
      else if p.stop == some a then some (.stop ()) else none

def stack {R : A → Type} (p : Probe A) (r : R p.review) : TestStack R Unit Unit :=
  .push (.delimiter .deep (clause p r)) .done

inductive Phase where | idle | resumed | due
  deriving DecidableEq, Repr

def step (p : Probe A) : Phase → A → Phase
  | .idle, a => if a == p.review then .resumed else .idle
  | .resumed, a => if stops p a then .due else .resumed
  | .due, _ => .due

def owes : Phase → Boundary → Bool
  | .idle, _ => false
  | .resumed, b => b == .returned
  | .due, _ => true

/-- The two observable boundaries distinguish every pair of phases. -/
theorem phase_eq_iff (x y : Phase) :
    x = y ↔ ∀ b, owes x b = owes y b := by
  constructor
  · rintro rfl _; rfl
  · intro h
    have wait := h .pending
    have ret := h .returned
    cases x <;> cases y <;> first | rfl | contradiction

/-- A review followed by a distinct stop realizes all three phases. -/
theorem phases_reachable (p : Probe A) (a : A) (st : p.stop = some a) (ne : a ≠ p.review) :
    ∀ x : Phase, ∃ w : List A, w.foldl (step p) .idle = x := by
  intro x
  cases x with
  | idle => exact ⟨[],rfl⟩
  | resumed => exact ⟨[p.review],by simp [step]⟩
  | due => exact ⟨[p.review,a],by simp [step,stops,st,ne]⟩

private def exitAt (p : Probe A) (w : List A) (b : Boundary) := if w.any (stops p) then .returned else b

private theorem due_fold (p : Probe A) (w : List A) : w.foldl (step p) .due = .due := by
  induction w with | nil => rfl | cons _ _ ih => exact ih

private theorem resumed_fold (p : Probe A) (w : List A) (b : Boundary) :
    owes (w.foldl (step p) .resumed) b = (exitAt p w b == .returned) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases h : stops p x <;> simp [step,exitAt,h,owes,due_fold] at ih ⊢ <;> assumption

theorem resumed_exit (p : Probe A) (w : List A) (b : Boundary) :
    owes (w.foldl (step p) .resumed) b = (w.any (stops p) || b == .returned) := by
  rw [resumed_fold]
  cases h : w.any (stops p) <;> simp [exitAt,h]

private theorem quiet_when_pending (p : Probe A) (w : List A) (h : exitAt p w b = .pending) :
    owes (w.foldl (step p) .idle) b = false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have rest : exitAt p w b = .pending := by
      cases s : stops p x <;> simp_all [exitAt]
    by_cases eq : x = p.review
    · simp [step,eq,resumed_fold,rest]
    · simpa [step,eq] using ih rest

omit [DecidableEq A] in
private theorem followed {R : A → Type} (k : Boundary → Bool) :
    follow (.act (fun _ : Unit => .close) (.ret id) : Frames (Option A) (Reply R) Unit Unit) (fun _ b => k b) =
      fun _ b => (b == .pending) && k b := by
  funext w b
  cases b <;> rfl

private theorem handle {R : A → Type} (p : Probe A) (r : R p.review) (w : List A) (b : Boundary) (k : Boundary → Bool) :
    handleCut true (clause p r) (w.map some) (fun _ e => k e) b =
      (!owes (w.foldl (step p) .idle) b && k (exitAt p w b)) := by
  induction w generalizing k with
  | nil => cases b <;> rfl
  | cons a w ih =>
    by_cases rev : p.review = a
    · subst a
      have action : (clause p r).clause (some p.review) =
          some (.resume r (.act (fun _ => .close) (.ret id))) := by simp [clause]
      simp only [List.map_cons,handleCut,action,ite_true,followed]
      rw [ih]
      have skip : exitAt p (p.review :: w) b = exitAt p w b := by simp [exitAt,stops]
      simp only [List.foldl_cons,step,beq_self_eq_true,ite_true,resumed_fold,skip]
      cases out : exitAt p w b with
      | pending => simp [quiet_when_pending p w out]
      | returned => simp
    · have ne := Ne.symm rev
      cases st : p.stop == some a with
      | true =>
        change handleCut true (clause p r) (some a :: w.map some) (fun _ e => k e) b = _
        have action : (clause p r).clause (some a) = some (.stop ()) := by simp only [clause,dite_eq_right rev,st]; rfl
        simp only [handleCut,action,ite_true]
        rw [ih (fun _ => true)]
        simp [step,stops,ne,st,exitAt]
      | false =>
        change handleCut true (clause p r) (some a :: w.map some) (fun _ e => k e) b = _
        have action : (clause p r).clause (some a) = none := by simp only [clause,dite_eq_right rev,st]; rfl
        simp only [handleCut,action]
        simpa [step,stops,ne,st,exitAt] using ih k

theorem stack_exact {R : A → Type} (p : Probe A) (r : R p.review) (w : List A) (b : Boundary) :
    install (stack p r) (fun _ _ => true) (w.map some) b = !owes (w.foldl (step p) .idle) b := by
  simpa [stack,install,reinstalls] using handle p r w b (fun _ => true)

private def phases : Enumeration Phase := ⟨[.idle,.resumed,.due],by intro s; cases s <;> decide⟩

private def advance (g : Graph A Q) (p : Probe A) (s : Phase × Option Q) (a : A) :=
  (step p s.1 a,g.step s.2 a)

private theorem run (g : Graph A Q) (p : Probe A) (s : Phase) (q : Option Q) (w : List A) :
    w.foldl (advance g p) (s,q) = (w.foldl (step p) s,w.foldl g.step q) := by
  induction w generalizing s q with
  | nil => rfl
  | cons a w ih => exact ih _ _

/-- An access word where this receiver still owes its close, including an unfinished word. -/
def finding [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A) : Option (Search.Finding A) :=
  Search.inspect alphabet (phases.pair g.states.option) (advance g p) (.idle,some g.initial)
    (fun s b => g.visible s.2 b && owes s.1 b)

theorem finding_none [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A)
    {R : A → Type} (r : R p.review) : finding alphabet g p = none ↔ Allows g.source (stack p r) := by
  simp only [finding,Search.inspect_none,run,Allows,Graph.source,true_and,stack_exact]
  apply forall_congr'; intro w; apply forall_congr'; intro b
  change (_ && _) = false ↔ g.visible (w.foldl g.step (some g.initial)) b = true → _ = true
  cases g.visible (w.foldl g.step (some g.initial)) b <;> cases owes (w.foldl (step p) .idle) b <;> decide

theorem finding_some [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q) (p : Probe A)
    {R : A → Type} (r : R p.review) {d : Search.Finding A} (hit : finding alphabet g p = some d) :
    g.source.cut d.word d.boundary ∧ install (stack p r) (fun _ _ => true) (d.word.map some) d.boundary = false := by
  have yes := Search.inspect_some _ _ _ _ _ hit
  simpa [run,Graph.source,Graph.reached,stack_exact] using yes

def probes (alphabet : Enumeration A) :=
  alphabet.values.flatMap fun a => alphabet.option.values.map (fun z => Probe.mk a z)

omit [DecidableEq A] in
theorem mem_probes (alphabet : Enumeration A) (p : Probe A) : p ∈ probes alphabet :=
  List.mem_flatMap.mpr ⟨p.review,alphabet.covers _,List.mem_map.mpr ⟨p.stop,alphabet.option.covers _,rfl⟩⟩

variable [DecidableEq Q] [DecidableEq P] (alphabet : Enumeration A) (old : Graph A Q) (new : Graph A P)
variable {R : A → Type} (reply : (a : A) → Option (R a))

private def tryProbe (p : Probe A) : Option (Probe A × Search.Finding A) :=
  if (reply p.review).isSome && (finding alphabet old p).isNone then
    (finding alphabet new p).map (p,·)
  else none

/-- Select a typed receiver and return a failing access word in the replacement. -/
def difference := (probes alphabet).findSome? (tryProbe alphabet old new reply)

theorem difference_some {p : Probe A} {d : Search.Finding A}
    (hit : difference alphabet old new reply = some (p,d)) :
    ∃ r : R p.review, reply p.review = some r ∧ Allows old.source (stack p r) ∧
      new.source.cut d.word d.boundary ∧ install (stack p r) (fun _ _ => true) (d.word.map some) d.boundary = false := by
  obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some hit
  unfold tryProbe at found
  split at found
  · rename_i yes
    obtain ⟨r,sup⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp yes).1
    obtain ⟨cut,bad,eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ⟨r,sup,(finding_none alphabet old p r).mp (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp yes).2),
      finding_some alphabet new p r bad⟩
  · contradiction

theorem difference_none : difference alphabet old new reply = none ↔
    ∀ (p : Probe A) (r : R p.review), reply p.review = some r → Allows old.source (stack p r) → Allows new.source (stack p r) := by
  constructor
  · intro clear p r supplied before
    have no := List.findSome?_eq_none_iff.mp clear p (mem_probes alphabet p)
    have first := (finding_none alphabet old p r).mpr before
    apply (finding_none alphabet new p r).mp
    simpa [tryProbe,supplied,first] using no
  · intro all
    cases e : difference alphabet old new reply with
    | none => rfl
    | some pair =>
      obtain ⟨p,d⟩ := pair
      obtain ⟨r,sup,before,visible,bad⟩ := difference_some _ _ _ _ e
      rw [(all p r sup before).2 _ _ visible] at bad
      contradiction

end ResumedClose
end Koto.OpenHandler.Discard.Recursive
