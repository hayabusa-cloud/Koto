import Proof.PortSettlement
import Proof.PortTarget

/-! What must a worker know before the owner reports more completions?

    Fix the local word and the custody state. A test proposes a sequence of
    commits, then inspects the next offer, including a possible return.
    Rejected sequences are observable. The owner retains the full cursor.
    No new submission or other host event occurs during a test. -/
namespace Koto.Port.Cut.Handoff

abbrev Test := List (Option Nat)

def play (l : Lifetime.Loans) (c : Cursor) (vs : Test) :=
  run l c (vs.map fun v => Event.poll c.worker true v)

def offer (d : Direct) : List Nat :=
  match d.rest with
  | [] => []
  | a :: _ => (Target.fields a).map (Word.eval d.data)

def answer (l : Lifetime.Loans) (c : Cursor) (vs : Test) :=
  (play l c vs).map fun d => offer (erase d)

def ClearThrough (l : Lifetime.Loans) (b : Cursor) (ops : List Op) (n : Nat) : Prop :=
  ∀ r, gives r (ops.take n) → Lifetime.Clear l b.ledger r

private theorem shortens {l b ops i j} (ok : ClearThrough l b ops j) (le : i ≤ j) :
    ClearThrough l b ops i :=
  fun r h => ok r (Or.imp (fun p => List.take_subset_take_left ops le p)
    (fun p => List.take_subset_take_left ops le p) h)

-- A local poll examines just the rank. The linker's peer and ticket
-- checks are separate obligations for a joint run.
private def entries (vs : Test) : List Entry :=
  vs.map fun v => (⟨"",none,0⟩,v)

private theorem fits (l : Lifetime.Loans) (c : Cursor) (vs : Test) :
    (play l c vs).isSome ↔ vs.length ≤ (window l c.worker c (entries vs)).1 := by
  rw [window_iff]
  simp [entries, play, List.map_map, Function.comp_def, ← List.map_take]

private theorem admits (a b : Cursor) (l : Lifetime.Loans) (vs : Test) :
    (play l (rebind a b) vs).isSome ↔
      (play noLoans a vs).isSome ∧ ClearThrough l b a.rest vs.length := by
  rw [fits, fits]
  constructor
  · intro ok
    have back := (recheck_window ok noLoans a).mpr (by simp [Lifetime.Clear, noLoans])
    have same : rebind (rebind a b) a = a := rfl
    rw [same] at back
    exact ⟨back, (recheck_window back l b).mp ok⟩
  · exact fun ⟨old, clear⟩ => (recheck_window old l b).mpr clear

private theorem executed {l a vs d} (ok : play l a vs = some d) :
    execute (erase a) (vs.map fun v => (true,v)) = some (erase d) := by
  have same : attempts (vs.map fun v => Event.poll a.worker true v) =
      vs.map fun v => (true,v) := by
    clear ok
    induction vs <;> simp_all [attempts]
  simpa only [same] using direct ok

open scoped Classical in
/-- Changing the worker and physical loans can only hide an answer.
    Which tests disappear depends on their length, even for different
    histories and different future rank arguments. -/
theorem masked (a b : Cursor) (l : Lifetime.Loans) (vs : Test) :
    answer l (rebind a b) vs =
      if ClearThrough l b a.rest vs.length then answer noLoans a vs else none := by
  have h := admits a b l vs
  unfold answer
  cases orig : play noLoans a vs <;> cases next : play l (rebind a b) vs <;>
    simp [orig, next] at h ⊢
  · simp [h]
  · have equal := executed next
    rw [show erase (rebind a b) = erase a from rfl, executed orig] at equal
    rw [Option.some.inj equal]
    exact ⟨h,rfl⟩

/-- Request identities matter, including their generations. One request
    can borrow several slots, and a slot can have several borrowers. -/
def required (l : Lifetime.Loans) (b : Cursor) (ops : List Op) (k : Nat) :=
  b.ledger.live.filter fun q => (l q).any fun r =>
    decide (.release r ∈ ops.take k ∨ .delegate r ∈ ops.take k)

theorem completions (l b ops k done) :
    ClearThrough l (afterCompletions b done) ops k ↔ required l b ops k ⊆ done := by
  simp only [ClearThrough, Lifetime.Clear, afterCompletions, required, gives,
    List.subset_def, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  grind

variable {X R : Type}

/-- The old owner retains the inputs. At the new worker only the report,
    control position, custody state and subsequent poll arguments are known. -/
structure CutData (X : Type) where
  base : Cursor
  history : X → List Nat

def localAt (s : CutData X) (x : X) : Cursor := {s.base with data := s.history x}

def Sufficient (s : CutData X) (report : X → R) (l : Lifetime.Loans) (b : Cursor) : Prop :=
  ∀ x y, report x = report y → ∀ vs,
    answer l (rebind (localAt s x) b) vs = answer l (rebind (localAt s y) b) vs

def Gap (s : CutData X) (report : X → R) (k : Nat) : Prop :=
  ∃ x y vs, report x = report y ∧ List.length vs = k ∧
    answer noLoans (localAt s x) vs ≠ answer noLoans (localAt s y) vs

theorem insufficient_iff (s : CutData X) (report : X → R) (l b) :
    ¬ Sufficient s report l b ↔ ∃ k, Gap s report k ∧ ClearThrough l b s.base.rest k := by
  classical
  unfold Sufficient
  simp only [Classical.not_forall, exists_prop]
  constructor
  · rintro ⟨x,y,e,vs,h⟩
    rw [masked, masked, show (localAt s x).rest = s.base.rest from rfl,
      show (localAt s y).rest = s.base.rest from rfl] at h
    split at h
    · exact ⟨vs.length,⟨x,y,vs,e,rfl,h⟩,by assumption⟩
    · contradiction
  · rintro ⟨_,⟨x,y,vs,e,rfl,h⟩,free⟩
    refine ⟨x,y,e,vs,?_⟩
    simpa only [masked, localAt, ite_eq_left free] using h

/-- One separating depth decides every subset and order of completions.
    The right side can be tested without looking at any input ranks. -/
theorem first_exposure {s : CutData X} {report : X → R} {k}
    (gap : Gap s report k) (first : ∀ j, Gap s report j → k ≤ j)
    (l b done) :
    ¬ Sufficient s report l (afterCompletions b done) ↔
      required l b s.base.rest k ⊆ done := by
  rw [insufficient_iff, ← completions]
  exact ⟨fun ⟨j,g,ok⟩ => shortens ok (first j g), fun h => ⟨k,gap,h⟩⟩

/-- Enumerate only arguments a successful poll could have recorded.
    A send has one candidate, even for a large result type. -/
def choices (a : Cursor) : List (Option Nat) :=
  match a.rest with
  | .recv _ n _ :: _ => (List.range n).map some
  | .send _ _ _ w :: _ => [some (w.eval a.data)]
  | _ => [none]

private theorem step {a d v} (ok : poll noLoans a true v = some d) :
    v ∈ choices a ∧ d.worker = a.worker ∧ d.rest.length < a.rest.length := by
  cases top : a.rest with
  | nil => simp [poll,top] at ok
  | cons op rest =>
    cases op <;> cases v <;>
      simp [poll, choices, top, calls, guard, failure, relinquish, Lifetime.advance] at ok ⊢ <;>
      grind

def tests (a : Cursor) : Nat → List Test
  | 0 => [[]]
  | n+1 => (choices a).flatMap fun v =>
    match poll noLoans a true v with
    | none => []
    | some d => (tests d n).map (v :: ·)

private theorem length_eq {a n vs} (m : vs ∈ tests a n) : List.length vs = n := by
  induction n generalizing a vs with
  | zero => simp [tests] at m; simp [m]
  | succ n ih =>
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp m
    split at m
    · contradiction
    · obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp m
      simp [ih mem]

private theorem covers {a vs obs} (ok : answer noLoans a vs = some obs) :
    vs ∈ tests a vs.length ∧ vs.length ≤ a.rest.length := by
  induction vs generalizing a with
  | nil => simp [tests]
  | cons v vs ih =>
    cases p : poll noLoans a true v with
    | none => simp [answer, play, run, advance, p] at ok
    | some d =>
      obtain ⟨mem,w,lt⟩ := step p
      have h : answer noLoans d vs = some obs := by
        simpa [answer, play, run, advance, p, w] using ok
      obtain ⟨used,size⟩ := ih h
      refine ⟨List.mem_flatMap.mpr ⟨v,mem,?_⟩, by simp; omega⟩
      simp [p,used]

variable [DecidableEq R]

/-- A finite decoder can use any representative with the received label.
    This lookup is for answering tests and never installs another owner. -/
def decode (s : CutData X) (report : X → R) (xs : List X) (l b) (label : R) (vs : Test) :=
  (xs.find? fun x => decide (report x = label)).bind fun x =>
    answer l (rebind (localAt s x) b) vs

theorem decode_iff (s : CutData X) (report : X → R) {xs : List X} (all : ∀ x, x ∈ xs) (l b) :
    Sufficient s report l b ↔
      ∀ x vs, decode s report xs l b (report x) vs = answer l (rebind (localAt s x) b) vs := by
  constructor
  · intro ok x vs
    unfold decode
    cases h : xs.find? fun y => decide (report y = report x) with
    | some y =>
      have found := List.find?_some h
      exact ok y x (of_decide_eq_true found) vs
    | none => exact False.elim ((List.find?_eq_none.mp h x (all x)) (by simp))
  · intro works x y same vs
    rw [← works x vs, ← works y vs, same]

def separates (s : CutData X) (report : X → R) (xs : List X) (k : Nat) :=
  xs.any fun x => xs.any fun y => decide (report x = report y) &&
    (tests (localAt s x) k).any fun vs =>
      decide (answer noLoans (localAt s x) vs ≠ answer noLoans (localAt s y) vs)

omit [DecidableEq R] in
theorem gap_bound {s : CutData X} {report : X → R} {k} (g : Gap s report k) :
    k ≤ s.base.rest.length := by
  obtain ⟨x,y,vs,_,rfl,ne⟩ := g
  cases a : answer noLoans (localAt s x) vs with
  | some => exact (covers a).2
  | none =>
    cases b : answer noLoans (localAt s y) vs with
    | some => exact (covers b).2
    | none => exact False.elim (ne (a.trans b.symm))

theorem separates_iff (s : CutData X) (report : X → R) {xs : List X} (all : ∀ x, x ∈ xs) (k) :
    separates s report xs k ↔ Gap s report k := by
  simp only [separates, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, all, true_and]
  constructor
  · rintro ⟨x,y,e,vs,m,ne⟩
    exact ⟨x,y,vs,e,length_eq m,ne⟩
  · rintro ⟨x,y,vs,e,rfl,ne⟩
    cases a : answer noLoans (localAt s x) vs with
    | some => exact ⟨x,y,e,vs,(covers a).1,ne⟩
    | none =>
      cases b : answer noLoans (localAt s y) vs with
      | some => exact ⟨y,x,e.symm,vs,(covers b).1,Ne.symm ne⟩
      | none => exact False.elim (ne (a.trans b.symm))

def firstGap (s : CutData X) (report : X → R) (xs : List X) :=
  (List.range (s.base.rest.length + 1)).find? (separates s report xs)

/-- Analyze the inputs once. No enumeration of completion orders or
    subsets of requests is needed, even if a slot has many borrowers. -/
def exposes (s : CutData X) (report : X → R) (xs : List X)
    (l : Lifetime.Loans) (b : Cursor) :=
  (firstGap s report xs).map (required l b s.base.rest)

theorem exposes_iff (s : CutData X) (report : X → R) {xs : List X}
    (all : ∀ x, x ∈ xs) (l b done) :
    ¬ Sufficient s report l (afterCompletions b done) ↔
      ∃ keys, exposes s report xs l b = some keys ∧ keys ⊆ done := by
  unfold exposes
  cases h : firstGap s report xs with
  | none =>
    rw [insufficient_iff]
    simp only [firstGap, List.find?_eq_none, separates_iff s report all] at h
    simp only [Option.map_none, reduceCtorEq, false_and, exists_const, iff_false]
    rintro ⟨k,g,_⟩
    exact h k (List.mem_range.mpr (Nat.lt_succ_of_le (gap_bound g))) g
  | some k =>
    obtain ⟨g,_,min⟩ := List.find?_range_eq_some.mp h
    have first (j) (gap : Gap s report j) : k ≤ j := by
      apply Nat.le_of_not_gt
      intro smaller
      have no := min j smaller
      simp [(separates_iff s report all j).mpr gap] at no
    rw [first_exposure ((separates_iff s report all k).mp g) first]
    simp

theorem survives_all (s : CutData X) (report : X → R) {xs : List X}
    (all : ∀ x, x ∈ xs) (l b) :
    (∀ done, Sufficient s report l (afterCompletions b done)) ↔
      firstGap s report xs = none := by
  constructor
  · intro ok
    cases h : firstGap s report xs with
    | none => rfl
    | some k =>
      have bad := (exposes_iff s report all l b b.ledger.live).mpr
        ⟨required l b s.base.rest k,by simp [exposes,h],fun _ m => (List.mem_filter.mp m).1⟩
      exact False.elim (bad (ok _))
  · intro h done
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,e,_⟩ := (exposes_iff s report all l b done).mp bad
    simp [exposes,h] at e

end Koto.Port.Cut.Handoff
