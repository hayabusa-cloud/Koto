import Proof.Retirement

/-! A release needs a prefix length from each foreign lane that lent the resource.
Each required prefix depends only on that lane's word and the loan inventory. -/

namespace Koto.Lifetime

open Sequence (Resource)

def Reached (cut : Option Nat) (length : Nat) : Prop :=
  ∃ n, cut = some n ∧ n ≤ length

/-- The shortest prefix containing every required event. A missing event gives `none`. -/
private def firstCover (needed word : List Event) : Option Nat :=
  match word with
  | [] => if needed = [] then some 0 else none
  | e :: rest =>
    if needed = [] then some 0
    else (firstCover (needed.filter (· != e)) rest).map Nat.succ

private theorem reached_succ (cut : Option Nat) (length : Nat) :
    Reached (cut.map Nat.succ) (length + 1) ↔ Reached cut length := by
  cases cut <;> simp [Reached]

private theorem firstCover_spec (needed word : List Event) (i : Nat) :
    Reached (firstCover needed word) i ↔ ∀ e ∈ needed, e ∈ word.take i := by
  induction word generalizing needed i with
  | nil =>
    cases needed with
    | nil => simp [firstCover, Reached]
    | cons head tail =>
      simp [firstCover, Reached]
      exact ⟨head, fun ne => False.elim (ne rfl)⟩
  | cons e rest ih =>
    cases needed with
    | nil => simp [firstCover, Reached]
    | cons head tail =>
      cases i with
      | zero =>
        cases eq : firstCover ((head :: tail).filter (· != e)) rest <;>
          simp [firstCover, eq, Reached] <;> exact ⟨head, fun ne => False.elim (ne rfl)⟩
      | succ i =>
        simp only [firstCover, List.cons_ne_nil, ↓reduceIte, reached_succ, ih,
          List.take_succ_cons, List.mem_filter, bne_iff_ne, List.mem_cons]
        grind

private def terminalNeeded (loans : Loans) (r : Resource) : Event → Option Event
  | .admit q => if r ∈ loans q then some (.cqe q false) else none
  | _ => none

def releaseCut (loans : Loans) (r : Resource) (lane : List Event) : Option Nat :=
  firstCover (lane.filterMap (terminalNeeded loans r)) lane

/-- Reaching the derived cut is equivalent to seeing every required keyed terminal.
This characterizes both the least sufficient count and an impossible release. -/
theorem releaseCut_spec (loans : Loans) (r : Resource) (lane : List Event) (i : Nat) :
    Reached (releaseCut loans r lane) i ↔
      ∀ q, .admit q ∈ lane → r ∈ loans q → .cqe q false ∈ lane.take i := by
  rw [releaseCut, firstCover_spec]
  constructor
  · intro all q admitted loan
    exact all _ (List.mem_filterMap.mpr ⟨.admit q, admitted, by simp [terminalNeeded, loan]⟩)
  · intro all e member
    obtain ⟨a, present, needed⟩ := List.mem_filterMap.mp member
    cases a with
    | admit q =>
      by_cases loan : r ∈ loans q
      · simp [terminalNeeded, loan] at needed
        subst e
        exact all q present loan
      · simp [terminalNeeded, loan] at needed
    | _ => simp [terminalNeeded] at needed

theorem releaseCut_zero_iff (loans : Loans) (r : Resource) (lane : List Event) :
    releaseCut loans r lane = some 0 ↔ ∀ q, .admit q ∈ lane → r ∉ loans q := by
  simpa [Reached] using releaseCut_spec loans r lane 0

theorem releaseCut_none_iff (loans : Loans) (r : Resource) (lane : List Event) :
    releaseCut loans r lane = none ↔
      ∃ q, .admit q ∈ lane ∧ r ∈ loans q ∧ .cqe q false ∉ lane := by
  constructor
  · intro absent
    apply Classical.byContradiction
    intro noWitness
    have reached := (releaseCut_spec loans r lane lane.length).2 (by
      simp only [List.take_length]
      grind)
    simp [Reached, absent] at reached
  · rintro ⟨q, admitted, loan, missing⟩
    cases cut : releaseCut loans r lane with
    | none => rfl
    | some n =>
      have found := (releaseCut_spec loans r lane n).1 ⟨n, cut, Nat.le_refl _⟩ q admitted loan
      exact False.elim (missing ((List.take_sublist _ _).subset found))

/-- If an unannounced future admission can borrow the resource, the observed
foreign prefix alone cannot decide its exact release gate for every legal continuation. -/
theorem no_exact_unsealed_release (loans : Loans) (r : Resource) (q : Key)
    (borrows : r ∈ loans q) :
    ¬ ∃ judge : List Event → Bool, ∀ seen future : List Event,
      Accepted loans (seen ++ future) →
        (judge seen = true ↔ Reached (releaseCut loans r (seen ++ future)) seen.length) := by
  rintro ⟨judge, correct⟩
  have empty : Accepted loans [] := ⟨{}, rfl⟩
  have yes : judge [] = true := (correct [] [] empty).2 (by
    apply (releaseCut_spec _ _ _ _).2
    simp)
  have later : Accepted loans [.admit q, .cqe q false] := by
    refine ⟨_, execute_iff.mpr (.cons (.admit (by simp) (by simp)) (.cons (.cqe ?_) .nil))⟩
    exact List.mem_cons_self
  have ready := (correct [] [.admit q, .cqe q false] later).1 yes
  have early := (releaseCut_spec _ _ _ _).1 ready q (by simp) borrows
  simp at early

/-- All events for a full key have one owner. Retirement of a resource has one owner. -/
structure Owners (Lane : Type u) where
  request : Key → Lane
  retirement : Resource → Lane

variable {Lane : Type u}

def Owners.role (o : Owners Lane) : Event → Lane
  | .admit q | .result q | .cancel q | .cqe q _ => o.request q
  | .release r => o.retirement r

variable [DecidableEq Lane]

def Owners.project (o : Owners Lane) (side : Lane) (word : List Event) : List Event :=
  word.filter fun e => decide (o.role e = side)

private theorem Owners.mem_project (o : Owners Lane) (b : Lane) (w : List Event) (e : Event) :
    e ∈ o.project b w ↔ e ∈ w ∧ o.role e = b := by
  simp [Owners.project]

private theorem Owners.project_at (o : Owners Lane) {w past e rest b}
    (split : w = past ++ e :: rest) (owner : o.role e = b) :
    o.project b w = o.project b past ++ e :: o.project b rest := by
  simp [split, Owners.project, owner]

private theorem Owners.guard_project (o : Owners Lane) (past : List Event) (e : Event) :
    LocalGuard (o.project (o.role e) past) e ↔ LocalGuard past e := by
  cases e <;> simp [LocalGuard, Owners.mem_project, Owners.role]

private theorem Owners.lift_split (o : Owners Lane) (b : Lane) {w kept e tail}
    (split : o.project b w = kept ++ e :: tail) :
    ∃ past rest, w = past ++ e :: rest ∧ o.project b past = kept ∧
      o.project b rest = tail ∧ o.role e = b := by
  induction w generalizing kept with
  | nil => cases kept <;> simp [Owners.project] at split
  | cons x xs ih =>
    by_cases keep : o.role x = b
    · have consEq : x :: o.project b xs = kept ++ e :: tail := by
        simpa [Owners.project, keep] using split
      cases kept with
      | nil =>
        obtain ⟨rfl, eq⟩ := List.cons.inj consEq
        exact ⟨[], xs, rfl, rfl, eq, keep⟩
      | cons y ys =>
        obtain ⟨rfl, eq⟩ := List.cons.inj consEq
        obtain ⟨past, rest, pos, l, r, owner⟩ := ih eq
        exact ⟨x :: past, rest, by simp [pos],
          by simpa [Owners.project, keep] using l, r, owner⟩
    · have eq : o.project b xs = kept ++ e :: tail := by
        simpa [Owners.project, keep] using split
      obtain ⟨past, rest, pos, l, r, owner⟩ := ih eq
      exact ⟨x :: past, rest, by simp [pos], by simpa [Owners.project, keep] using l, r, owner⟩

/-- Projection of an accepted execution discharges local trace acceptance. -/
theorem Accepted.project {loans word} (accepted : Accepted loans word) (o : Owners Lane)
    (b : Lane) : Accepted loans (o.project b word) := by
  obtain ⟨shape, fences⟩ := (accepted_iff_order loans word).1 accepted
  apply (accepted_iff_order _ _).2
  constructor
  · intro kept e tail split
    obtain ⟨past, rest, pos, pre, _, owner⟩ := o.lift_split b split
    have legal := (o.guard_project past e).2 (shape past e rest pos)
    simpa [owner, pre] using legal
  · intro kept r tail split q borrowed loan
    obtain ⟨past, rest, pos, pre, _, _⟩ := o.lift_split b split
    obtain ⟨admitted, owner⟩ := (o.mem_project _ _ _).1 borrowed
    rw [← pre]
    exact (o.mem_project _ _ _).2 ⟨fences past r rest pos q admitted loan, owner⟩

private theorem Owners.cut_at (o : Owners Lane) (loans : Loans) (b : Lane) {w past r rest}
    (split : w = past ++ .release r :: rest) :
    Reached (releaseCut loans r (o.project b w)) (o.project b past).length ↔
      ∀ q, .admit q ∈ w → o.request q = b → r ∈ loans q → .cqe q false ∈ past := by
  have pre : (o.project b w).take (o.project b past).length = o.project b past := by
    simp only [split, Owners.project, List.filter_append, List.take_left]
  rw [releaseCut_spec, pre]
  simp only [Owners.mem_project, Owners.role]
  grind

/-- A complete interleaving supplies the number of foreign events before each release. -/
def ForeignCuts (loans : Loans) (o : Owners Lane) (word : List Event) : Prop :=
  ∀ past r rest, word = past ++ .release r :: rest →
    ∀ foreign, foreign ≠ o.retirement r →
      Reached (releaseCut loans r (o.project foreign word)) (o.project foreign past).length

/-- For independently admitted local words, the foreign cuts are necessary
and sufficient for this interleaving to execute in the original ledger. -/
theorem accepted_iff_foreignCuts (loans : Loans) (o : Owners Lane) (word : List Event)
    (checked : ∀ b, Accepted loans (o.project b word)) :
    Accepted loans word ↔ ForeignCuts loans o word := by
  constructor
  · intro accepted past r rest split foreign _
    apply (o.cut_at loans _ split).2
    intro q admitted _ loan
    exact ((accepted_iff_order loans word).1 accepted).2 past r rest split q admitted loan
  · intro cuts
    apply (accepted_iff_order loans word).2
    constructor
    · intro past e rest split
      have shape := ((accepted_iff_order _ _).1 (checked (o.role e))).1
      exact (o.guard_project past e).1 (shape _ e _ (o.project_at split rfl))
    · intro past r rest split q admitted loan
      by_cases same : o.request q = o.retirement r
      · have localFences := ((accepted_iff_order _ _).1 (checked (o.retirement r))).2
        have member := (o.mem_project _ word (.admit q)).2 ⟨admitted, same⟩
        have terminal := localFences _ r _ (o.project_at split rfl) q member loan
        exact ((o.mem_project _ past _).1 terminal).1
      · exact (o.cut_at loans _ split).1 (cuts past r rest split (o.request q) same)
          q admitted rfl loan

/-- An arbitrary partition of keys and retirements gives an exact decomposition
of the original acceptance judgment, including rejection of an invalid local word. -/
theorem accepted_iff_composition (loans : Loans) (o : Owners Lane) (word : List Event) :
    Accepted loans word ↔
      (∀ b, Accepted loans (o.project b word)) ∧ ForeignCuts loans o word := by
  constructor
  · intro accepted
    have locals := accepted.project o
    exact ⟨locals, (accepted_iff_foreignCuts loans o word locals).1 accepted⟩
  · rintro ⟨locals, cuts⟩
    exact (accepted_iff_foreignCuts loans o word locals).2 cuts

end Koto.Lifetime
