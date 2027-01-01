import Proof.Splice

/-! Compiling simultaneous endpoint effects to sparse operations.  The
state family is a specification of independent slots.  An operation names
one slot. Publication of the whole result is the host boundary. -/
namespace Koto.Weave

open Execution (State Event)

variable {P : Type} [DecidableEq P]

abbrev Op (P : Type) := P × Event

def project (p : P) : List (Op P) → List Event
  | [] => []
  | (q,e) :: ops => if q = p then e :: project p ops else project p ops

theorem project_append (p : P) (xs ys : List (Op P)) :
    project p (xs ++ ys) = project p xs ++ project p ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp only [List.cons_append, project, ih]; split <;> rfl

def put (s : P → State) (q : P) (next : State) (p : P) :=
  if q = p then next else s p

/-- Each instruction issues just the addressed transition. The visit log
records the slot accessed even for a poll that waits. -/
def issue (loans : P → Lifetime.Loans) (s : P → State) :
    List (Op P) → Option (List P × (P → State))
  | [] => some ([],s)
  | (q,e) :: xs =>
    (Execution.advance (loans q) (s q) e).bind fun next =>
      (issue loans (put s q next) xs).bind fun v => some (q :: v.1,v.2)

variable {loans : P → Lifetime.Loans} {s t : P → State} {xs ys : List (Op P)}
  {log : List P}

theorem exact_run : issue loans s xs = some (log,t) ↔
    log = xs.map Prod.fst ∧ ∀ p, Execution.Run (loans p) (s p) (project p xs) (t p) := by
  induction xs generalizing log s with
  | nil =>
    simp only [issue, Option.some.injEq, Prod.mk.injEq, List.map_nil, project,
      ← Execution.execute_iff, Execution.execute]
    exact ⟨fun ⟨eq,st⟩ => ⟨eq.symm, fun p => congrFun st p⟩,
      fun ⟨eq,st⟩ => ⟨eq.symm, funext st⟩⟩
  | cons a xs ih =>
    obtain ⟨q,e⟩ := a
    simp only [issue, Option.bind_eq_some_iff, List.map_cons]
    constructor
    · rintro ⟨next, step, ⟨rest,last⟩, run, ret⟩
      change some (q :: rest,last) = some (log,t) at ret
      cases ret
      obtain ⟨rfl,each⟩ := ih.mp run
      refine ⟨rfl, fun p => ?_⟩
      by_cases eq : q = p
      · subst p
        simp only [project, ↓reduceIte]
        exact .cons (Execution.advance_iff.mp step) (by simpa [put] using each q)
      · simpa [project, put, eq] using each p
    · rintro ⟨rfl,each⟩
      have head := each q
      simp only [project, ↓reduceIte] at head
      cases head with
      | @cons _ _ next _ _ step rest =>
        refine ⟨next, Execution.advance_iff.mpr step, (xs.map Prod.fst,t),
          ih.mpr ⟨rfl, fun p => ?_⟩, rfl⟩
        by_cases eq : q = p
        · subst p; simpa [put] using rest
        · simpa [put, project, eq] using each p

/-- Failure is reflected as well as preserved. -/
theorem reject : issue loans s xs = none ↔
    ∃ p, Execution.execute (loans p) (s p) (project p xs) = none := by
  classical
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    have each (p : P) : ∃ t, Execution.Run (loans p) (s p) (project p xs) t := by
      cases eq : Execution.execute (loans p) (s p) (project p xs) with
      | none => exact False.elim (no ⟨_,eq⟩)
      | some t => exact ⟨_,Execution.execute_iff.mp eq⟩
    have ok := (exact_run (loans := loans) (s := s) (xs := xs) (log := xs.map Prod.fst)
      (t := fun p => (each p).choose)).mpr ⟨rfl,fun p => (each p).choose_spec⟩
    rw [bad] at ok
    contradiction
  · rintro ⟨p,bad⟩
    cases eq : issue loans s xs with
    | none => rfl
    | some v =>
      obtain ⟨log,t⟩ := v
      rw [Execution.execute_iff.mpr ((exact_run.mp eq).2 p)] at bad
      contradiction

theorem reorder (same : ∀ p, project p xs = project p ys) :
    (issue loans s xs).map Prod.snd = (issue loans s ys).map Prod.snd := by
  cases eq : issue loans s xs with
  | none =>
    obtain ⟨p,bad⟩ := reject.mp eq
    rw [same] at bad
    rw [(reject (loans := loans) (s := s) (xs := ys)).mpr ⟨p,bad⟩]
  | some v =>
    obtain ⟨log,t⟩ := v
    have ok := (exact_run (loans := loans) (s := s) (xs := ys) (t := t) (log := ys.map Prod.fst)).mpr
      ⟨rfl,fun p => by rw [← same]; exact (exact_run.mp eq).2 p⟩
    rw [ok]
    rfl

variable {im : P → Splice.Image} {f : P → Splice.Frame}

/-- Every accepted sparse run has an indexed-code implementation at
every endpoint. Conversely, images can change independently, even between
a blocked poll and its retry. -/
theorem arrays : issue loans (fun p => Splice.view (im p) (f p)) xs =
      some (xs.map Prod.fst,t) ↔
    ∀ p, ∃ reads last g,
      Splice.Run (loans p) (im p) (f p) (project p xs) reads last g ∧
      Splice.view last g = t p ∧
      reads.length = ((project p xs).flatMap Event.observations).length := by
  rw [exact_run]
  constructor
  · intro ok p
    obtain ⟨reads,g,run,eq⟩ := Splice.realize (ok.2 p)
    exact ⟨reads,im p,g,run,eq,Splice.reads run⟩
  · intro ok
    refine ⟨rfl,fun p => ?_⟩
    obtain ⟨_,_,_,run,eq,_⟩ := ok p
    rw [← eq]
    exact Splice.simulation run

theorem safety {start : P → Sequence.State} {out : P → Sequence.Result}
    (typed : ∀ p, Sequence.check (Splice.view (im p) ⟨0,start p,{}⟩).source.program
      (start p) = some (out p))
    (run : issue loans (fun p => Splice.view (im p) ⟨0,start p,{}⟩) xs = some (log,t)) (p : P) :
    (t p).source.state.WF ∧ Sequence.Typed (t p).source.program (t p).source.state (out p) ∧
    Lifetime.Safe (loans p) (t p).lifetime ∧ Lifetime.WellFormed (t p).lifetime ∧
    Execution.Owned (loans p) (t p) :=
  Execution.checked_execution_preserves (typed p) ((exact_run.mp run).2 p)

end Koto.Weave
