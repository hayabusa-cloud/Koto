import Proof.EndpointBehavior
import Proof.LoanFrontier

/-! Two workers can have different pending programs and different views of old
    loans. Compare them using offers, returns and the states following each
    finite experiment on the coupled endpoint. -/
namespace Koto.HandoffObservation

open Branch (Program Typed)
open BranchExecution (Run)
open EndpointBehavior (normal)
open HandlerCut (Observes)
open Lifetime (Loans)

def Equivalent (left right : Loans) (s : Sequence.State) (life : Lifetime.State)
    (p q : Program) : Prop :=
  ∀ es f after ledger, Observes left ⟨⟨p,s⟩,life⟩ es f after ledger ↔
                       Observes right ⟨⟨q,s⟩,life⟩ es f after ledger

private theorem mem_normal (p : Program) (held : List Sequence.Resource) (r : Sequence.Resource) :
    r ∈ LoanFrontier.frontier held (normal p) ↔ r ∈ LoanFrontier.frontier held p := by
  induction p with
  | pure => rfl
  | seq a p ih =>
    cases a with
    | release x => by_cases blocked : x ∈ held <;> simp [normal, LoanFrontier.frontier, blocked, ih]
    | _ => exact ih
  | receive y n iy ino =>
    by_cases same : normal y = normal n
    · have both : r ∈ LoanFrontier.frontier held y ↔ r ∈ LoanFrontier.frontier held n := by
        simp only [← iy, ← ino, same]
      simp [normal, EndpointBehavior.choose, same, LoanFrontier.frontier, ino, both]
    · simp [normal, EndpointBehavior.choose, same, LoanFrontier.frontier, iy, ino]

private theorem rows_of_normal {held : List Sequence.Resource} {r} (code : normal p = normal q) :
    r ∈ LoanFrontier.frontier held p ↔ r ∈ LoanFrontier.frontier held q := by
  rw [← mem_normal p, ← mem_normal q, code]

private theorem observations_of_rows {left right : Loans} (p : Program)
    (rows : ∀ k ∈ life.live, ∀ r, r ∈ LoanFrontier.frontier (left k) p ↔ r ∈ LoanFrontier.frontier (right k) p)
    (fresh : ∀ k, k ∉ life.issued → left k = right k) : Equivalent left right s life p p := by
  intro es f after ledger
  apply exists_congr
  intro tail
  exact and_congr_left' (LoanFrontier.run_iff ⟨⟨p,s⟩,life⟩ rows fresh)

private theorem accepted (loans : Loans) (start : BranchExecution.State) (es : List BranchExecution.Event) :
    (BranchExecution.execute loans start es).isSome = true ↔
    ∃ f after ledger, Observes loans start es f after ledger := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨p,s⟩,l⟩,run⟩
    exact ⟨_,s,l,p,BranchExecution.execute_iff.mp run,rfl⟩
  · rintro ⟨_,after,ledger,p,run,_⟩
    exact ⟨⟨⟨p,after⟩,ledger⟩,BranchExecution.execute_iff.mpr run⟩

/-- After independent terminal delivery, both inventories agree on every
    remaining observation of one body. This exposes the code comparison even
    when outstanding loans initially hide a difference behind a release. -/
theorem normal_of_equivalent {left right : Loans} (typed : Typed p s out) (wf : s.WF)
    (avail : LoanFrontier.Available s life) (fresh : ∀ k, k ∉ life.issued → left k = right k)
    (eq : Equivalent left right s life p q) : normal p = normal q := by
  obtain ⟨drain,clean,retired,issued,live,run⟩ := EndpointBehavior.drain_keys life.live life s
  have empty : clean.live = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [live])
  have sameQ : Equivalent left right s clean q q :=
    observations_of_rows q (by simp [empty]) (by simpa only [issued] using fresh)
  apply (EndpointBehavior.physical_iff (loans := left) (life := clean) typed wf (fun r h => retired ▸ avail r h)).mp
  intro es f after ledger
  exact (HandlerCut.under_history (run left p)).symm.trans
    ((eq (drain ++ es) f after ledger).trans
      ((HandlerCut.under_history (run right q)).trans (sameQ es f after ledger).symm))

/-- The common source state, ledger and future admissions are supplied at the
    cut. Membership, independently of order or duplicates, determines a row. -/
theorem exact {left right : Loans} (typed : Typed p s out) (wf : s.WF)
    (avail : LoanFrontier.Available s life) (distinct : life.live.Nodup)
    (fresh : ∀ k, k ∉ life.issued → left k = right k) :
    Equivalent left right s life p q ↔ normal p = normal q ∧
      ∀ k ∈ life.live, ∀ r, r ∈ LoanFrontier.frontier (left k) p ↔ r ∈ LoanFrontier.frontier (right k) q := by
  constructor
  · intro eq
    have code := normal_of_equivalent typed wf avail fresh eq
    have alone : Equivalent left right s life p p := fun es f a l =>
      (eq es f a l).trans ((EndpointBehavior.physical_equivalent code) es f a l).symm
    have seen (es : List BranchExecution.Event) :
        (BranchExecution.execute left ⟨⟨p,s⟩,life⟩ es).isSome =
        (BranchExecution.execute right ⟨⟨p,s⟩,life⟩ es).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [accepted, accepted]
      exact exists_congr fun f => exists_congr fun a => exists_congr fun l => alone es f a l
    exact ⟨code, fun k h r => ((LoanFrontier.exact left right typed wf avail distinct fresh).mp seen k h r).trans
      (rows_of_normal code)⟩
  · rintro ⟨code, rows⟩ es f a l
    have same := observations_of_rows (s := s) p (fun k h r => (rows k h r).trans (rows_of_normal code).symm) fresh
    exact (same es f a l).trans ((EndpointBehavior.physical_equivalent code) es f a l)

private def sameMembers (a b : List Sequence.Resource) : Bool :=
  a.all b.contains && b.all a.contains

private theorem sameMembers_eq (a b : List Sequence.Resource) :
    sameMembers a b = true ↔ ∀ r, r ∈ a ↔ r ∈ b := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨ab,ba⟩ r => ⟨ab r,ba r⟩, fun e => ⟨fun r => (e r).mp,fun r => (e r).mpr⟩⟩

def check (left right : Loans) (life : Lifetime.State) (p q : Program) : Bool :=
  normal p == normal q && life.live.all fun k =>
    sameMembers (LoanFrontier.firstReleases (left k) p) (LoanFrontier.firstReleases (right k) q)

private theorem check_eq (left right : Loans) (life : Lifetime.State) (p q : Program) :
    check left right life p q = true ↔ normal p = normal q ∧
      ∀ k ∈ life.live, ∀ r, r ∈ LoanFrontier.frontier (left k) p ↔
                            r ∈ LoanFrontier.frontier (right k) q := by
  simp [check, List.all_eq_true, sameMembers_eq, LoanFrontier.firstReleases_eq]

theorem check_iff {left right : Loans} (typed : Typed p s out) (wf : s.WF)
    (avail : LoanFrontier.Available s life) (distinct : life.live.Nodup)
    (fresh : ∀ k, k ∉ life.issued → left k = right k) :
    check left right life p q = true ↔ Equivalent left right s life p q := by
  rw [check_eq, exact typed wf avail distinct fresh]

/-- Physical execution from a checked entry supplies the premises for exact
    comparison. The host specifies the loan contract for future admissions. -/
theorem after_run {left right : Loans} {entry : Branch.Config} {cut : BranchExecution.State}
    (checked : Branch.check entry.program entry.state = some out)
    (run : Run left ⟨entry,{}⟩ events cut) (replacement : Program)
    (fresh : ∀ k, k ∉ cut.lifetime.issued → left k = right k) :
    check left right cut.lifetime cut.source.program replacement = true ↔
      Equivalent left right cut.source.state cut.lifetime cut.source.program replacement := by
  obtain ⟨wf,typed,_,ledger,_⟩ := BranchExecution.checked_execution_preserves checked run
  have available := LoanFrontier.reachable_available run (Branch.check_iff.mp checked).1
    (by simp [LoanFrontier.Available])
  exact check_iff typed wf available.2 ledger.2.1 fresh

/-- A straight-line endpoint uses the same check and may receive a branching
    replacement. Its recorded events embed into the coupled branch machine. -/
theorem after_sequence {left right : Loans} {entry : Sequence.Config} {last : Execution.State}
    (checked : Sequence.check entry.program entry.state = some out)
    (run : Execution.Run left ⟨entry,{}⟩ events last) (replacement : Program)
    (fresh : ∀ k, k ∉ last.lifetime.issued → left k = right k) :
    check left right last.lifetime (Branch.embed last.source.program) replacement = true ↔
      Equivalent left right last.source.state last.lifetime (Branch.embed last.source.program) replacement := by
  have ok : Branch.check (Branch.embed entry.program) entry.state = some out := by
    rw [Branch.check_embed,checked]
  exact after_run (entry := ⟨_,entry.state⟩) ok (BranchExecution.run_embed_iff.mpr run) replacement fresh

/-- Execute a checked successor in its own instruction graph. Both machines
    receive the same replies. The original custodian services every physical
    lifetime event, including events for loans omitted by the successor. -/
theorem installed {left right : Loans} (old : Branch.Represents code pc p) (new : Branch.Represents revised dst q)
    (pass : check left right life p q = true) (fresh : ∀ k, k ∉ life.issued → left k = right k)
    (run : Run left ⟨⟨p,s⟩,life⟩ events last) :
    ∃ i j v, Run right ⟨⟨q,s⟩,life⟩ events ⟨⟨v,last.source.state⟩,last.lifetime⟩ ∧
      Branch.MachineRun code ⟨pc,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨i,last.source.state⟩ ∧
      Branch.MachineRun revised ⟨dst,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨j,last.source.state⟩ ∧
      Branch.Represents code i last.source.program ∧ Branch.Represents revised j v ∧
      normal last.source.program = normal v ∧ Lifetime.Run left life (events.flatMap BranchExecution.Event.lifetimes) last.lifetime := by
  rw [check_eq] at pass
  have transferred := (LoanFrontier.run_iff ⟨⟨p,s⟩,life⟩
    (fun k h r => (pass.2 k h r).trans (rows_of_normal pass.1).symm) fresh).mp run
  obtain ⟨v,other,aligned⟩ := EndpointBehavior.physical_run pass.1 transferred
  obtain ⟨i,first,atOld⟩ := run.source_run.machine_run old
  obtain ⟨j,second,atNew⟩ := other.source_run.machine_run new
  exact ⟨i,j,v,other,first,second,atOld,atNew,aligned,run.lifetime_run⟩

end Koto.HandoffObservation
