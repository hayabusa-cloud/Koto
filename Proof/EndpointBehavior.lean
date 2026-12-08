import Proof.HandlerCut
import Proof.EndpointReplacement

/-! Behavioral equality for finite endpoints. Only a successful Boolean
    receive can select between two different successors. -/
namespace Koto.EndpointBehavior

open Sequence (Action Value State Result)
open Branch (Program Typed)
open HandlerCut (Frontier frontier)

def choose (yes no : Program) : Program :=
  if yes = no then .seq (.recv .bool) yes else .receive yes no

/-- Compute the normal form without expanding a single-successor receive. -/
def normal : Program → Program
  | .pure v => .pure v
  | .seq a p => .seq a (normal p)
  | .receive yes no => choose (normal yes) (normal no)

def next : Program → Bool → Program
  | .pure v, _ => .pure v
  | .seq _ p, _ => p
  | .receive yes no, b => if b then yes else no

/-- Read the offer or return after the supplied successful polls. A returned
    value is stable when a longer test word is supplied. -/
def observe : Program → List Bool → Frontier
  | p, [] => frontier p
  | p, b :: bs => observe (next p b) bs

private theorem choose_frontier (p q) : frontier (choose p q) = .offered (.recv .bool) := by
  unfold choose; split <;> rfl

private theorem choose_next (p q b) : next (choose p q) b = (if b then p else q) := by
  unfold choose; split
  next eq => subst q; simp [next]
  next => rfl

theorem frontier_normal (p) : frontier (normal p) = frontier p := by
  cases p with
  | pure | seq => rfl
  | receive => exact choose_frontier ..

theorem next_normal (p b) : next (normal p) b = normal (next p b) := by
  cases p with
  | pure | seq => rfl
  | receive => cases b <;> exact choose_next ..

private theorem test_normal (p bits) : observe (normal p) bits = observe p bits := by
  induction bits generalizing p with
  | nil => exact frontier_normal p
  | cons b bs ih => simp only [observe, next_normal, ih]

private theorem reconstruct (p a) (h : frontier p = .offered a) :
    normal p = (if a = .recv .bool then choose (normal (next p true)) (normal (next p false))
      else .seq a (normal (next p true))) := by
  cases p with
  | pure => cases h
  | seq act tail =>
    cases h
    by_cases recv : a = .recv .bool
    · subst a; simp [normal, next, choose]
    · simp [normal, next, recv]
  | receive => cases h; simp [normal, next]

private theorem normal_of_tests (p q : Program) (h : ∀ bs, observe p bs = observe q bs) :
    normal p = normal q := by
  have head : frontier p = frontier q := h []
  induction p generalizing q with
  | pure v => cases q <;> cases head; rfl
  | seq a p ih =>
    rw [reconstruct _ _ head.symm, reconstruct _ a (rfl : frontier (.seq a p) = _)]
    have arm (b : Bool) : normal p = normal (next q b) := ih _ (fun bs => h (b :: bs)) (h [b])
    rw [← arm true, ← arm false]
    rfl
  | receive p r left right =>
    rw [reconstruct q _ head.symm]
    have y := left (next q true) (fun bs => h (true::bs)) (h [true])
    have n := right (next q false) (fun bs => h (false::bs)) (h [false])
    simp [normal, y, n]

theorem normal_iff_tests : normal p = normal q ↔ ∀ bs, observe p bs = observe q bs :=
  ⟨fun eq bs => (test_normal p bs).symm.trans (eq ▸ test_normal q bs),normal_of_tests p q⟩

theorem same_frontier (eq : normal p = normal q) : frontier p = frontier q :=
  (normal_iff_tests.mp eq) []

theorem same_next (eq : normal p = normal q) (b : Bool) : normal (next p b) = normal (next q b) :=
  (next_normal p b).symm.trans ((congrArg (next · b) eq).trans (next_normal q b))

private theorem infer_choose (yes no : Program) (s : State) :
    Branch.infer (choose yes no) s = Branch.infer (.receive yes no) s := by
  unfold choose; split
  next eq =>
    subst no
    simp only [Branch.infer]
    cases (Action.recv .bool).advance s with
    | none => rfl
    | some mid => simp only [Option.bind_some]; cases Branch.infer yes mid <;> simp
  next => rfl

theorem infer_normal (p : Program) (s : State) : Branch.infer (normal p) s = Branch.infer p s := by
  induction p generalizing s with
  | pure => rfl
  | seq a p ih => simp only [normal, Branch.infer, funext ih]
  | receive p q hp hq =>
    simp only [normal, infer_choose, Branch.infer, funext hp, funext hq]

theorem typed_of_equal (h : normal p = normal q) (typed : Typed p s out) : Typed q s out := by
  apply Branch.infer_sound
  rw [← infer_normal q, ← h, infer_normal, Branch.infer_complete typed]

theorem commit (h : frontier p = .offered a) (valid : a.Valid s after)
    (flow : Execution.Flow loans a life ledger) :
    BranchExecution.Step loans ⟨⟨p,s⟩,life⟩ (.poll a ⟨⟨progress,.ok⟩,b⟩)
      ⟨⟨next p b,after⟩,ledger⟩ := by
  cases p with
  | pure => cases h
  | seq => cases h; exact .commit valid flow
  | receive => cases h; cases flow; exact .receive valid

private theorem wait (h : frontier p = .offered a) (pending : ctrl ≠ .ok) :
    BranchExecution.Step loans ⟨⟨p,s⟩,life⟩ (.poll a ⟨⟨n,ctrl⟩,b⟩) ⟨⟨p,s⟩,life⟩ := by
  cases p with
  | pure => cases h
  | seq => cases h; exact .wait pending
  | receive => cases h; exact .waitReceive pending

private theorem pair_step {c last : BranchExecution.State} (eq : normal c.source.program = normal q)
    (step : BranchExecution.Step loans c e last) :
    ∃ r, BranchExecution.Step loans ⟨⟨q,c.source.state⟩,c.lifetime⟩ e
      ⟨⟨r,last.source.state⟩,last.lifetime⟩ ∧ normal last.source.program = normal r := by
  cases step with
  | host allowed update => exact ⟨_,.host allowed update,eq⟩
  | @commit a life ledger p s progress b after valid flow =>
    exact ⟨_,commit (same_frontier eq).symm valid flow,same_next eq b⟩
  | @receive s after yes no life progress b valid =>
    exact ⟨_,commit (same_frontier eq).symm valid rfl,same_next eq b⟩
  | wait pending => exact ⟨_,wait (same_frontier eq).symm pending,eq⟩
  | waitReceive pending => exact ⟨_,wait (same_frontier eq).symm pending,eq⟩

theorem physical_run {c last : BranchExecution.State} (eq : normal c.source.program = normal q)
    (run : BranchExecution.Run loans c es last) :
    ∃ r, BranchExecution.Run loans ⟨⟨q,c.source.state⟩,c.lifetime⟩ es
      ⟨⟨r,last.source.state⟩,last.lifetime⟩ ∧ normal last.source.program = normal r := by
  induction run generalizing q with
  | nil => exact ⟨q,.nil,eq⟩
  | cons step _ ih =>
    obtain ⟨_,head,aligned⟩ := pair_step eq step
    obtain ⟨_,tail,related⟩ := ih aligned
    exact ⟨_,.cons head tail,related⟩

private theorem observes_of_equal {c : BranchExecution.State} (eq : normal c.source.program = normal q)
    (obs : HandlerCut.Observes loans c es f after ledger) :
    HandlerCut.Observes loans ⟨⟨q,c.source.state⟩,c.lifetime⟩ es f after ledger := by
  obtain ⟨_,run,view⟩ := obs
  obtain ⟨r,run',same⟩ := physical_run eq run
  exact ⟨r,run',(same_frontier same).symm.trans view⟩

theorem physical_equivalent (eq : normal p = normal q) : HandlerCut.Equivalent loans s life p q :=
  fun _ _ _ _ => ⟨observes_of_equal (c := ⟨⟨p,s⟩,life⟩) eq, observes_of_equal (c := ⟨⟨q,s⟩,life⟩) eq.symm⟩

theorem typed_offer (typed : Typed p s out) (offered : frontier p = .offered a) :
    ∃ after, a.Valid s after ∧ ∀ b, Typed (next p b) after out := by
  cases typed with
  | pure => cases offered
  | seq valid tail => cases offered; exact ⟨_,valid,fun _ => tail⟩
  | receive valid yes no =>
    cases offered
    exact ⟨_,valid,fun b => by cases b <;> assumption⟩

private theorem physical_frontier (eq : HandlerCut.Equivalent loans s life p q) :
    frontier p = frontier q := by
  obtain ⟨_,run,view⟩ := (eq [] (frontier p) s life).mp ⟨p,.nil,rfl⟩
  cases run
  exact view.symm

private theorem under_runs (eq : HandlerCut.Equivalent loans s life p q)
    (left : BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ es ⟨⟨p',after⟩,ledger⟩)
    (right : BranchExecution.Run loans ⟨⟨q,s⟩,life⟩ es ⟨⟨q',after⟩,ledger⟩) :
    HandlerCut.Equivalent loans after ledger p' q' := fun xs f st l =>
  (HandlerCut.under_history left).symm.trans ((eq (es ++ xs) f st l).trans (HandlerCut.under_history right))

def Fresh (s : State) (life : Lifetime.State) := ∀ r ∈ s.owned, r ∉ life.retired

private theorem free_commit (valid : a.Valid s after) (wf : s.WF)
    (empty : life.live = []) (fresh : Fresh s life) (loans : Lifetime.Loans) :
    ∃ ledger, Execution.Flow loans a life ledger ∧ ledger.live = [] ∧ Fresh after ledger := by
  cases valid with
  | release mem =>
    refine ⟨_, Lifetime.Step.release (by intro q h; simp [empty] at h) (fresh _ mem),empty,?_⟩
    intro r owns retired
    rcases List.mem_cons.mp retired with same | old
    · subst r; exact (Sequence.Action.Valid.release_consumed (.release mem) wf) owns
    · exact fresh _ (List.erase_subset owns) old
  | send | recv | close => exact ⟨life,rfl,empty,fresh⟩

private theorem test_physical (bits : List Bool) (typed : Typed p s out) (wf : s.WF)
    (empty : life.live = []) (fresh : Fresh s life) (eq : HandlerCut.Equivalent loans s life p q) :
    observe p bits = observe q bits := by
  induction bits generalizing p q s life with
  | nil => exact physical_frontier eq
  | cons b bits ih =>
    have view := physical_frontier eq
    cases h : frontier p with
    | returned v =>
      have h' : frontier q = .returned v := view.symm.trans h
      cases p <;> cases h
      cases q <;> cases h'
      rfl
    | offered a =>
      obtain ⟨after,valid,tails⟩ := typed_offer typed h
      obtain ⟨ledger,flow,empty',fresh'⟩ := free_commit valid wf empty fresh loans
      let es : List BranchExecution.Event := [.poll a ⟨⟨0,.ok⟩,b⟩]
      have l : BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ es ⟨⟨next p b,after⟩,ledger⟩ :=
        .cons (commit h valid flow) .nil
      have r : BranchExecution.Run loans ⟨⟨q,s⟩,life⟩ es ⟨⟨next q b,after⟩,ledger⟩ :=
        .cons (commit (view.symm.trans h) valid flow) .nil
      exact ih (tails b) (valid.preserves_wf wf) empty' fresh' (under_runs eq l r)

/-- A legal test can deliver the outstanding terminals before choosing the
    distinguishing input. Each report uses a key that is physically live. -/
theorem drain_keys (keys : List Lifetime.Key) (life : Lifetime.State) (s : State) :
    ∃ es ledger, ledger.retired = life.retired ∧ ledger.issued = life.issued ∧
      (∀ q, q ∈ ledger.live ↔ q ∈ life.live ∧ q ∉ keys) ∧
      ∀ loans p, BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ es ⟨⟨p,s⟩,ledger⟩ := by
  induction keys generalizing life with
  | nil => exact ⟨[],life,rfl,rfl,by simp,fun _ _ => .nil⟩
  | cons k keys ih =>
    by_cases pending : k ∈ life.live
    · obtain ⟨es,ledger,retired,issued,live,run⟩ := ih (life.complete k false)
      refine ⟨.host (.cqe k false)::es,ledger,retired,issued,?_,
        fun loans p => .cons (.host trivial (.cqe pending)) (run loans p)⟩
      intro q
      simp [live, Lifetime.State.complete, and_assoc]
    · obtain ⟨es,ledger,retired,issued,live,run⟩ := ih life
      refine ⟨es,ledger,retired,issued,?_,run⟩
      intro q
      by_cases same : q = k <;> simp_all

/-- Full abstraction for this finite, freely responding host model, including
    initially outstanding loans. The source owns each input at most once and
    has no retired input. The ledger permits a terminal for every live key. -/
theorem physical_iff (typed : Typed p s out) (wf : s.WF) (fresh : Fresh s life) :
    HandlerCut.Equivalent loans s life p q ↔ normal p = normal q := by
  refine ⟨fun eq => normal_iff_tests.mpr ?_,physical_equivalent⟩
  obtain ⟨_,clean,retired,_,live,run⟩ := drain_keys life.live life s
  have empty : clean.live = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [live])
  have fresh' : Fresh s clean := fun r h => retired ▸ fresh r h
  exact fun bs => test_physical bs typed wf empty fresh' (under_runs eq (run loans p) (run loans q))

private theorem commit_source (h : frontier p = .offered a) (valid : a.Valid s after) :
    Branch.Step ⟨p,s⟩ ⟨⟨progress,.ok⟩,b⟩ ⟨next p b,after⟩ := by
  cases p with
  | pure => cases h
  | seq => cases h; exact .commit valid
  | receive => cases h; exact .receive valid

private theorem source_step {c last : Branch.Config} (eq : normal c.program = normal q)
    (step : Branch.Step c reply last) :
    ∃ r, Branch.Step ⟨q,c.state⟩ reply ⟨r,last.state⟩ ∧ normal last.program = normal r := by
  cases step with
  | @commit a _ _ _ b _ valid =>
    exact ⟨_,commit_source (same_frontier eq).symm valid,same_next eq b⟩
  | @receive _ _ _ _ _ b valid =>
    exact ⟨_,commit_source (same_frontier eq).symm valid,same_next eq b⟩
  | @wait p _ _ _ _ active pending =>
    refine ⟨_,.wait ?_ pending,eq⟩
    intro v hv
    subst q
    have h := same_frontier eq
    cases p <;> cases h
    exact active _ rfl

theorem source_run {c last : Branch.Config} (eq : normal c.program = normal q)
    (run : Branch.Run c rs last) :
    ∃ r, Branch.Run ⟨q,c.state⟩ rs ⟨r,last.state⟩ ∧ normal last.program = normal r := by
  induction run generalizing q with
  | nil => exact ⟨q,.nil,eq⟩
  | cons step _ ih =>
    obtain ⟨_,head,same⟩ := source_step eq step
    obtain ⟨_,tail,last⟩ := ih same
    exact ⟨_,.cons head tail,last⟩

open Branch (Represents MachineRun)

private def offerTag : Frontier → Nat
  | .returned v => EndpointTarget.valueTag v
  | .offered a => EndpointTarget.actionTag a

private theorem tag_at (rep : Represents g pc p) :
    ((EndpointTarget.table g)[pc]?).map EndpointTarget.Row.offer = some (offerTag (frontier p)) := by
  cases rep <;> simp_all [EndpointTarget.fetch,EndpointTarget.row,frontier,offerTag,EndpointTarget.actionTag]

theorem same_offer (old : Represents code pc p) (new : Represents revised dst q) (eq : normal p = normal q) :
    ((EndpointTarget.table code)[pc]?).map EndpointTarget.Row.offer =
      ((EndpointTarget.table revised)[dst]?).map EndpointTarget.Row.offer := by
  rw [tag_at old,tag_at new,same_frontier eq]

theorem machine_prefix (old : Represents code pc p) (new : Represents revised dst q)
    (eq : normal p = normal q) (run : MachineRun code ⟨pc,s⟩ rs ⟨last,after⟩) :
    ∃ dest u v, MachineRun revised ⟨dst,s⟩ rs ⟨dest,after⟩ ∧
      Represents code last u ∧ Represents revised dest v ∧ normal u = normal v := by
  obtain ⟨u,body,oldEnd⟩ := run.source_run old
  obtain ⟨v,other,same⟩ := source_run eq body
  obtain ⟨dest,installed,newEnd⟩ := other.machine_run new
  exact ⟨dest,u,v,installed,oldEnd,newEnd,same⟩

private theorem move_return (old : Represents code pc p) (new : Represents revised dst q)
    (eq : normal p = normal q) (run : EndpointReplacement.Returns code pc s rs v after) :
    EndpointReplacement.Returns revised dst s rs v after := by
  obtain ⟨last,exec,done⟩ := run
  obtain ⟨r,body,same⟩ := source_run eq (exec.return_run old done)
  have returned := same_frontier same
  cases r with
  | seq | receive => cases returned
  | pure =>
    cases returned
    obtain ⟨dest,installed,rep⟩ := body.machine_run new
    cases rep with | pure fetched => exact ⟨dest,installed,fetched⟩

theorem returns_iff (old : Represents code pc p) (new : Represents revised dst q)
    (eq : normal p = normal q) :
    EndpointReplacement.Returns code pc s rs v after ↔ EndpointReplacement.Returns revised dst s rs v after :=
  ⟨move_return old new eq,move_return new old eq.symm⟩

theorem original_source (specialized : Surface.specialize src env = some entryProgram)
    (entry : Represents code 0 entryProgram) (old : Represents code pc p)
    (new : Represents revised dst q) (eq : normal p = normal q)
    (pre : MachineRun code ⟨0,initial⟩ past ⟨pc,s⟩) (post : MachineRun revised ⟨dst,s⟩ future last) :
    ∃ term names u v, Surface.Run ⟨src,env,initial⟩ (past ++ future) ⟨term,names,last.state⟩ ∧
      Surface.Specializes term names u ∧ Represents revised last.position v ∧ normal u = normal v := by
  obtain ⟨_,history,located⟩ := pre.source_run entry
  cases EndpointReplacement.unique_residual old located
  obtain ⟨v,suffix,represented⟩ := post.source_run new
  obtain ⟨u,original,agree⟩ := source_run eq.symm suffix
  obtain ⟨term,names,whole,related⟩ :=
    Surface.Specializes.source_run (history.append original) (Surface.specialize_sound specialized)
  exact ⟨term,names,u,v,whole,related,represented,agree.symm⟩

theorem custody (old : Represents code pc p) (new : Represents revised dst q) (eq : normal p = normal q)
    (run : BranchExecution.Run loans ⟨⟨p,s⟩,life⟩ events last) :
    ∃ i j v, MachineRun code ⟨pc,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨i,last.source.state⟩ ∧
      MachineRun revised ⟨dst,s⟩ (events.flatMap BranchExecution.Event.replies) ⟨j,last.source.state⟩ ∧
      Represents code i last.source.program ∧ Represents revised j v ∧
      normal last.source.program = normal v ∧ Lifetime.Run loans life (events.flatMap BranchExecution.Event.lifetimes) last.lifetime := by
  obtain ⟨v,other,same⟩ := physical_run eq run
  obtain ⟨i,first,r₁⟩ := run.source_run.machine_run old
  obtain ⟨j,second,r₂⟩ := other.source_run.machine_run new
  exact ⟨i,j,v,first,second,r₁,r₂,same,run.lifetime_run⟩

end Koto.EndpointBehavior
