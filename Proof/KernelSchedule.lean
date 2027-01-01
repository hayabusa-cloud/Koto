import Proof.LiveRevision

/-! Compare finite endpoint schedules at every interpreter cut. The
    numeric worker can select its successor before the source finishes
    processing a reply. Host events remain visible during that interval. -/
namespace Koto.Kernel
open Installed (Slots Host Ready view drive replay)
open EndpointTarget (table)
open BranchExecution (Event)

variable {V W : Type} {P : Program V} {g : Gate V W} {κ : Codec V}
  {loans : Lifetime.Loans} {slots : Slots} {code : Branch.Code} {pc : Nat}
  {t : Clock W} {s : BranchExecution.State} {out : Sequence.Result}
  {b : Branch.Program} {p : Term V} {n : Nat} {m j : Node V W}

/-- Only the proof remembers the residual program and how much
    administrative work is pending. Arbitrary preparation can start
    farther away. After a poll at most two reductions remain. -/
def AtCut (P : Program V) (κ : Codec V) (t : Clock W)
    (s : BranchExecution.State) (m : Node V W) (limit : Nat := 2) :=
  ∃ p n, m = ⟨.active p,t,view s⟩ ∧ Align P κ s.source.program p n ∧ n ≤ limit

private theorem poll_step (typed : Branch.Typed s.source.program s.source.state out)
    (ran : advance P g loans ⟨.active (expand κ s.source.program),t,view s⟩
        (.io (.poll a r)) = some j) :
    ∃ u, BranchExecution.Step loans s (.poll a r) u := by
  rcases s with ⟨⟨b,x⟩,life⟩
  rcases r with ⟨⟨count,ctrl⟩,bit⟩
  change Branch.Typed b x out at typed
  cases typed with
  | pure => simp [advance,expand,inspect,Atom.read] at ran
  | seq valid tail =>
    simp [advance,expand,inspect,guard,Option.bind_eq_some_iff] at ran
    obtain ⟨rfl,_,record,_⟩ := ran
    by_cases hit : ctrl = .ok
    · subst ctrl
      simp only [Installed.observe,view,ite_true] at record
      obtain ⟨_,retired,_⟩ := Option.map_eq_some_iff.mp record
      exact ⟨_,.commit valid (Execution.retire_iff.mp retired)⟩
    · exact ⟨_,.wait hit⟩
  | receive valid _ _ =>
    simp [advance,expand,inspect,guard,Option.bind_eq_some_iff] at ran
    obtain ⟨rfl,_⟩ := ran
    by_cases hit : ctrl = .ok
    · subst ctrl; exact ⟨_,.receive valid⟩
    · exact ⟨_,.waitReceive hit⟩

theorem project_io (agree : κ.agrees P) (large : 2 ≤ limit)
    (typed : Branch.Typed s.source.program s.source.state out) (cut : AtCut P κ t s m limit)
    (ran : advance P g loans m (.io e) = some j) :
    ∃ u, BranchExecution.Step loans s e u ∧ AtCut P κ t u j limit := by
  obtain ⟨p,n,rfl,align,bound⟩ := cut
  cases e with
  | host ev =>
    rcases s with ⟨⟨b,x⟩,life⟩
    obtain ⟨_,obs,rfl⟩ := Option.map_eq_some_iff.mp ran
    simp only [Installed.observe] at obs
    split at obs
    next allow =>
      obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp obs
      have ok : Execution.HostAllowed loans x ev := by cases ev <;> exact allow
      exact ⟨_,.host ok (Lifetime.advance_iff.mp step),_,_,rfl,align,bound⟩
    next => contradiction
  | poll a r =>
    cases align with
    | step step _ => simp [advance,step.inspect] at ran
    | ready =>
      obtain ⟨u,one⟩ := poll_step typed ran
      obtain ⟨q,k,event,delay,short⟩ := event_cut (t := t) (g := g) agree one
      exact ⟨_,one,q,k,Option.some.inj (ran.symm.trans event.advance),delay,Nat.le_trans short large⟩

theorem project_control (cut : AtCut P κ t s m limit)
    (quiet : l.events = []) (ran : advance P g loans m l = some j) :
    AtCut P κ t s j limit := by
  obtain ⟨p,n,rfl,align,bound⟩ := cut
  cases l with
  | io => contradiction
  | resume => contradiction
  | save =>
    cases align with
    | ready => cases eq : s.source.program <;> simp [advance,eq,expand,inspect,Atom.read] at ran
    | step step _ => simp [advance,step.inspect] at ran
  | silent =>
    cases align with
    | ready => cases eq : s.source.program <;> simp [advance,eq,expand,inspect,Atom.read] at ran
    | step step rest =>
      simp only [advance,step.inspect,Option.pure_def,Option.some.injEq] at ran
      exact ⟨_,_,ran.symm,rest,by omega⟩

/-- Project directly into the source language. No graph or slot assignment
    is needed. Host completions may interleave with the pending reductions. -/
theorem project_source (agree : κ.agrees P) (large : 2 ≤ limit)
    (checked : Branch.check s.source.program s.source.state = some out)
    (cut : AtCut P κ t s m limit) (ran : execute P g loans m ls = some j) :
    ∃ u, BranchExecution.Run loans s (ls.flatMap Label.events) u ∧ AtCut P κ t u j limit := by
  induction ls generalizing s m with
  | nil =>
    cases Option.some.inj ran
    exact ⟨_,.nil,cut⟩
  | cons l ls ih =>
    obtain ⟨a,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    cases l with
    | io e =>
      obtain ⟨wf,typed⟩ := Branch.check_iff.mp checked
      obtain ⟨u,step,atU⟩ := project_io agree large typed cut one
      obtain ⟨_,run,last⟩ := ih (Branch.check_iff.mpr (step.source_run.preserves wf typed)) atU rest
      exact ⟨_,.cons step run,last⟩
    | silent | save | resume =>
      exact ih checked (project_control cut rfl one) rest

/-- No normalization assumption on either end of the prefix. -/
theorem project_prefix (agree : κ.agrees P)
    (ready : Ready slots code pc s out) (cut : AtCut P κ t s m)
    (ran : execute P g loans m ls = some j) :
    ∃ dst u, drive (table code) slots pc (ls.flatMap Label.events) = some dst ∧
      BranchExecution.Run loans s (ls.flatMap Label.events) u ∧
      Ready slots code dst u out ∧ AtCut P κ t u j := by
  obtain ⟨u,run,last⟩ := project_source agree (Nat.le_refl _) ready.1 cut ran
  obtain ⟨_,dst,driven,rep⟩ := Installed.project ready run
  exact ⟨dst,u,driven,run,rep,last⟩

theorem Run.executes (r : Run P g loans m ls j) :
    execute P g loans m ls = some j := by
  induction r with
  | nil => rfl
  | cons head _ ih => rw [execute,head.advance,Option.bind_some,ih]

theorem AtCut.host (cut : AtCut P κ t s m) : m.host = view s := by
  obtain ⟨_,_,rfl,_⟩ := cut
  rfl

theorem AtCut.ready : AtCut P κ t s ⟨.active (expand κ s.source.program),t,view s⟩ :=
  ⟨_,0,rfl,.ready,by decide⟩

/-- Hide silent reductions, but keep every physical observation and
    the entire final owner state, even after a logical return. -/
def Future (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (m : Node V W) (es : List Event) (h : Host) :=
  ∃ ls j, execute P g loans m ls = some j ∧ ls.flatMap Label.events = es ∧ j.host = h

theorem future_iff (agree : κ.agrees P)
    (ready : Ready slots code pc s out) (cut : AtCut P κ t s m) :
    Future P g loans m es h ↔
      (drive (table code) slots pc es).isSome ∧ replay loans m.host es = some h := by
  constructor
  · rintro ⟨ls,j,ran,rfl,rfl⟩
    obtain ⟨dst,u,d,run,_,last⟩ := project_prefix agree ready cut ran
    rw [cut.host,last.host]
    exact ⟨Option.isSome_iff_exists.mpr ⟨dst,d⟩,(Installed.project ready run).1⟩
  · rintro ⟨accepted,owner⟩
    obtain ⟨pc',drive'⟩ := Option.isSome_iff_exists.mp accepted
    rw [cut.host] at owner
    obtain ⟨u,run,_,final⟩ := Installed.reconstruct ready drive' owner
    obtain ⟨_,_,rfl,align,_⟩ := cut
    obtain ⟨ls,source,io,_⟩ := reflect_trace (g := g) (t := t) agree run
    exact ⟨_,_,(align.finish.append source).executes,
      by simp [List.flatMap_replicate,Label.events,io],final⟩

open LiveRevision (Same Plan Cursor)

/-- Every checked replacement plan admits precisely the possible future
    I/O schedules. The original custodian supplies the independent replay. -/
def Continues (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (slots : Slots) (m : Node V W) (atPC : Cursor) : Prop :=
  ∀ {es h} (plan : Plan atPC.code es),
    Future P g loans m es h ↔
      (plan.play slots atPC.pc).isSome ∧ replay loans m.host es = some h

theorem cutover (agree : κ.agrees P) (ready : Ready slots code pc s out)
    (cut : AtCut P κ t s m) (same : Same ⟨code,pc⟩ dst) :
    Continues P g loans slots m dst := by
  intro es h plan
  rw [future_iff (g := g) (loans := loans) agree ready cut]
  have sim := LiveRevision.simulation (slots := slots) plan same
  generalize drive _ _ _ _ = d at sim ⊢
  generalize plan.play _ _ = r at sim ⊢
  cases sim <;> rfl

/-- After any number of changes the proof can retain the original
    graph as a witness. The installed cursor need only have the same
    behavior. It need not store that graph or use the same addresses. -/
def InstalledAt (P : Program V) (κ : Codec V) (t : Clock W)
    (slots : Slots) (out : Sequence.Result) (m : Node V W) (dst : Cursor) :=
  ∃ code pc s, Ready slots code pc s out ∧ AtCut P κ t s m ∧ Same ⟨code,pc⟩ dst

theorem InstalledAt.continues (agree : κ.agrees P)
    (ok : InstalledAt P κ t slots out m dst) : Continues P g loans slots m dst := by
  obtain ⟨_,_,_,ready,cut,same⟩ := ok
  exact cutover agree ready cut same

/-- A schedule can stop immediately after the worker advances. The final
    witness is a premise for another use of the theorem, so the next plan
    can be chosen at that cut. A refused change consumes no poll. -/
theorem handoff (agree : κ.agrees P)
    (ok : InstalledAt P κ t slots out m start)
    (ran : execute P g loans m ls = some j)
    (plan : Plan start.code (ls.flatMap Label.events)) :
    ∃ dst, plan.play slots start.pc = some dst ∧
      replay loans m.host (ls.flatMap Label.events) = some j.host ∧
      plan.erase.run (table start.code).toArray start.pc =
        some ((table dst.code).toArray,dst.pc,((ls.flatMap Label.events).flatMap Event.replies).length) ∧
      InstalledAt P κ t slots out j dst := by
  obtain ⟨_,_,_,ready,cut,same⟩ := ok
  obtain ⟨i,u,d,run,rep,atU⟩ := project_prefix agree ready cut ran
  have sim := LiveRevision.simulation (slots := slots) plan same
  rw [d] at sim
  generalize play : plan.play slots start.pc = result at sim ⊢
  cases sim with
  | some rel =>
    exact ⟨_,rfl,by rw [cut.host,atU.host]; exact (Installed.project ready run).1,
      LiveRevision.erase_guards plan play,_,_,_,rep,atU,rel⟩

/-- The worker can initiate the same relation. The source may take
    silent steps to catch up, but cannot require an additional I/O event. -/
theorem resume_source (agree : κ.agrees P)
    (ok : InstalledAt P κ t slots out m start) (plan : Plan start.code es)
    (play : plan.play slots start.pc = some dst) (owner : replay loans m.host es = some h) :
    ∃ ls j, execute P g loans m ls = some j ∧ ls.flatMap Label.events = es ∧
      j.host = h ∧ InstalledAt P κ t slots out j dst := by
  obtain ⟨ls,j,ran,rfl,rfl⟩ := ((ok.continues (g := g) agree) plan).mpr
    ⟨Option.isSome_iff_exists.mpr ⟨_,play⟩,owner⟩
  obtain ⟨_,run,_,_,last⟩ := handoff agree ok ran plan
  cases Option.some.inj (play.symm.trans run)
  exact ⟨_,_,ran,rfl,rfl,last⟩

private theorem return_iff (rep : Branch.Represents code pc b) :
    code[pc]? = some (.ret v) ↔ b = .pure v := by
  cases rep with
  | pure f => simp [f]
  | seq f _ | receive f _ _ => simp [f]

private theorem Align.value (a : Align P κ b p n) {h : Host}
    (endAt : execute P g loans ⟨.active p,t,h⟩ (List.replicate k .silent) =
      some ⟨.active (.ret (.lit (κ.encode v))),t,h⟩) :
    b = .pure v ∧ k = n := by
  induction a generalizing k with
  | ready =>
    cases k with
    | zero =>
      cases b with
      | pure u =>
        have eq : κ.encode u = κ.encode v := by simpa [execute,expand] using endAt
        cases κ.injective _ _ eq
        exact ⟨rfl,rfl⟩
      | seq | receive => simp [execute,expand] at endAt
    | succ =>
      cases b <;> simp [List.replicate_succ,execute,advance,expand,inspect,Atom.read] at endAt
  | step step _ ih =>
    cases k with
    | zero =>
      simp only [List.replicate_zero,execute,Option.some.injEq,Node.mk.injEq,
        Focus.active.injEq] at endAt
      obtain ⟨rfl,_⟩ := endAt
      cases step
    | succ =>
      rw [List.replicate_succ,execute,(Move.reduce step).advance,Option.bind_some] at endAt
      exact ⟨(ih endAt).1,congrArg Nat.succ (ih endAt).2⟩

/-- The bound is sharp for either reply, even if both arms return the same
    value. The bind and the test each take one source step. -/
theorem receive_exact {h : Host} (agree : κ.agrees P) (x y : Sequence.Value)
    (bit : Bool) (bytes k : Nat) :
    execute P g loans ⟨.active (expand κ (.receive (.pure x) (.pure y))),t,h⟩
      (.io (.poll (.recv .bool) ⟨⟨bytes,.ok⟩,bit⟩) :: List.replicate k .silent) =
        some ⟨.active (.ret (.lit (κ.encode (if bit then x else y)))),t,h⟩ ↔ k = 2 := by
  let f := Term.branch κ.test (.var 0) (expand κ (.pure x)) (expand κ (.pure y))
  let q := Term.bind (.ret (.lit (P.reply (.recv .bool) bit))) f
  have first : advance P g loans ⟨.active (expand κ (.receive (.pure x) (.pure y))),t,h⟩
      (.io (.poll (.recv .bool) ⟨⟨bytes,.ok⟩,bit⟩)) = some ⟨.active q,t,h⟩ := by
    simp [advance,expand,inspect,guard,Installed.observe,Execution.retire,deliver,plug,q,f]
  have delay : Align P κ (.pure (if bit then x else y)) q 2 := by
    refine .step (.beta rfl) ?_
    simp only [f,Term.sub,Atom.sub,single,expand_closed]
    refine .step (.branch rfl) ?_
    rw [agree]
    split <;> exact .ready
  rw [execute,first,Option.bind_some]
  exact ⟨fun h => (delay.value h).2, by rintro rfl; exact delay.finish.executes⟩

/-- A numeric return and a return in the source agree, even if the
    source is still selecting an arm. These steps leave the owner alone. -/
theorem InstalledAt.returned (ok : InstalledAt P κ t slots out m dst) :
    dst.code[dst.pc]? = some (.ret v) ↔
      ∃ k ≤ 2, execute P g loans m (List.replicate k .silent) =
        some ⟨.active (.ret (.lit (κ.encode v))),t,m.host⟩ := by
  obtain ⟨orig,i,s,ready,cut,_,_,left,right,eq⟩ := ok
  have same := EndpointBehavior.same_offer left right eq
  have ret : orig[i]? = some (.ret v) ↔ dst.code[dst.pc]? = some (.ret v) := by
    rw [← Installed.returned,← Installed.returned,← Option.map_eq_some_iff,
      ← Option.map_eq_some_iff,same]
  rw [← ret,return_iff ready.2.2]
  obtain ⟨_,n,rfl,a,small⟩ := cut
  constructor
  · intro r
    rw [r] at a
    exact ⟨n,small,a.finish.executes⟩
  · rintro ⟨k,_,run⟩
    exact (a.value run).1

variable {I : Interface V} {ambient : W → Prop} {c : StagedExecution.Contract}

/-- Recover the resource and lifetime invariants on the installed
    representation. Finishing the pending reductions changes no owner. -/
theorem InstalledAt.live (checked : Checked I P) (gate : g.Valid I ambient)
    (cut : InstalledAt P κ t slots c.output m dst)
    (safe : Safe I ambient slots loans c.input.owned (κ.port d c.output) m) :
    ∃ state, StagedExecution.Live slots loans c dst.code dst.pc m.host state := by
  obtain ⟨code,pc,state,ready,⟨p,n,rfl,a,_⟩,same⟩ := cut
  have done := a.finish.preserves checked gate safe
  obtain ⟨base,live⟩ := install (c := c) (κ := κ) (d := d) done
    (Branch.matchCode_complete ready.2.2)
  obtain ⟨q,_,represented⟩ := same.transfer live.1
  exact ⟨⟨⟨q,base⟩,state.lifetime⟩,represented,live.2⟩

/-- Check an open entry once. The interpreter may have run arbitrary
    effects before reaching the finite residual. No execution of the
    worker, nor a proof of its final inventory, is an input. -/
theorem open_handoff {readout : RunnerBoundary.Term → V} {start : Clock W}
    (checked : Checked I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (sup : StagedExecution.Supplies c e) (eval : StagedExecution.Evaluates e v)
    (world : ambient start.world) (fits : Installed.fits slots c.input.owned)
    (body : Typed I [Argument c readout] d c.input p (κ.port d c.output).result c.output.state)
    (pre : execute P g loans (enter p readout v start) before =
      some ⟨.active (expand κ b),t,h⟩)
    (image : Branch.matchCode code pc b = true)
    (run : execute P g loans ⟨.active (expand κ b),t,h⟩ ls = some j)
    (plan : Plan code (ls.flatMap Label.events)) :
    ∃ dst, plan.play slots pc = some dst ∧
      InstalledAt P κ t slots c.output j dst ∧
      (∃ state, StagedExecution.Live slots loans c dst.code dst.pc j.host state) ∧
      Custody c loans j.host ∧ Continues P g loans slots j dst ∧
      plan.erase.run (table code).toArray pc =
        some ((table dst.code).toArray,dst.pc,((ls.flatMap Label.events).flatMap Event.replies).length) := by
  have safe := (executable_soundness (Z := κ.port d c.output) checked gate sup eval world fits body pre).1
  obtain ⟨base,live⟩ := install (c := c) (κ := κ) (d := d) safe image
  have atStart : InstalledAt P κ t slots c.output ⟨.active (expand κ b),t,h⟩ ⟨code,pc⟩ :=
    ⟨_,_,_,live.1,⟨_,0,by rw [live.2.1],.ready,by decide⟩,.refl live.1.2.2⟩
  obtain ⟨dst,play,_,cost,last⟩ := handoff agree atStart run plan
  have finish := ((execute_iff checked gate safe).mp run).preserves checked gate safe
  exact ⟨dst,play,last,last.live (c := c) (d := d) checked gate finish,
    custody sup finish,last.continues agree,cost⟩

/-- A certificate for a named source includes its terminal values, lifetime
    ledger and lowering to the graph. Any agreeing interpreter can start
    the two-way execution relation at that graph. -/
def ScheduleExact (source : Surface.Program) (initial : Sequence.State)
    (expected : Sequence.Result) (program : Branch.Program) (target : Branch.Code) : Prop :=
  LiveRevision.Correct source initial expected target ∧
  ∀ {V W : Type} (P : Program V) (κ : Codec V) (t : Clock W) (slots : Slots),
    Installed.fits slots initial.owned →
    let start : Node V W := ⟨.active (expand κ program),t,⟨initial.owned,{}⟩⟩
    InstalledAt P κ t slots expected start ⟨target,0⟩ ∧
    ∀ (g : Gate V W) (loans : Lifetime.Loans), κ.agrees P →
      Continues P g loans slots start ⟨target,0⟩

theorem schedule_exact (accepted : Surface.check source reserved initial = some expected)
    (spec : Surface.specialize source [] = some b)
    (image : Branch.matchCode code 0 b = true) :
    ScheduleExact source initial expected b code := by
  refine ⟨LiveRevision.source accepted spec image,?_⟩
  intro V W P κ t slots fits start
  have ready : Ready slots code 0 (Installed.start b initial) expected :=
    ⟨Surface.checked_specializes accepted spec,fits,Branch.matchCode_sound image⟩
  have ok : InstalledAt P κ t slots expected start ⟨code,0⟩ :=
    ⟨_,_,_,ready,.ready,.refl ready.2.2⟩
  exact ⟨ok,fun _ _ agree => ok.continues agree⟩

/-- The abstract graph replay and the erased table use precisely the same
    address, even when several rows represent indistinguishable futures. -/
theorem machine_dispatch (run : Branch.MachineRun code first rs last) :
    Installed.dispatch (table code) first.position rs = some (last.position,rs.length) := by
  induction run with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨_,fetch,next⟩ := EndpointTarget.step_position one
    simp [Installed.dispatch,fetch,next,ih]

/-- After a recorded prefix, replay and dispatch identify a single owner
    and row. That row supports another handoff without replaying the prefix. -/
def Recorded (loans : Lifetime.Loans) (slots : Slots) (out : Sequence.Result)
    (code : Branch.Code) (pc : Nat) (s : BranchExecution.State)
    (es : List Event) (u : BranchExecution.State) (dst : Nat) : Prop :=
  drive (table code) slots pc es = some dst ∧ replay loans (view s) es = some (view u) ∧
  Installed.dispatch (table code) pc (es.flatMap Event.replies) =
    some (dst,(es.flatMap Event.replies).length) ∧
  Ready slots code dst u out ∧
  ∀ {V W : Type} (P : Program V) (κ : Codec V) (t : Clock W) (g : Gate V W), κ.agrees P →
    let first : Node V W := ⟨.active (expand κ s.source.program),t,view s⟩
    let last : Node V W := ⟨.active (expand κ u.source.program),t,view u⟩
    (∃ ls, execute P g loans first ls = some last ∧ ls.flatMap Label.events = es ∧
      (ls.map Label.spent).sum = 0) ∧
      InstalledAt P κ t slots out last ⟨code,dst⟩ ∧ Continues P g loans slots last ⟨code,dst⟩

theorem recorded (ready : Ready slots code pc s out)
    (run : BranchExecution.Run loans s es u)
    (machine : Branch.MachineRun code ⟨pc,s.source.state⟩ (es.flatMap Event.replies)
      ⟨dst,u.source.state⟩) :
    Recorded loans slots out code pc s es u dst := by
  obtain ⟨replay,addr,drive,last⟩ := Installed.project ready run
  have erased := machine_dispatch machine
  have same : addr = dst := congrArg Prod.fst (Option.some.inj
    ((Installed.erase_guards drive).symm.trans erased))
  subst addr
  refine ⟨drive,replay,erased,last,?_⟩
  intro V W P κ t g agree first final
  obtain ⟨ls,steps,events,credit⟩ := reflect_trace (t := t) (g := g) agree run
  have cut : InstalledAt P κ t slots out final ⟨code,dst⟩ :=
    ⟨_,_,_,last,.ready,.refl last.2.2⟩
  exact ⟨⟨ls,steps.executes,events,credit⟩,cut,cut.continues agree⟩

end Koto.Kernel
