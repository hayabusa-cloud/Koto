import Proof.Audit

/-! A lexical resource program supplies the input to the open runner.
    A token can leave a local binder under a different name. Account for
    identity across both programs, including releases before handoff. -/
namespace Koto.Examples.Entry

open Sequence (Resource)
open Ground (Ty Val)
open LexicalOwnership (Row Eval check shape weight names)
open RunnerBoundary (owners)
open StagedExecution (Contract Supplies)
open Kernel (Argument Interface Program Gate Port Clock Safe Frontier execute enter)

def typeOf : Ty → RunnerBoundary.Ty
  | .unit => .pure .unit
  | .resource k => .handle k
  | .prod a b => .pair (typeOf a) (typeOf b)

def pack : {t : Ty} → Val t → RunnerBoundary.Term
  | _, .unit => .pure .unit
  | .resource k, .token n => .handle ⟨k,n⟩
  | _, .pair x y => .pair (pack x) (pack y)

theorem packed (v : Val t) :
    RunnerBoundary.Value (pack v) ∧ RunnerBoundary.Typed (pack v) (typeOf t) := by
  induction v with
  | unit => exact ⟨.pure .unit,.pure .unit⟩
  | token => exact ⟨.handle,.handle⟩
  | pair _ _ x y => exact ⟨.pair x.1 y.1,.pair x.2 y.2⟩

theorem identities (v : Val t) (r : Resource) : (owners (pack v)).count r = weight r v := by
  induction v <;> simp_all [pack,owners,weight,List.count_cons]

def inventory (row : Row) := row.map Prod.snd

variable {t : Ty} {v : Val t} {e : LexicalOwnership.Term t}
  {row residual : Row} {released : List Resource}

theorem balance (d : Eval .lexical row e v residual released) :
    (inventory row).Perm (owners (pack v) ++ inventory residual ++ released) := by
  apply List.perm_iff_count.mpr
  intro r
  rw [List.count_append,List.count_append,identities]
  exact d.conserves r

def contract (v : Val t) (residual : Row) (session : Option Sequence.Session)
    (out : Sequence.Result) : Contract :=
  ⟨typeOf t,⟨owners (pack v),session⟩,inventory residual,out⟩

theorem supply (unique : (inventory row).Nodup) (d : Eval .lexical row e v residual released) :
    Supplies (contract v residual session out) (pack v) := by
  have all := (balance d).nodup unique
  exact ⟨RunnerBoundary.judgment_iff.mpr
    ⟨(List.nodup_append.mp all).1,(packed v).2,.refl _⟩,rfl⟩

/-- Executable checking provides both the owned argument and a
    residual of exactly the inferred name and kind schema. -/
theorem prepare (unique : (inventory row).Nodup) (ok : check e (shape row) = some rest)
    (session : Option Sequence.Session) (out : Sequence.Result) :
    ∃ v residual released, Eval .lexical row e v residual released ∧
      shape residual = rest ∧ names residual ⊆ names row ∧
      Supplies (contract v residual session out) (pack v) ∧
      (inventory row).Perm (owners (pack v) ++ inventory residual ++ released) := by
  obtain ⟨x,r,freed,d,eq⟩ := LexicalOwnership.check_realizes _ _ ok
  exact ⟨x,r,freed,d,eq,d.outer_names,supply unique d,balance d⟩

variable {V W : Type} {P : Program V} {I : Interface V} {g : Gate V W}
    {Z : Port V} {start : Clock W} {readout : RunnerBoundary.Term → V}
    {ambient : W → Prop} {slots : Installed.Slots}

/-- The four parts are disjoint also when the argument returns a pair,
    the runner is parked, or the live host is awaiting a final completion. -/
theorem conservation (unique : (inventory row).Nodup)
    (d : Eval .lexical row e v residual released)
    (checked : Kernel.Checked I P) (gate : g.Valid I ambient)
    (world : ambient start.world) (schema : Installed.fits slots (inventory row))
    (body : Kernel.Typed I [Argument (contract v residual session out) readout]
      Z.effects ⟨owners (pack v),session⟩ p Z.result Z.finish)
    (ran : execute P g loans (enter p readout (pack v) start) ls = some m) :
    Safe I ambient slots loans (owners (pack v)) Z m ∧ Frontier P g loans Z m ∧
    (inventory row).Perm (m.host.held ++ m.host.ledger.retired ++ inventory residual ++ released) ∧
    (m.host.held ++ m.host.ledger.retired ++ inventory residual ++ released).Nodup ∧
    (∀ k ∈ m.host.ledger.live, ∀ r ∈ loans k, r ∈ m.host.held) := by
  have order := balance d
  have fits : Installed.fits slots (owners (pack v)) := by
    intro r mem
    exact schema r (order.mem_iff.mpr (by simp [mem]))
  have sup := supply (session := session) (out := out) unique d
  obtain ⟨safe,next,custody,_⟩ :=
    Kernel.executable_soundness (Z := Z) (readout := readout) (p := p)
      checked gate sup (.value (packed v).1) world fits body ran
  have perm : (owners (pack v)).Perm (m.host.held ++ m.host.ledger.retired) :=
    (List.perm_ext_iff_of_nodup (List.nodup_append.mp sup.1.1).1
      (List.nodup_append.mp custody.1).1).mpr custody.2.1
  have total := order.trans ((perm.append_right _).append_right _)
  exact ⟨safe,next,total,total.nodup unique,custody.2.2⟩

#koto_audit packed
#koto_audit balance
#koto_audit prepare
#koto_audit conservation

end Koto.Examples.Entry

/-! Equality of the interpreter and table histories of a named endpoint.
    After a poll, a bind or branch can still be pending. Host events may
    arrive anywhere in this interval, including at the end of a prefix. -/
namespace Koto.Examples.Named

open Kernel (Codec Program Gate Clock Term Node Label Steps expand advance execute)
open Installed (Slots Host view start Ready drive replay)
open BranchExecution (Event State)
open EndpointTarget (table)

variable {V W : Type} {κ : Codec V} {P : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {time : Clock W} {s u : State} {p : Term V}
  {out : Sequence.Result} {n : Node V W} {slots : Slots} {code : Branch.Code}

def atTerm (p : Term V) (time : Clock W) (s : State) : Node V W :=
  ⟨.active p,time,view s⟩

def Aligned (κ : Codec V) (P : Program V) (time : Clock W) (s : State) (n : Node V W) :=
  ∃ p, n = atTerm p time s ∧ Steps P p (expand κ s.source.program)

/-- Unbounded preparation is the union of the bounded cuts. Use the
    two-step bound for all subsequent polls, even when already ready. -/
theorem aligned_iff : Aligned κ P time s n ↔
    ∃ limit, 2 ≤ limit ∧ Kernel.AtCut P κ time s n limit := by
  have count {p : Term V} (steps : Steps P p (expand κ s.source.program)) :
      ∃ k, Kernel.Align P κ s.source.program p k := by
    generalize eq : expand κ s.source.program = q at steps
    induction steps with
    | nil => subst_vars; exact ⟨_,.ready⟩
    | cons one _ ih =>
      obtain ⟨_,a⟩ := ih eq
      exact ⟨_,.step one a⟩
  constructor
  · rintro ⟨p,rfl,steps⟩
    obtain ⟨k,a⟩ := count steps
    exact ⟨max k 2,Nat.le_max_right ..,p,k,rfl,a,Nat.le_max_left ..⟩
  · rintro ⟨_,_,p,k,rfl,a,bound⟩
    clear bound
    refine ⟨_,rfl,?_⟩
    induction a with
    | ready => exact .nil
    | step one _ ih => exact .cons one ih

theorem poll (agree : κ.agrees P) (typed : Branch.Typed s.source.program s.source.state out)
    (ok : advance P g loans (atTerm (expand κ s.source.program) time s)
      (.io (.poll a r)) = some n) :
    ∃ t, BranchExecution.Step loans s (.poll a r) t ∧ Aligned κ P time t n := by
  obtain ⟨_,step,last⟩ := Kernel.project_io agree (Nat.le_refl 2) typed
    (Kernel.AtCut.ready (t := time)) ok
  exact ⟨_,step,aligned_iff.mpr ⟨_,Nat.le_refl 2,last⟩⟩

theorem Aligned.one (agree : κ.agrees P)
    (typed : Branch.Typed s.source.program s.source.state out)
    (here : Aligned κ P time s m) (ok : advance P g loans m l = some n) :
    ∃ t, BranchExecution.Run loans s l.events t ∧ Aligned κ P time t n := by
  obtain ⟨_,large,cut⟩ := aligned_iff.mp here
  cases l with
  | io =>
    obtain ⟨_,step,last⟩ := Kernel.project_io agree large typed cut ok
    exact ⟨_,.cons step .nil,aligned_iff.mpr ⟨_,large,last⟩⟩
  | silent | save | resume =>
    exact ⟨_,.nil,aligned_iff.mpr ⟨_,large,Kernel.project_control cut rfl ok⟩⟩

theorem simulate (agree : κ.agrees P)
    (checked : Branch.check s.source.program s.source.state = some out)
    (here : Aligned κ P time s m) (ok : execute P g loans m ls = some n) :
    ∃ t, BranchExecution.Run loans s (ls.flatMap Label.events) t ∧ Aligned κ P time t n := by
  obtain ⟨_,large,cut⟩ := aligned_iff.mp here
  obtain ⟨_,run,last⟩ := Kernel.project_source agree large checked cut ok
  exact ⟨_,run,aligned_iff.mpr ⟨_,large,last⟩⟩

/-- The only projection drops internal labels. The host at the end of
    the prefix, as well as every I/O event, remains observable. -/
def History (κ : Codec V) (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (time : Clock W) (s : State) (es : List Event) (h : Host) :=
  Kernel.Future P g loans (atTerm (expand κ s.source.program) time s) es h

theorem histories (agree : κ.agrees P) (ready : Ready slots code pc s out) :
    History κ P g loans time s es h ↔
      (drive (table code) slots pc es).isSome ∧ replay loans (view s) es = some h :=
  Kernel.future_iff agree ready (Kernel.AtCut.ready (t := time))

/-- Every checked named endpoint has a concrete layout. The trace
    comparison holds for any other matched graph, including shared tails. -/
theorem compile {src : Surface.Program} {st : Sequence.State}
    (agree : κ.agrees P) (checked : Surface.check src forbidden st = some out)
    (schema : Installed.fits slots st.owned) :
    ∃ b, Surface.specialize src [] = some b ∧
      (∀ I d, Kernel.Typed I [] d st (expand κ b) (κ.port d out).result out.state) ∧
      Branch.matchCode (Installed.layout b 0) 0 b = true ∧
      ∀ code, Branch.matchCode code 0 b = true →
      ∀ (g : Gate V W) (time : Clock W) loans es h,
        History κ P g loans time (start b st) es h ↔
          (drive (table code) slots 0 es).isSome ∧ replay loans ⟨st.owned,{}⟩ es = some h := by
  obtain ⟨b,rel⟩ := (Surface.check_iff.mp checked).2.specializable Surface.EnvModels.empty
  have spec := Surface.specialize_complete rel
  have good := Surface.checked_specializes checked spec
  exact ⟨b,spec,fun _ _ => Kernel.expand_iff.mpr (Branch.check_iff.mp good).2,
    Installed.layout_checked b,fun _ image _ _ _ _ _ =>
      histories (s := start b st) agree ⟨good,schema,Branch.matchCode_sound image⟩⟩

theorem source {src : Surface.Program} {st : Sequence.State} {b : Branch.Program}
    (agree : κ.agrees P) (checked : Surface.check src forbidden st = some out)
    (spec : Surface.specialize src [] = some b) (image : Branch.matchCode code 0 b = true)
    (schema : Installed.fits slots st.owned)
    (seen : History κ P g loans time (start b st) es h) :
    Lifetime.Safe loans h.ledger ∧ Lifetime.WellFormed h.ledger ∧
    ∃ dst q env t, Surface.Run ⟨src,[],st⟩ (es.flatMap Event.replies) ⟨q,env,t.source.state⟩ ∧
      Surface.Specializes q env t.source.program ∧ Ready slots code dst t out ∧ view t = h ∧
      Installed.dispatch (table code) 0 (es.flatMap Event.replies) =
        some (dst,(es.flatMap Event.replies).length) := by
  have ready : Ready slots code 0 (start b st) out :=
    ⟨Surface.checked_specializes checked spec,schema,Branch.matchCode_sound image⟩
  obtain ⟨success,host⟩ := (histories agree ready).mp seen
  obtain ⟨_,driver⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨q,env,t,run,rel,post,same,safe,wf,_⟩ :=
    Installed.source checked spec image schema driver host
  exact ⟨safe,wf,_,q,env,t,run,rel,post,same,Installed.erase_guards driver⟩

/-- A returned value must agree with the numeric result in the final row.
    The comparison fixes the whole host, including outstanding loans. -/
theorem terminal (agree : κ.agrees P) (ready : Ready slots code pc s out) :
    (∃ ls, execute P g loans (atTerm (expand κ s.source.program) time s) ls =
        some ⟨.active (.ret (.lit x)),time,h⟩ ∧ ls.flatMap Label.events = es) ↔
    ∃ dst v, drive (table code) slots pc es = some dst ∧ replay loans (view s) es = some h ∧
      code[dst]? = some (.ret v) ∧ κ.encode v = x := by
  constructor
  · rintro ⟨ls,ok,rfl⟩
    obtain ⟨⟨⟨b,st⟩,life⟩,run,p,eq,steps⟩ :=
      simulate (time := time) (s := s) agree ready.1 ⟨_,rfl,.nil⟩ ok
    obtain ⟨host,dst,driver,_,_,rep⟩ := Installed.project ready run
    cases eq
    have endEq : Term.ret (.lit x) = expand κ b := by
      generalize last : expand κ b = q at *
      cases steps with
      | nil => rfl
      | cons step _ => cases step
    cases rep with
    | pure fetch => exact ⟨dst,_,driver,host,fetch,by simpa [expand] using endEq.symm⟩
    | seq | receive => contradiction
  · rintro ⟨dst,v,driver,host,ret,rfl⟩
    obtain ⟨t,run,post,rfl⟩ := Installed.reconstruct ready driver host
    obtain ⟨ls,interp,events,_⟩ := Kernel.reflect_trace (t := time) (g := g) agree run
    have op : t.source.program = .pure v := by
      rcases t with ⟨⟨b,st⟩,life⟩
      have rep : Branch.Represents code dst b := post.2.2
      cases rep with
      | pure fetch => cases Option.some.inj (fetch.symm.trans ret); rfl
      | seq fetch | receive fetch => simp [fetch] at ret
    rw [op] at interp
    exact ⟨ls,interp.executes,events⟩

/-- A checked source has a layout even when the future schedule of
    revisions is unknown. Every matching layout has the same finite
    interpreter histories, including prefixes ending inside a branch. -/
theorem live_compile {src : Surface.Program} {st : Sequence.State}
    (agree : κ.agrees P) (checked : Surface.check src forbidden st = some out)
    (schema : Installed.fits slots st.owned) :
    ∃ b, Surface.specialize src [] = some b ∧
      Branch.matchCode (Installed.layout b 0) 0 b = true ∧
      ∀ graph, Branch.matchCode graph 0 b = true →
        LiveRevision.Correct src st out graph ∧
        ∀ (g : Gate V W) (time : Clock W) loans es h (plan : LiveRevision.Plan graph es),
          History κ P g loans time (start b st) es h ↔
            (plan.play slots 0).isSome ∧ replay loans ⟨st.owned,{}⟩ es = some h := by
  obtain ⟨b,spec,_,layout,_⟩ := compile (W := W) agree checked schema
  refine ⟨b,spec,layout,fun graph image => ?_⟩
  have exactness := Kernel.schedule_exact checked spec image
  exact ⟨exactness.1, fun g time loans _ _ plan =>
    (exactness.2 P κ time slots schema).2 g loans agree plan⟩

private theorem same_return (eq : LiveRevision.Same a b) :
    a.code[a.pc]? = some (.ret v) ↔ b.code[b.pc]? = some (.ret v) := by
  obtain ⟨_,_,l,r,same⟩ := eq
  rw [← Installed.returned,← Installed.returned,← Option.map_eq_some_iff,
    ← Option.map_eq_some_iff,EndpointBehavior.same_offer l r same]

/-- The return belongs to the image actually installed at the end of
    the schedule. Both directions keep the complete host snapshot. -/
theorem live_terminal (agree : κ.agrees P) (ready : Ready slots code pc s out)
    (plan : LiveRevision.Plan code es) :
    (∃ ls, execute P g loans (atTerm (expand κ s.source.program) time s) ls =
        some ⟨.active (.ret (.lit x)),time,h⟩ ∧ ls.flatMap Label.events = es) ↔
    ∃ dst v, plan.play slots pc = some dst ∧ replay loans (view s) es = some h ∧
      dst.code[dst.pc]? = some (.ret v) ∧ κ.encode v = x := by
  rw [terminal agree ready]
  constructor
  · rintro ⟨i,v,driver,host,ret,enc⟩
    have sim := LiveRevision.simulation (slots := slots) plan (.refl ready.2.2)
    rw [driver] at sim
    generalize plan.play slots pc = r at sim ⊢
    cases sim with
    | some rel => exact ⟨_,v,rfl,host,(same_return rel).mp ret,enc⟩
  · rintro ⟨dst,v,play,host,ret,enc⟩
    obtain ⟨i,driver,rel⟩ := LiveRevision.uninterrupted plan ready.2.2 play
    exact ⟨i,v,driver,host,(same_return rel).mpr ret,enc⟩

#koto_audit live_compile
#koto_audit live_terminal
#koto_audit terminal
#koto_audit poll
#koto_audit Aligned.one
#koto_audit simulate
#koto_audit aligned_iff
#koto_audit histories
#koto_audit compile
#koto_audit source

end Koto.Examples.Named

/-! A new worker can start between the poll and the branch test.
    A completion for the original owner's buffer can arrive there too. -/
namespace Koto.Examples.Cutover
open Kernel (Program Codec Gate Clock Node Label expand execute Future InstalledAt)
open StagedExecution.Example (buf request kinds borrows loan release)
open Installed (layout layout_checked)
open LiveRevision (Plan)

private def finish (vote : Bool) : Branch.Program :=
  .seq (.release buf) (.seq .close (.pure (.bool vote)))

private def round : Branch.Program := .receive (finish true) (finish false)
private def input : Sequence.State := ⟨[buf], some (.recv .bool .end)⟩
private def output : Sequence.Result := ⟨.bool,⟨[],none⟩⟩
private def begin : BranchExecution.Event := .host (.admit request)
private def vote : BranchExecution.Event := .poll (.recv .bool) ⟨⟨1,.ok⟩,true⟩
private def settled : BranchExecution.Event := .host (.cqe request false)
private def released : Installed.Host := ⟨[],{issued := [request],retired := [buf]}⟩
-- The replacement stores the false arm first. The true arm moves from row 1 to row 4.
private def revised : Branch.Code :=
  .receive 4 1 :: (layout (finish false) 1 ++ layout (finish true) 4)
private def worker : LiveRevision.Cursor := ⟨revised,4⟩

private def move : Plan (layout round 0) [begin,vote] :=
  .input begin (.input vote (.change _ (LiveRevision.direct
    (Branch.matchCode_sound (layout_checked round))
    (Branch.matchCode_sound (by decide : Branch.matchCode revised 0 round = true))) .stop .stop))

/-- Release is the new worker's first instruction. The owner must still
    see a terminal completion before the worker may commit it. -/
theorem pending {P : Program V} {κ : Codec V} (agree : κ.agrees P)
    (t : Clock W) (g : Gate V W) :
    ∃ j, execute P g borrows ⟨.active (expand κ round),t,⟨[buf],{}⟩⟩
        [.io begin,.io vote] = some j ∧
      InstalledAt P κ t kinds output j worker ∧ j.host = loan ∧
      (¬ ∃ h, Future P g borrows j [release] h) ∧
      Future P g borrows j [settled,release] released ∧
      ∃ n, execute P g borrows j [.silent,.io settled] = some n ∧
        InstalledAt P κ t kinds output n worker ∧ Future P g borrows n [release] released := by
  have rep := Branch.matchCode_sound (layout_checked round)
  have ok : InstalledAt P κ t kinds output
      ⟨.active (expand κ round),t,⟨[buf],{}⟩⟩ ⟨layout round 0,0⟩ :=
    ⟨_,_,Installed.start round input,⟨by decide,by simp [Installed.start,Installed.fits,
      Installed.view,input,kinds,buf],rep⟩,.ready,.refl rep⟩
  have ran : ∃ j, execute P g borrows ⟨.active (expand κ round),t,⟨[buf],{}⟩⟩
      [.io begin,.io vote] = some j ∧ j.host = loan ∧
      ∃ n, execute P g borrows j [.silent,.io settled] = some n := ⟨_,rfl,rfl,_,rfl⟩
  obtain ⟨j,ran,owner,n,step⟩ := ran
  obtain ⟨dst,play,_,_,after⟩ := Kernel.handoff agree ok ran move
  have here : dst = worker := Option.some.inj (play.symm.trans rfl)
  subst dst
  refine ⟨j,ran,after,owner,?_,?_,n,step,?_⟩
  · rintro ⟨h,early⟩
    have took := ((after.continues agree) (.input release .stop) |>.mp early).2
    rw [owner] at took
    contradiction
  · refine ((after.continues agree) (.input settled (.input release .stop))).mpr ⟨rfl,?_⟩
    rw [owner]
    rfl
  · obtain ⟨_,kept,replayed,_,next⟩ := Kernel.handoff agree after step (.input settled .stop)
    cases Option.some.inj kept
    refine ⟨next,((next.continues agree) (.input release .stop)).mpr ⟨rfl,?_⟩⟩
    rw [owner] at replayed
    have ledger : n.host = ⟨[buf],{issued := [request]}⟩ :=
      Option.some.inj (replayed.symm.trans rfl)
    rw [ledger]
    rfl

#koto_audit pending

end Koto.Examples.Cutover
