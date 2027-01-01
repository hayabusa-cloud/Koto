import Proof.KernelArtifact
import Proof.BranchMachine

/-! A named endpoint and its owner see the same event histories before and
    after specialization. The source reads expressions in its environment.
    Only the installed worker consults the instruction table. -/
namespace Koto.Surface

open Sequence (Action Value State Result)
open Branch (Reply Represents)
open BranchExecution (Event)
open HandlerCut (Frontier frontier)
open EndpointBehavior (normal)

/-- Inspect only the selected path up to the next poll or return. -/
def inspect : Program → Env → Option Frontier
  | .pure e, env => (e.eval env).map Frontier.returned
  | .action a _, _ => some (.offered a)
  | .send e _, env => (e.eval env).map fun v => .offered (.send v)
  | .receive ty _ _, _ => some (.offered (.recv ty))
  | .define x e p, env => (e.eval env).bind fun v => inspect p ((x,v) :: env)
  | .branch e yes no, env => (e.eval env).bind fun
    | .unit => none
    | .bool true => inspect yes env
    | .bool false => inspect no env

variable {p : Program} {env : Env} {b : Branch.Program}

theorem Specializes.inspect_eq (sp : Specializes p env b) :
    inspect p env = some (frontier b) := by
  induction sp with
  | pure ev | send ev => simp [inspect,ev,frontier]
  | action | unit | bool => rfl
  | define ev _ ih => simp [inspect,ev,ih]
  | @branch bit _ _ _ _ _ ev _ ih => cases bit <;> simpa [inspect,ev] using ih

/-- A definition rolls back on a retry. A selected branch can instead
    keep its arm. In either case the specialized residual is unchanged. -/
theorem Step.specialize (step : Step c reply d) (sp : Specializes c.program c.env b) :
    ∃ q, Branch.Step ⟨b,c.state⟩ reply ⟨q,d.state⟩ ∧ Specializes d.program d.env q := by
  induction step generalizing b with
  | action valid =>
    cases sp with
    | action tail => exact ⟨_,.commit valid,tail⟩
  | send ev valid =>
    cases sp with
    | send same tail =>
      cases Option.some.inj (ev.symm.trans same)
      exact ⟨_,.commit valid,tail⟩
  | unit valid =>
    cases sp with
    | unit tail => exact ⟨_,.commit valid,tail⟩
  | @bool _ _ _ _ _ _ bit valid =>
    cases sp with
    | bool yes no =>
      refine ⟨_,.receive valid,?_⟩
      cases bit <;> assumption
  | wait active pending =>
    refine ⟨_,.wait ?_ pending,sp⟩
    cases active <;> cases sp <;> intro _ eq <;> cases eq
  | defineOk ev _ _ ih =>
    cases sp with
    | define same body =>
      cases Option.some.inj (ev.symm.trans same)
      exact ih body
  | defineWait ev pending _ ih =>
    have original := sp
    cases sp with
    | define same body =>
      cases Option.some.inj (ev.symm.trans same)
      obtain ⟨_,run,_⟩ := ih body
      cases run with
      | commit | receive => exact False.elim (pending rfl)
      | wait active => exact ⟨_,.wait active pending,original⟩
  | branch ev _ ih =>
    cases sp with
    | branch same arm =>
      cases Option.some.inj (ev.symm.trans same)
      exact ih arm

theorem Run.machine (run : Run c replies d)
    (sp : Specializes c.program c.env b) (rep : Represents code pc b) :
    ∃ dst q, Branch.machineExecute code ⟨pc,c.state⟩ replies = some ⟨dst,d.state⟩ ∧
      Specializes d.program d.env q ∧ Represents code dst q := by
  induction run generalizing b pc with
  | nil => exact ⟨_,_,rfl,sp,rep⟩
  | cons step _ ih =>
    obtain ⟨_,first,next⟩ := step.specialize sp
    obtain ⟨_,advance,tail⟩ := first.machine_step rep
    obtain ⟨dst,q,endRun,last,atEnd⟩ := ih next tail
    exact ⟨dst,q,by simp [Branch.machineExecute,Branch.machineAdvance_iff.mpr advance,endRun],
      last,atEnd⟩

theorem Returns.inspect_eq (ret : Returns p env v) :
    inspect p env = some (.returned v) := by
  induction ret with
  | pure ev => simp [inspect,ev]
  | define ev _ ih => simp [inspect,ev,ih]
  | @branch bit _ _ _ _ _ ev _ ih => cases bit <;> simpa [inspect,ev] using ih

theorem return_iff (sp : specialize p env = some b) (rep : Represents code pc b) :
    (∃ q names, Run ⟨p,env,s⟩ replies ⟨q,names,after⟩ ∧ Returns q names v) ↔
      ∃ j, Branch.machineExecute code ⟨pc,s⟩ replies = some ⟨j,after⟩ ∧
        code[j]? = some (.ret v) := by
  constructor
  · rintro ⟨_,_,run,ret⟩
    obtain ⟨_,q,path,rest,last⟩ := run.machine (specialize_sound sp) rep
    have eq := Option.some.inj (rest.inspect_eq.symm.trans ret.inspect_eq)
    refine ⟨_,path,?_⟩
    cases q with
    | pure => cases eq; cases last; assumption
    | seq | receive => cases eq
  · rintro ⟨_,path,ret⟩
    exact machine_source_return sp rep (Branch.machineExecute_iff.mp path) ret

/-- Owner events can arrive between any two polls, even after a return.
    A release passes through the same retirement check as the owner. -/
inductive History (loans : Lifetime.Loans) :
    Config → Lifetime.State → List Event → Config → Lifetime.State → Prop where
  | nil : History loans c l [] c l
  | host (allowed : Execution.HostAllowed loans c.state e) (update : Lifetime.Step loans l e m)
      (tail : History loans c m es d k) : History loans c l (.host e :: es) d k
  | poll (offer : inspect c.program c.env = some (.offered a)) (step : Step c r n)
      (update : if r.observation.control = .ok then Execution.Flow loans a l m else m = l)
      (tail : History loans n m es d k) : History loans c l (.poll a r :: es) d k

variable {c d : Config} {loans : Lifetime.Loans} {l k : Lifetime.State} {es : List Event}

private theorem poll (step : Branch.Step u r v) (offer : frontier u.program = .offered a)
    (update : if r.observation.control = .ok then Execution.Flow loans a l m else m = l) :
    BranchExecution.Step loans ⟨u,l⟩ (.poll a r) ⟨v,m⟩ := by
  cases step with
  | commit valid => cases offer; exact .commit valid update
  | receive valid =>
    cases offer
    change m = l at update
    cases update
    exact .receive valid
  | @wait b _ _ _ _ active pending =>
    simp [pending] at update
    cases update
    cases b with
    | pure => exact False.elim (active _ rfl)
    | seq => cases offer; exact .wait pending
    | receive => cases offer; exact .waitReceive pending

theorem History.specialize (run : History loans c l es d k)
    (sp : Specializes c.program c.env b) :
    ∃ q, BranchExecution.Run loans ⟨⟨b,c.state⟩,l⟩ es ⟨⟨q,d.state⟩,k⟩ ∧
      Specializes d.program d.env q := by
  induction run generalizing b with
  | nil => exact ⟨_,.nil,sp⟩
  | host allowed update _ ih =>
    obtain ⟨_,tail,rest⟩ := ih sp
    exact ⟨_,.cons (.host allowed update) tail,rest⟩
  | poll offer step update _ ih =>
    obtain ⟨_,head,next⟩ := step.specialize sp
    obtain ⟨_,tail,rest⟩ := ih next
    have tag := Option.some.inj (sp.inspect_eq.symm.trans offer)
    exact ⟨_,.cons (Surface.poll head tag update) tail,rest⟩

theorem Specializes.history {u v : BranchExecution.State}
    (run : BranchExecution.Run loans u es v) (sp : Specializes p env u.source.program) :
    ∃ q names, History loans ⟨p,env,u.source.state⟩ u.lifetime es
      ⟨q,names,v.source.state⟩ v.lifetime ∧ Specializes q names v.source.program := by
  induction run generalizing p env with
  | nil => exact ⟨_,_,.nil,sp⟩
  | @cons u e n _ _ first _ ih =>
    have offer := sp.inspect_eq
    cases first with
    | host allowed update =>
      obtain ⟨_,_,tail,rest⟩ := ih sp
      exact ⟨_,_,.host allowed update tail,rest⟩
    | @commit a l m q s progress bit after valid update =>
      obtain ⟨_,_,step,next⟩ := sp.source_step (.commit (progress := progress) (value := bit) valid)
      obtain ⟨_,_,tail,rest⟩ := ih next
      exact ⟨_,_,.poll offer step update tail,rest⟩
    | @receive s after yes no l progress bit valid =>
      obtain ⟨_,_,step,next⟩ := sp.source_step (.receive (progress := progress) (value := bit) valid)
      obtain ⟨_,_,tail,rest⟩ := ih next
      exact ⟨_,_,.poll offer step rfl tail,rest⟩
    | @wait _ _ s _ progress bit _ pending | @waitReceive _ _ s _ progress bit _ pending =>
      obtain ⟨_,_,step,next⟩ := sp.source_step (s := s)
        (.wait (progress := progress) (value := bit) (by intro _ eq; cases eq) pending)
      obtain ⟨_,_,tail,rest⟩ := ih next
      exact ⟨_,_,.poll offer step (by simp [pending]) tail,rest⟩

def Observes (loans : Lifetime.Loans) (c : Config) (l : Lifetime.State)
    (es : List Event) (f : Frontier) (s : State) (k : Lifetime.State) : Prop :=
  ∃ q names, History loans c l es ⟨q,names,s⟩ k ∧ inspect q names = some f

theorem Specializes.observations (sp : Specializes c.program c.env b) :
    Observes loans c l es f s k ↔ HandlerCut.Observes loans ⟨⟨b,c.state⟩,l⟩ es f s k := by
  constructor
  · rintro ⟨_,_,run,last⟩
    obtain ⟨_,path,rest⟩ := run.specialize sp
    exact ⟨_,path,Option.some.inj (rest.inspect_eq.symm.trans last)⟩
  · rintro ⟨_,path,rfl⟩
    obtain ⟨_,_,run,rest⟩ := Specializes.history path sp
    exact ⟨_,_,run,rest.inspect_eq⟩

/-- A freely responding host can distinguish exactly the unequal normal
    forms, even from a cut with outstanding loans. -/
theorem equivalent_iff (left : Specializes p env b) (right : Specializes q names other)
    (typed : Branch.Typed b s out) (wf : s.WF) (fresh : EndpointBehavior.Fresh s l) :
    (∀ events f after ledger,
      Observes loans ⟨p,env,s⟩ l events f after ledger ↔
      Observes loans ⟨q,names,s⟩ l events f after ledger) ↔ normal b = normal other := by
  rw [← EndpointBehavior.physical_iff (loans := loans) typed wf fresh]
  unfold HandlerCut.Equivalent
  simp only [Specializes.observations (c := ⟨p,env,s⟩) left,
    Specializes.observations (c := ⟨q,names,s⟩) right]

open Installed (Host Slots Ready replay)
open LiveRevision (Cursor Plan)
open EndpointTarget (table)
variable {slots : Slots} {out : Result} {src dst : Cursor} {h : Host}

def owner (c : Config) (l : Lifetime.State) : Host := ⟨c.state.owned,l⟩

/-- The current source and worker may have different residual syntax.
    This relation contains no prefix or original layout. -/
def Cut (slots : Slots) (out : Result) (c : Config) (l : Lifetime.State) (src : Cursor) : Prop :=
  ∃ b q, Specializes c.program c.env b ∧ normal b = normal q ∧
    Ready slots src.code src.pc ⟨⟨q,c.state⟩,l⟩ out

def tag : Frontier → Nat
  | .offered a => EndpointTarget.actionTag a
  | .returned v => EndpointTarget.valueTag v

theorem Cut.visible (cut : Cut slots out c l src) :
    (table src.code)[src.pc]?.map EndpointTarget.Row.offer = (inspect c.program c.env).map tag := by
  obtain ⟨_,_,sp,same,_,_,rep⟩ := cut
  rw [sp.inspect_eq,EndpointBehavior.same_frontier same]
  cases rep <;> simp_all only [EndpointTarget.fetch,EndpointTarget.row,Option.map_some,
    frontier,tag,EndpointTarget.actionTag]

/-- Every named history runs on every checked plan. Erased dispatch reads
    one row per poll, including retries, and none for owner-only events. -/
theorem Cut.forward (cut : Cut slots out c l src) (plan : Plan src.code es)
    (run : History loans c l es d k) :
    ∃ dst, plan.play slots src.pc = some dst ∧ replay loans (owner c l) es = some (owner d k) ∧
      Cut slots out d k dst ∧ plan.erase.run (table src.code).toArray src.pc =
        some ((table dst.code).toArray,dst.pc,(es.flatMap Event.replies).length) := by
  obtain ⟨_,_,sp,same,ready⟩ := cut
  obtain ⟨_,path,rest⟩ := run.specialize sp
  obtain ⟨_,actual,aligned⟩ := EndpointBehavior.physical_run same path
  obtain ⟨record,j,driver,live⟩ := Installed.project ready actual
  have sim := LiveRevision.simulation (slots := slots) plan (.refl ready.2.2)
  rw [driver] at sim
  cases played : plan.play slots src.pc with
  | none => rw [played] at sim; cases sim
  | some dst =>
    rw [played] at sim
    cases sim with
    | some rel =>
      obtain ⟨_,eq,last⟩ := rel.transfer live
      exact ⟨_,rfl,record,⟨_,_,rest,aligned.trans eq,last⟩,LiveRevision.erase_guards plan played⟩

theorem Cut.backward (cut : Cut slots out c l src) (plan : Plan src.code es)
    (played : plan.play slots src.pc = some dst) (record : replay loans (owner c l) es = some h) :
    ∃ d k, History loans c l es d k ∧ owner d k = h ∧ Cut slots out d k dst := by
  obtain ⟨_,_,sp,same,ready⟩ := cut
  obtain ⟨_,driver,rel⟩ := LiveRevision.uninterrupted plan ready.2.2 played
  obtain ⟨_,actual,live,snapshot⟩ := Installed.reconstruct ready driver record
  obtain ⟨_,path,aligned⟩ := EndpointBehavior.physical_run same.symm actual
  obtain ⟨_,_,run,rest⟩ := Specializes.history path sp
  obtain ⟨_,eq,last⟩ := rel.transfer live
  exact ⟨_,_,run,snapshot,_,_,rest,aligned.symm.trans eq,last⟩

theorem Cut.exact (cut : Cut slots out c l src) (plan : Plan src.code es) :
    (∃ d k, History loans c l es d k ∧ owner d k = h) ↔
      (plan.play slots src.pc).isSome ∧ replay loans (owner c l) es = some h := by
  constructor
  · rintro ⟨_,_,run,rfl⟩
    obtain ⟨_,played,record,_⟩ := cut.forward plan run
    exact ⟨Option.isSome_iff_exists.mpr ⟨_,played⟩,record⟩
  · rintro ⟨played,record⟩
    obtain ⟨_,play⟩ := Option.isSome_iff_exists.mp played
    obtain ⟨_,_,run,snapshot,_⟩ := cut.backward plan play record
    exact ⟨_,_,run,snapshot⟩

open Kernel.Artifact (Loaded lower)

/-- The word read by an installed driver is the named source's offer or
    return. Array and Wasm drivers have different address conventions. -/
theorem Cut.offer (cut : Cut slots out c l src) (loaded : Loaded src m) :
    ∃ f, ∃ storage : EndpointABI.Storage, inspect c.program c.env = some f ∧
      m.driver m.pc .offer = some (tag f,storage.header ++ [storage.address (3*m.pc)]) := by
  have visible := cut.visible
  obtain ⟨_,_,sp,_⟩ := cut
  obtain ⟨same,_,storage,impl⟩ := loaded
  rw [sp.inspect_eq,Option.map_some] at visible
  obtain ⟨row,fetch,eq⟩ := Option.map_eq_some_iff.mp visible
  refine ⟨_,storage,sp.inspect_eq,?_⟩
  rw [same,impl,EndpointABI.spec,fetch,← eq]
  rfl

theorem Cut.rendered (cut : Cut slots out c l src) (plan : Plan src.code es)
    (made : lower format plan = some script) (start : Loaded src m) :
    (∃ d k, History loans c l es d k ∧ owner d k = h) ↔
      (script.run slots m).isSome ∧ replay loans (owner c l) es = some h := by
  rw [cut.exact plan]
  have law := Kernel.Artifact.execution (slots := slots) (pc := src.pc) made start
  generalize plan.play slots src.pc = x, script.run slots m = y at *
  cases law <;> rfl

/-- Reuse the final machine directly, including when its language or
    layout has changed. Neither part needs the old driver on the next run. -/
theorem Cut.resume (cut : Cut slots out c l src) (plan : Plan src.code es)
    (made : lower format plan = some script) (start : Loaded src m)
    (played : script.run slots m = some last) (record : replay loans (owner c l) es = some h) :
    ∃ d k dst, History loans c l es d k ∧ owner d k = h ∧ Cut slots out d k dst ∧
      Loaded dst last := by
  have law := Kernel.Artifact.execution (slots := slots) (pc := src.pc) made start
  rw [played] at law
  generalize eq : plan.play slots src.pc = x at law
  cases law with
  | both installed =>
    obtain ⟨_,_,run,snapshot,live⟩ := cut.backward plan eq record
    exact ⟨_,_,_,run,snapshot,live,installed⟩

theorem entry (accepted : check p reserved s = some out) (sp : specialize p [] = some b)
    (image : Branch.matchCode code 0 b = true) (fits : Installed.fits slots s.owned) :
    Cut slots out ⟨p,[],s⟩ {} ⟨code,0⟩ :=
  ⟨b,b,specialize_sound sp,rfl,checked_specializes accepted sp,fits,Branch.matchCode_sound image⟩

end Koto.Surface
