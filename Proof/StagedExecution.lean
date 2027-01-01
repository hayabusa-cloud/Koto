import Proof.ResourceFrame
import Proof.EndpointReplacement

/-! Execution through evaluation, saved-stack dispatch, installation and
    live layout replacement. The machine stores no residual source term
    once it starts polling. The proof reconstructs the residual. -/
namespace Koto.StagedExecution
open RunnerBoundary (Term Ty Value Judgment owners)
open Installed (Host Ready view drive replay observe layout)
open BranchExecution (Event)
open EndpointTarget (table)

structure Body (Op : Type) (Answer : Op → Type) (X : Type) where
  frames : OpenHandler.Frames Op Answer Term X
  stack : SavedStack.Stack (SavedStack.OpenFrame Op Answer) X Sequence.Value

structure Contract where
  argument : Ty
  input : Sequence.State
  frame : List Sequence.Resource
  output : Sequence.Result

inductive Machine where
  | pending (argument : Term)
  | running (code : Branch.Code) (pc : Nat) (host : Host)

variable {Op : Type} {Answer : Op → Type} {X : Type} {body : Body Op Answer X}
  {slots : Installed.Slots} {loans : Lifetime.Loans} {c : Contract}

def Supplies (c : Contract) (e : Term) :=
  Judgment true (c.input.owned ++ c.frame) e c.argument c.frame ∧ owners e = c.input.owned

/-- The open computation must satisfy the contract at each possible
    argument value. Evaluation may diverge before any value is supplied. -/
def Checked (body : Body Op Answer X) (slots : Installed.Slots) (c : Contract) :=
  Installed.fits slots c.input.owned ∧
    ∀ v, Value v → Supplies c v →
      Installed.Admissible (SavedStack.plug body.stack body.frames) v c.input c.output

/-- The two polling premises refer only to the independent machines.
    A replacement checks both graphs at the proposed common residual. -/
inductive Step (body : Body Op Answer X) (slots : Installed.Slots) (loans : Lifetime.Loans) :
    Machine → List Event → Machine → Prop where
  | evaluate : RunnerBoundary.Step e f → Step body slots loans (.pending e) [] (.pending f)
  | install : Value v → Installed.lower body.stack body.frames v = some graph →
      Step body slots loans (.pending v) [] (.running (layout graph 0) 0 ⟨owners v,{}⟩)
  | poll : Installed.next (table code) slots pc e = some dst → observe loans h e = some next →
      Step body slots loans (.running code pc h) [e] (.running code dst next)
  | replace : Branch.matchCode old pc p = true → Branch.matchCode fresh dst p = true →
      Step body slots loans (.running old pc h) [] (.running fresh dst h)

def Live (slots : Installed.Slots) (loans : Lifetime.Loans) (c : Contract)
    (code : Branch.Code) (pc : Nat) (host : Host) (s : BranchExecution.State) : Prop :=
  Ready slots code pc s c.output ∧ view s = host ∧ BranchExecution.Owned loans s ∧
    Installed.Partition c.input.owned host ∧ Lifetime.Safe loans host.ledger ∧
    Lifetime.WellFormed host.ledger

def Typed (slots : Installed.Slots) (loans : Lifetime.Loans) (c : Contract) : Machine → Prop
  | .pending e => Supplies c e
  | .running code pc host => ∃ s, Live slots loans c code pc host s

theorem installed {v graph} (ok : Checked body slots c) (sup : Supplies c v)
    (value : Value v) (emitted : Installed.lower body.stack body.frames v = some graph) :
    Live slots loans c (layout graph 0) 0 ⟨owners v,{}⟩ (Installed.start graph c.input) := by
  obtain ⟨b,image,_,ready⟩ := Installed.install (ok.2 _ value sup) ok.1
  cases Option.some.inj (image.symm.trans emitted)
  rw [sup.2]
  exact ⟨ready,rfl,by simp [BranchExecution.Owned,Installed.start],Installed.Partition.start _,
    Lifetime.initial_safe _,Lifetime.initial_wellFormed⟩

theorem live_poll (h : Live slots loans c code pc host s)
    (move : Installed.next (table code) slots pc e = some dst)
    (record : observe loans host e = some snapshot) :
    ∃ t, BranchExecution.Step loans s e t ∧ Live slots loans c code dst snapshot t := by
  obtain ⟨ready,rfl,owned,part,safe,wf⟩ := h
  obtain ⟨valid,typed⟩ := Branch.check_iff.mp ready.1
  obtain ⟨t,step,rep,rfl⟩ :=
    Installed.reflect_step typed ready.2.1 ready.2.2 move record
  exact ⟨t,step,ready.after step rep,rfl,step.preserves_owned owned,part.after valid step,
    step.lifetime_run.preserves_safe safe,step.lifetime_run.preserves_wellFormed wf⟩

theorem live_replace (h : Live slots loans c code pc host s)
    (old : Branch.matchCode code pc p = true) (new : Branch.matchCode fresh dst p = true) :
    Live slots loans c fresh dst host s := by
  have same := EndpointReplacement.unique_residual h.1.2.2 (Branch.matchCode_sound old)
  exact ⟨⟨h.1.1,h.1.2.1,same.symm ▸ Branch.matchCode_sound new⟩,h.2⟩

theorem preservation (ok : Checked body slots c) (typed : Typed slots loans c m)
    (step : Step body slots loans m es n) : Typed slots loans c n := by
  cases step with
  | evaluate step =>
    change Supplies c _ at typed
    exact ⟨typed.1.preservation step,(step.keeps typed.1.2.exact.1).symm.trans typed.2⟩
  | install value emitted => exact ⟨_,installed ok typed value emitted⟩
  | poll move record =>
    obtain ⟨s,live⟩ := typed
    obtain ⟨t,_,next⟩ := live_poll live move record
    exact ⟨t,next⟩
  | replace old new =>
    obtain ⟨s,live⟩ := typed
    exact ⟨s,live_replace live old new⟩

/-- A worker change cannot be used as a progress witness. Pending code
    must take a source step, reach a runner request or install an image.
    Running code exposes a contract return or a precise polling offer. -/
def Progress (body : Body Op Answer X) (slots : Installed.Slots) (loans : Lifetime.Loans)
    (c : Contract) : Machine → Prop
  | .pending e => RunnerBoundary.Boundary e ∨ ∃ n, Step body slots loans (.pending e) [] n
  | .running code pc host => Installed.Progress loans slots (table code) pc host c.output

theorem progress (ok : Checked body slots c) (typed : Typed slots loans c m) :
    Progress body slots loans c m := by
  cases m with
  | pending e =>
    change Supplies c e at typed
    rcases typed.1.progress with value | blocked | ⟨_,step,_⟩
    · obtain ⟨_,image,_,_⟩ := Installed.install (ok.2 _ value typed) ok.1
      exact .inr ⟨_,.install value image⟩
    · exact .inl blocked
    · exact .inr ⟨_,.evaluate step⟩
  | running code pc host =>
    obtain ⟨_,ready,rfl,_,part,_⟩ := typed
    exact Installed.progress ready part

inductive Run (body : Body Op Answer X) (slots : Installed.Slots) (loans : Lifetime.Loans) :
    Machine → List Event → Machine → Prop where
  | nil : Run body slots loans m [] m
  | cons : Step body slots loans m a n → Run body slots loans n b t → Run body slots loans m (a ++ b) t

theorem soundness (ok : Checked body slots c) (start : Typed slots loans c m)
    (run : Run body slots loans m es n) :
    Typed slots loans c n ∧ Progress body slots loans c n := by
  induction run with
  | nil => exact ⟨start,progress ok start⟩
  | cons step _ ih => exact ih (preservation ok start step)

theorem running_trace (live : Live slots loans c code pc host s)
    (run : Run body slots loans (.running code pc host) es n) :
    ∃ fresh dst snapshot t, n = .running fresh dst snapshot ∧
      BranchExecution.Run loans s es t ∧ Live slots loans c fresh dst snapshot t := by
  generalize eq : Machine.running code pc host = m at run
  induction run generalizing code pc host s with
  | nil => exact ⟨_,_,_,_,eq.symm,.nil,live⟩
  | cons step _ ih =>
    subst_vars
    cases step with
    | poll move record =>
      obtain ⟨_,one,next⟩ := live_poll live move record
      obtain ⟨_,_,_,_,last,tail,ok⟩ := ih next rfl
      exact ⟨_,_,_,_,last,.cons one tail,ok⟩
    | replace old new => exact ih (live_replace live old new) rfl

inductive Evaluates : Term → Term → Prop where
  | value : Value v → Evaluates v v
  | step : RunnerBoundary.Step e f → Evaluates f v → Evaluates e v

/-- A mixed execution reconstructs one source evaluation followed by
    the original endpoint execution, even after arbitrarily many swaps.
    No trace, residual or evaluation witness is an input. -/
theorem reconstruct (ok : Checked body slots c) (typed : Supplies c e)
    (run : Run body slots loans (.pending e) es (.running code pc host)) :
    ∃ v graph t, Evaluates e v ∧
      OpenHandler.extract (SavedStack.plug body.stack body.frames) v = some graph ∧
      BranchExecution.Run loans (Installed.start graph c.input) es t ∧
      Live slots loans c code pc host t ∧
      replay loans ⟨c.input.owned,{}⟩ es = some host ∧
      ∃ dst, Installed.dispatch (table (layout graph 0)) 0 (es.flatMap Event.replies) =
        some (dst,(es.flatMap Event.replies).length) ∧
        Branch.Represents (layout graph 0) dst t.source.program := by
  generalize left : Machine.pending e = first at run
  generalize right : Machine.running code pc host = last at run
  induction run generalizing e with
  | nil => cases left; contradiction
  | cons step tail ih =>
    subst_vars
    cases step with
    | evaluate step =>
      have next : Supplies c _ :=
        ⟨typed.1.preservation step,(step.keeps typed.1.2.exact.1).symm.trans typed.2⟩
      obtain ⟨v,g,t,eval,rest⟩ := ih next rfl rfl
      exact ⟨v,g,t,.step step eval,rest⟩
    | install value emitted =>
      obtain ⟨_,image,extract,ready⟩ := Installed.install (ok.2 _ value typed) ok.1
      cases Option.some.inj (image.symm.trans emitted)
      obtain ⟨_,_,_,t,eq,history,live⟩ := running_trace (installed ok typed value image) tail
      cases eq
      obtain ⟨hostRun,dst,drive,original⟩ := Installed.project ready history
      exact ⟨_,_,t,.value value,extract,history,live,hostRun.trans (congrArg some live.2.1),
        dst,Installed.erase_guards drive,original.2.2⟩

namespace Example

def buf : Sequence.Resource := ⟨.buffer,0⟩
def request : Lifetime.Key := ⟨7,1⟩
def kinds : Installed.Slots := fun _ => .buffer
def borrows : Lifetime.Loans := fun _ => [buf]
def spec : Contract := ⟨.handle .buffer,⟨[buf],some .end⟩,[⟨.fd,1⟩],⟨.unit,⟨[],none⟩⟩⟩
def arg : Term := .fst (.pair (.handle buf) (.pure (.app (.lam (.var 0)) .unit)))

def ask (resume : Bool) : Body Unit (fun _ => Unit) Sequence.Value where
  frames := .ask () (.act (fun _ => .close) (.act (fun _ => .release buf) (.ret fun _ => .unit)))
  stack := .push (.delimiter .deep ⟨.ret id,fun _ =>
    some (if resume then .resume () (.ret id) else .stop .unit)⟩) .done

theorem argument : Supplies spec arg := by
  refine ⟨RunnerBoundary.judgment_iff.mpr ⟨by decide,?_,.refl _⟩,rfl⟩
  exact .fst (.pair .handle (.pure (.app (.lam (.var rfl)) .unit))) trivial

theorem check_resume : Checked (ask true) kinds spec := by
  refine ⟨by simp [Installed.fits,spec,buf,kinds],fun v _ _ => ?_⟩
  let b : Branch.Program := .seq .close (.seq (.release buf) (.pure .unit))
  exact (Installed.stack_admission ..).mpr ⟨by trivial,b,rfl,by decide +revert⟩

theorem reject_stop : ¬ Checked (ask false) kinds spec := by
  intro ok
  have sup : Supplies spec (.handle buf) :=
    ⟨RunnerBoundary.judgment_iff.mpr ⟨by decide,.handle,.refl _⟩,rfl⟩
  have bad : false = true := (ok.2 _ .handle sup).2.1.1
  contradiction

def replacement : Branch.Code := [.action (.release buf) 1,.ret .unit]
def loan : Host := ⟨[buf],{issued := [request],live := [request]}⟩
def stopped : Host := ⟨[buf],{loan.ledger with cancellations := [request]}⟩
def settled : Host := ⟨[buf],{stopped.ledger with live := []}⟩
def finalHost : Host := ⟨[],{settled.ledger with retired := [buf]}⟩
def release : Event := .poll (.release buf) ⟨⟨0,.ok⟩,false⟩

/-- The row alone accepts a premature release. The original host refuses
    it even after cancellation and a nonterminal completion. -/
theorem refused :
    Installed.next (table replacement) kinds 0 release = some 1 ∧
    replay borrows loan [.host (.cancel request),.host (.cqe request true)] = some stopped ∧
    observe borrows stopped release = none := by
  exact ⟨rfl,rfl,rfl⟩

def events : List Event := [
  .host (.admit request),.poll .close ⟨⟨0,.ok⟩,false⟩,
  .host (.cancel request),.host (.cqe request true),
  .poll (.release buf) ⟨⟨1,.errMore⟩,false⟩,.host (.cqe request false),release]

theorem handoff :
    Run (ask true) kinds borrows (.pending arg) events (.running replacement 1 finalHost) := by
  let tail := Branch.Program.seq (.release buf) (.pure .unit)
  refine .cons (.evaluate (.fst (.right .handle (.pure (.beta .unit))))) ?_
  refine .cons (.evaluate (.first .handle (.pure .unit))) ?_
  refine .cons (.install (graph := .seq .close tail) .handle rfl) ?_
  refine .cons (.poll (e := .host (.admit request)) (dst := 0) (next := loan) rfl rfl) ?_
  refine .cons (.poll (e := .poll .close ⟨⟨0,.ok⟩,false⟩) (dst := 1) (next := loan) rfl rfl) ?_
  refine .cons (.poll (e := .host (.cancel request)) (dst := 1) (next := stopped) rfl rfl) ?_
  refine .cons (.replace (p := tail) (fresh := replacement) (dst := 0) rfl rfl) ?_
  refine .cons (.poll (e := .host (.cqe request true)) (dst := 0) (next := stopped) rfl rfl) ?_
  refine .cons (.poll (e := .poll (.release buf) ⟨⟨1,.errMore⟩,false⟩)
    (dst := 0) (next := stopped) rfl rfl) ?_
  refine .cons (.poll (e := .host (.cqe request false)) (dst := 0) (next := settled) rfl rfl) ?_
  exact .cons (.poll (e := release) (dst := 1) (next := finalHost) rfl rfl) .nil

theorem completed :
    Typed kinds borrows spec (.running replacement 1 finalHost) ∧
    Progress (ask true) kinds borrows spec (.running replacement 1 finalHost) :=
  soundness (m := .pending arg) check_resume argument handoff

end Example
end Koto.StagedExecution
