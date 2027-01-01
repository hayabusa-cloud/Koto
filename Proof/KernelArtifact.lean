import Proof.KernelInstallation
import Proof.EndpointHost

/-! Decode emitted drivers once per installation. A replacement can
    change target language as well as addresses. The decision to load
    it depends only on the current counter and partial address map. -/
namespace Koto.Kernel.Artifact
open LiveRevision (Cursor Plan)
open EndpointABI (Driver Implements)
open EndpointTarget (table)
open BranchExecution (Event)
open Branch (Code)
open Installed (Slots Host)

structure File where
  format : String
  count : Nat
  bytes : ByteArray

structure Machine where
  driver : Driver
  pc : Nat

def File.load (f : File) (pc : Nat) : Option Machine :=
  (EndpointDriver.install f.format f.count f.bytes).map (⟨·,pc⟩)

inductive Script where
  | stop
  | poll (action : Sequence.Action) (reply : Branch.Reply) (rest : Script)
  | change (rows : Array (Option Nat)) (target : File) (yes no : Script)

def Script.run (slots : Slots) : Script → Machine → Option Machine
  | .stop, m => some m
  | .poll a r rest, m =>
    (EndpointHost.next m.driver slots m.pc (.poll a r)).bind fun pc =>
      rest.run slots ⟨m.driver,pc⟩
  | .change rows target yes no, m =>
    match rows[m.pc]?.join with
    | none => no.run slots m
    | some pc => (target.load pc).bind (yes.run slots)

/-- Each image is subject to the size and format checks of the renderer.
    A host event contributes no instruction to the installed driver. -/
def emit (format : String) (code : Code) : Option File :=
  match EndpointRender.render format code with
  | .ok bytes => some ⟨format,code.length,bytes⟩
  | .error _ => none

def lower (format : Code → String) : {code : Code} → {io : List Event} → Plan code io → Option Script
  | _,_,.stop => some .stop
  | _,_,.input (.host _) tail => lower format tail
  | _,_,.input (.poll a r) tail => (lower format tail).map (.poll a r)
  | _,_,@Plan.change _ target _ rows _ yes no => do
    let image ← emit (format target) target
    return .change rows.toArray image (← lower format yes) (← lower format no)

def Loaded (c : Cursor) (m : Machine) :=
  m.pc = c.pc ∧ EndpointRender.fits (table c.code) = true ∧
  ∃ storage, Implements storage (table c.code) m.driver

variable {format : Code → String} {code : Code} {io : List Event}
  {plan : Plan code io} {slots : Slots} {m : Machine} {script : Script} {pc : Nat}

theorem load (made : emit ext code = some file) (pc : Nat) :
    ∃ m, file.load pc = some m ∧ Loaded ⟨code,pc⟩ m := by
  unfold emit at made
  split at made
  · rename_i bytes rendered
    cases made
    obtain ⟨d,ok,impl⟩ := EndpointDriver.installed rendered
    exact ⟨⟨d,pc⟩,by simp [File.load,ok],rfl,
      (EndpointMemory.recover_render rendered).1,_,impl⟩
  · contradiction

/-- Refusal and success coincide even after a missed relocation. The
    successfully loaded driver implements the final table at every row. -/
theorem execution (made : lower format plan = some script) (start : Loaded ⟨code,pc⟩ m) :
    Relational.Match Loaded (plan.play slots pc) (script.run slots m) := by
  induction plan generalizing pc m script with
  | stop =>
    cases Option.some.inj made
    exact .both start
  | input e tail ih =>
    cases e with
    | host => exact ih made start
    | poll a r =>
      obtain ⟨_,compiled,rfl⟩ := Option.map_eq_some_iff.mp made
      obtain ⟨same,fit,_,impl⟩ := start
      simp only at same fit impl
      rw [Plan.play,Script.run,same,EndpointHost.step fit impl]
      cases Installed.next _ _ _ _ with
      | none => exact .none
      | some j => exact ih compiled (pc := j) (m := ⟨m.driver,j⟩) ⟨rfl,fit,_,impl⟩
  | change rows _ yes no iy ino =>
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at made
    obtain ⟨image,file,_,left,_,right,rfl⟩ := made
    have same : m.pc = pc := start.1
    simp only [Plan.play,Script.run,same,List.getElem?_toArray,LiveRevision.lookup]
    cases rows[pc]?.join with
    | none => exact ino right start
    | some j =>
      obtain ⟨u,ok,live⟩ := load file j
      simp only [ok,Option.bind_some]
      exact iy left live

def Machine.returns (m : Machine) (x : Sequence.Value) :=
  (m.driver m.pc .offer).map Prod.fst = some (EndpointTarget.valueTag x)

theorem returned (ok : Loaded c m) : m.returns x ↔ c.code[c.pc]? = some (.ret x) := by
  obtain ⟨same,_,s,impl⟩ := ok
  rw [Machine.returns,same,impl,← Installed.returned]
  cases row : (table c.code)[c.pc]? with
  | some r => simp [EndpointABI.spec,row,EndpointABI.answer]
  | none =>
    have bad : EndpointABI.invalid ≠ EndpointTarget.valueTag x := by
      cases x with
      | unit => decide
      | bool b => cases b <;> decide
    simp [EndpointABI.spec,row,bad]

def run (file : File) (script : Script) (slots : Slots) (pc : Nat) :=
  (file.load pc).bind (script.run slots)

theorem run_eq (file : emit ext code = some f) (made : lower format plan = some script) :
    Relational.Match Loaded (plan.play slots pc) (run f script slots pc) := by
  obtain ⟨m,ok,live⟩ := load file pc
  rw [run,ok,Option.bind_some]
  exact execution made live

open Role.Sites (calls receipts)
open Kernel.Sites (settle Worker)
variable {V U W Y : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {ambient : W → Prop} {loans : Lifetime.Loans} {κ : Codec V}
  {L : Layout V U} {tables : Nat → Program V}

/-- The retained driver can begin another run. No initial file or
    history of previous edits is required at a later cut. -/
theorem futures (base : Guarded word I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (pair : Live.Paired I P ambient slots loans initial κ d out t L u v ⟨code,pc⟩)
    (updates : ∀ i, Joint.Update I P (tables i))
    (made : lower format plan = some script) (start : Loaded ⟨code,pc⟩ m)
    (h : Host) (M : Layout V Y) :
    ((∃ (s : Layout.Schedule V W U Y), s.last L = M ∧ Live.polls (s.commands L) = calls io ∧
        (s.playWith g L tables u).isSome) ∧ Independent.run (settle loans) v (receipts io) = some h) ↔
      (script.run slots m).isSome ∧ Installed.replay loans v io = some h := by
  rw [Live.futures base gate agree pair updates plan h M]
  have law := execution (slots := slots) made start
  dsimp only
  generalize plan.play slots pc = x, script.run slots m = y at *
  cases law <;> rfl

def Result (p : Surface.Program) (a : Sequence.State) (out : Sequence.Result)
    (io : List Event) (loans : Lifetime.Loans) (h : Host) (m : Machine) :=
  Lifetime.Safe loans h.ledger ∧ Lifetime.WellFormed h.ledger ∧
  Lifetime.Run loans {} (io.flatMap Event.lifetimes) h.ledger ∧
  (∃ q env state, Surface.Run ⟨p,[],a⟩ (io.flatMap Event.replies) ⟨q,env,state⟩ ∧
    h.held = state.owned) ∧
  ∀ x, m.returns x → x.type = out.type ∧ h.held = out.state.owned ∧
    ∃ q env, Surface.Run ⟨p,[],a⟩ (io.flatMap Event.replies) ⟨q,env,out.state⟩ ∧
      Surface.Returns q env x

/-- Physical row sharing and branch layout are immaterial if the
    selected entry implements the same residual. -/
theorem relocate
    (ok : Live.Paired I P ambient slots loans initial κ d out t L u v src)
    (same : LiveRevision.Same src dst) :
    Live.Paired I P ambient slots loans initial κ d out t L u v dst := by
  obtain ⟨m,worker,_,_,_,ready,cut,eq⟩ := ok
  exact ⟨m,worker,_,_,_,ready,cut,eq.trans same⟩

/-- Specialize once. For every successfully rendered plan, the decoded
    driver and owner admit exactly the live worker's histories. Successful
    prefixes recover the original named program and a new common cut.
    Each returned tag agrees with the named result and the live worker. -/
theorem source {t : Clock W} (accepted : Surface.check p reserved a = some out)
    (world : ambient t.world) (fits : Installed.fits slots a.owned)
    (base : Guarded word I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (updates : ∀ i, Joint.Update I P (tables i)) (d : Row)
    (L : Layout V U) (M : Layout V Y) (loans : Lifetime.Loans) :
    ∃ b, Surface.specialize p [] = some b ∧
    ∀ {code io ext f format script} (plan : Plan code io),
      Branch.matchCode code 0 b = true → emit ext code = some f → lower format plan = some script →
      let v : Host := ⟨a.owned,{}⟩
      let u := L.launch P ⟨.active (expand κ b),t,v⟩
      ∀ h, ((∃ (s : Layout.Schedule V W U Y), s.last L = M ∧ Live.polls (s.commands L) = calls io ∧
          (s.playWith g L tables u).isSome) ∧ Independent.run (settle loans) v (receipts io) = some h ↔
        (run f script slots 0).isSome ∧ Installed.replay loans v io = some h) ∧
      ∀ m, run f script slots 0 = some m → Installed.replay loans v io = some h →
        Result p a out io loans h m ∧
        ∃ dst, Loaded dst m ∧
        ∃ (s : Layout.Schedule V W U Y) (y : Worker Y W),
          s.last L = M ∧ Live.polls (s.commands L) = calls io ∧ s.playWith g L tables u = some y ∧
          Live.Paired I P ambient slots loans a.owned κ d out t M y h dst ∧
          ∀ x, m.returns x ↔ ∃ k ≤ 2,
            ((Live.ticks k).playWith g M (fun i => tables ((s.commands L).length + i)) y).map
              M.observe = some (.returned (κ.encode x),t) := by
  obtain ⟨b,tree,_,canonical⟩ := Live.compile accepted world fits I P κ d L loans
  refine ⟨b,tree,?_⟩
  intro code io ext f format script plan image file made v u h
  have same : LiveRevision.Same ⟨Installed.layout b 0,0⟩ ⟨code,0⟩ :=
    ⟨b,b,Branch.matchCode_sound (Installed.layout_checked b),Branch.matchCode_sound image,rfl⟩
  have pair := relocate canonical same
  constructor
  · obtain ⟨m,ok,ready⟩ := load file 0
    rw [run,ok,Option.bind_some]
    exact futures base gate agree pair updates made ready h M
  intro m played owner
  have law := run_eq (slots := slots) (pc := 0) file made
  rw [played] at law
  generalize play : plan.play slots 0 = r at law
  cases law with
  | @both dst _ loaded =>
    obtain ⟨⟨q,env,z,_,trace,_,_,_,view,safe,wf,_,life⟩,result,_⟩ :=
      LiveRevision.source accepted tree image plan fits play owner
    obtain ⟨s,y,last,same,ran,next⟩ :=
      Live.restore base gate agree pair updates plan play
        (by rw [← Role.Sites.owner]; exact owner) M
    refine ⟨⟨safe,wf,life,⟨q,env,z.source.state,trace,?_⟩,fun x ret =>
      result x ((returned loaded).mp ret)⟩,dst,loaded,s,y,last,same,ran,next,?_⟩
    · exact congrArg Installed.Host.held view.symm
    · exact fun _ => (returned loaded).trans
        (Live.returned base gate next (fun i _ => updates ((s.commands L).length + i)))

end Koto.Kernel.Artifact
