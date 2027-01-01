import Proof.RoleExecution
import Proof.KernelRefinement

/-! Check each turn before its inputs are known. A turn returns at a
    back edge or just before close. Neither boundary releases a handle.
    The next fragment is selected by the residual source plan. -/
namespace Koto.Segments
open Role Role.Execution
open BranchExecution (Event)
open Sequence (Resource Action)
open Installed (Host Slots)
open EndpointTarget (actionTag table)

def cut : Plan → Branch.Program
  | .send .close _ | .again _ | .done => .pure .unit
  | .send a p => .seq a (cut p)
  | .receive y n => .receive (cut y) (cut n)

def head : Plan → Branch.Program
  | .send .close p => .seq .close (cut p)
  | p => cut p

def ready (s : Spec) : Plan → Plan
  | .again k => (enter s k).getD .done
  | p => p

def code (s : Spec) (p : Plan) := head (ready s p)

variable {s : Spec} {p q : Plan} {g : Branch.Code} {es : Entries} {i j : Nat}
  {slots : Slots} {loans : Lifetime.Loans} {h u : Host} {e : Event}
  {rs : List Resource} {w : List Bool} {events : List Event}

theorem transfer (f : Follows rs w p) :
    Branch.Typed (cut p) ⟨rs,some (session w)⟩ ⟨.unit,⟨rs,some .end⟩⟩ := by
  induction f with
  | recur | finish => exact .pure
  | send _ ih => exact .seq .send ih
  | recv _ _ yes no => exact .receive .recv yes no

private theorem retire (rs : List Resource) :
    Branch.Typed (cut (cleanup rs)) ⟨rs,none⟩ ⟨.unit,⟨[],none⟩⟩ := by
  induction rs with
  | nil => exact .pure
  | cons r rs ih =>
    refine .seq (.release (by simp)) ?_
    simp only [List.erase_cons_head]
    exact ih

def Typed (b : Branch.Program) (held : List Resource) : Prop :=
  ∃ port out, Branch.Typed b ⟨held,port⟩ out

private theorem shaped (f : Follows rs w p) : Typed (head p) rs := by
  cases f with
  | finish => exact ⟨_,_,.seq .close (retire rs)⟩
  | recur => exact ⟨none,_,.pure⟩
  | send follow => exact ⟨_,_,transfer (.send follow)⟩
  | recv yes no => exact ⟨_,_,transfer (.recv yes no)⟩

private theorem prepare (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h) :
    Typed (code s p) h.held ∧ Installed.fits slots h.held := by
  obtain ⟨st,shape,phys⟩ := safe
  rw [phys.held]
  refine ⟨?_,phys.schema⟩
  cases shape with
  | @exit rs =>
    cases rs with
    | nil => exact ⟨_,_,retire []⟩
    | cons r rs => exact ⟨_,_,retire (r :: rs)⟩
  | turn follows =>
    cases follows with
    | recur =>
      obtain ⟨_,enterEq,follows,_⟩ := turn_contract ok atPC
      rw [code,ready,enterEq,Option.getD_some]
      exact shaped follows
    | finish => exact shaped .finish
    | send tail => exact shaped (.send tail)
    | recv yes no => exact shaped (.recv yes no)

def PlanStep (s : Spec) (p : Plan) : Event → Plan → Prop
  | .host _, q => q = p
  | .poll a r, q => source s (input r) p = some (actionTag a,q)

def tail (s : Spec) (p : Plan) (e : Event) (q : Plan) : Branch.Program :=
  match e with
  | .host _ => code s p
  | .poll _ r => if r.observation.control = Sequence.Control.ok then cut q else code s p

private theorem poll_ready {a : Action} {r : Branch.Reply}
    (step : source s (input r) p = some (actionTag a,q)) :
    (ready s p).poll (input r) = some (actionTag a,q) := by
  cases p with
  | again =>
    obtain ⟨_,found,seen⟩ := Option.bind_eq_some_iff.mp step
    rw [ready,found,Option.getD_some]
    exact seen
  | _ => exact step

/-- The only time the next fragment can differ from the residual is at
    a unit return, when the source chose a back edge or a final close. -/
theorem boundary (move : PlanStep s p e q) :
    tail s p e q = code s q ∨
    (tail s p e q = .pure .unit ∧ ((∃ k, q = .again k) ∨ ∃ r, q = .send .close r)) := by
  cases e with
  | host =>
    change q = p at move
    subst q
    exact .inl rfl
  | poll a r =>
    by_cases ok : r.observation.control = .ok
    · simp only [tail,ok,ite_true]
      cases q with
      | again => exact .inr ⟨rfl,.inl ⟨_,rfl⟩⟩
      | done | receive => exact .inl rfl
      | send act rest =>
        cases act with
        | close => exact .inr ⟨rfl,.inr ⟨_,rfl⟩⟩
        | _ => exact .inl rfl
    · simp only [tail,ok,ite_false]
      change source s (input r) p = some (actionTag a,q) at move
      have pending (y : Plan) (step : y.poll (input r) = some (actionTag a,q)) : y = q := by
        cases y <;> simp [Plan.poll,input,ok] at step
        all_goals exact step.2
      have seen := poll_ready move
      have eq := pending _ seen
      left
      rw [code,eq]
      cases q <;> first | rfl | rw [eq] at seen; contradiction

private inductive Offer : Branch.Program → Nat → Bool → Branch.Program → Prop
  | send : Offer (.seq a b) (actionTag a) bit b
  | receive : Offer (.receive y n) (actionTag (.recv .bool)) bit (if bit then y else n)

private theorem exposed {a : Action} {r : Branch.Reply}
    (step : source s (input r) p = some (actionTag a,q)) :
    ∃ b, Offer (code s p) (actionTag a) r.value b ∧
      (r.observation.control = .ok → cut q = b) := by
  have seen := poll_ready step
  unfold code
  generalize ready s p = t at seen ⊢
  cases t with
  | again => contradiction
  | done =>
    have tag := (Prod.mk.inj (Option.some.inj seen)).1
    cases a with
    | send v => simp [actionTag] at tag; omega
    | recv t => cases t <;> contradiction
    | release => simp [actionTag] at tag; omega
    | close => contradiction
  | send act rest =>
    rw [Plan.poll] at seen
    obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    rw [← tag]
    have eq : head (.send act rest) = .seq act (cut rest) := by cases act <;> rfl
    rw [eq]
    exact ⟨_,.send,fun ok => by simp [input,ok]⟩
  | receive yes no =>
    rw [Plan.poll] at seen
    obtain ⟨tag,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
    rw [← tag]
    refine ⟨_,.receive,?_⟩
    intro ok
    cases bit : r.value <;> simp [input,ok,bit]

def config (b : Branch.Program) (port : Option Sequence.Session) (h : Host) :
    BranchExecution.State := ⟨⟨b,⟨h.held,port⟩⟩,h.ledger⟩

private theorem single {a : Action} {r : Branch.Reply} {b x : Branch.Program}
    {port : Option Sequence.Session} {out : Sequence.Result}
    (typed : Branch.Typed b ⟨h.held,port⟩ out)
    (schema : Installed.fits slots h.held) (name : Installed.named slots a = true)
    (seen : Offer b (actionTag a) r.value x)
    (obs : Installed.observe loans h (.poll a r) = some u) :
    ∃ st, BranchExecution.Step loans (config b port h) (.poll a r)
      ⟨⟨if r.observation.control = .ok then x else b,st⟩,u.ledger⟩ ∧ st.owned = u.held := by
  generalize tag : actionTag a = n at seen
  cases seen with
  | send =>
    cases typed with
    | seq valid more =>
      cases Installed.action_eq name (Installed.named_valid schema valid) tag
      rcases r with ⟨⟨n,c⟩,bit⟩
      by_cases ok : c = .ok
      · subst c
        simp only [Installed.observe,ite_true] at obs
        obtain ⟨next,retire,rfl⟩ := Option.map_eq_some_iff.mp obs
        cases a <;> exact ⟨_,.commit valid (Koto.Execution.retire_iff.mp retire),by cases valid <;> rfl⟩
      · simp [Installed.observe,ok] at obs
        subst u
        simp only [ok,ite_false]
        exact ⟨_,.wait ok,rfl⟩
  | receive =>
    cases typed with
    | receive valid y no =>
      cases Installed.action_eq name (Installed.named_valid schema valid) tag
      rcases r with ⟨⟨n,c⟩,bit⟩
      have eq : h = u := by simpa [Installed.observe,Koto.Execution.retire] using obs
      subst u
      by_cases ok : c = .ok
      · subst c
        exact ⟨_,.receive valid,by cases valid; rfl⟩
      · simp only [ok,ite_false]
        exact ⟨_,.waitReceive ok,rfl⟩

variable {V W : Type} {P : Kernel.Program V} {codec : Kernel.Codec V}
  {gate : Kernel.Gate V W} {clock : Kernel.Clock W} {I : Kernel.Interface V} {d : Kernel.Row}

def Fragment (I : Kernel.Interface V) (d : Kernel.Row) (P : Kernel.Program V)
    (codec : Kernel.Codec V) (gate : Kernel.Gate V W) (clock : Kernel.Clock W)
    (loans : Lifetime.Loans) (b : Branch.Program) (h : Host) (e : Event)
    (x : Branch.Program) (u : Host) : Prop :=
  ∃ port after out ls,
    BranchExecution.Step loans (config b port h) e (config x after u) ∧
    Kernel.Typed I [] d ⟨h.held,port⟩ (Kernel.expand codec b)
      (codec.port d out).result out.state ∧
    Kernel.Typed I [] d ⟨u.held,after⟩ (Kernel.expand codec x)
      (codec.port d out).result out.state ∧
    Kernel.Run P gate loans ⟨.active (Kernel.expand codec b),clock,h⟩ ls
      ⟨.active (Kernel.expand codec x),clock,u⟩ ∧
    ls.flatMap Kernel.Label.events = [e] ∧ (ls.map Kernel.Label.spent).sum = 0

private theorem fragment (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h) (move : PlanStep s p e q)
    (name : named slots [e] = true) (obs : Installed.observe loans h e = some u)
    (agree : codec.agrees P) :
    Fragment I d P codec gate clock loans (code s p) h e (tail s p e q) u := by
  obtain ⟨⟨port,out,typed⟩,schema⟩ := prepare ok atPC safe
  have advance : ∃ after, BranchExecution.Step loans (config (code s p) port h) e
      (config (tail s p e q) after u) := by
    cases e with
    | host ev =>
      simp only [Installed.observe] at obs
      split at obs
      · rename_i allow
        obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp obs
        exact ⟨_,.host (by cases ev <;> exact allow) (Lifetime.advance_iff.mp step)⟩
      contradiction
    | poll a r =>
      obtain ⟨b,seen,eq⟩ := exposed (a := a) (r := r) (q := q) (p := p) (s := s) move
      obtain ⟨⟨held,after⟩,step,same⟩ :=
        single typed schema (Bool.and_eq_true _ _ |>.mp name).1 seen obs
      change held = u.held at same
      subst held
      have endEq : tail s p (.poll a r) q =
          if r.observation.control = .ok then b else code s p := by
        simp only [tail]
        split
        · exact eq ‹_›
        · rfl
      rw [endEq]
      exact ⟨_,step⟩
  obtain ⟨after,step⟩ := advance
  obtain ⟨ls,run,record,cost⟩ :=
    Kernel.reflect_event (g := gate) (t := clock) agree step
  obtain ⟨st,_,owner⟩ := safe
  have wf : h.held.Nodup := owner.held.symm ▸ owner.wf
  have post := (step.source_run.preserves wf typed).2
  exact ⟨port,after,out,ls,step,Kernel.expand_iff.mpr typed,
    Kernel.expand_iff.mpr post,run,record,cost⟩

def Owns (s : Spec) (slots : Slots) (loans : Lifetime.Loans) (h : Host) : Prop :=
  Kernel.Physical slots loans s.owned ⟨h.held,none⟩ h

private theorem owns (safe : Safe s slots loans p h) : Owns s slots loans h := by
  obtain ⟨_,_,physical⟩ := safe
  unfold Owns
  rw [physical.held]
  exact ⟨physical.wf,physical.schema,physical.held,physical.owned,physical.partition,
    physical.safe,physical.valid⟩

/-- A source plan fixes the next kernel computation. Successive fragments
    share the same clock, handles, requests and loan ledger. -/
inductive Play (s : Spec) (slots : Slots) (I : Kernel.Interface V) (d : Kernel.Row)
    (P : Kernel.Program V) (codec : Kernel.Codec V) (gate : Kernel.Gate V W)
    (clock : Kernel.Clock W) (loans : Lifetime.Loans) : Plan → Host → List Event → Host → Prop
  | nil {p : Plan} {h : Host} : Typed (code s p) h.held →
      Owns s slots loans h → Play s slots I d P codec gate clock loans p h [] h
  | cons {p : Plan} {e : Event} {q : Plan} {mid h : Host} {rest : List Event} {u : Host} :
      Owns s slots loans h → PlanStep s p e q → named slots [e] = true →
      Fragment I d P codec gate clock loans (code s p) h e (tail s p e q) mid →
      Play s slots I d P codec gate clock loans q mid rest u →
      Play s slots I d P codec gate clock loans p h (e :: rest) u

private theorem oneEvent (runOne :
    run (source s) p (polls [e]) = some (offers [e],q)) : PlanStep s p e q := by
  cases e with
  | host => exact (Prod.mk.inj (Option.some.inj runOne)).2.symm
  | poll =>
    simp [polls,offers,run,Option.bind_eq_some_iff] at runOne
    exact runOne

theorem reconstruct (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h) (agree : codec.agrees P)
    (driver : Installed.drive (table g) slots i events = some j)
    (owner : Installed.replay loans h events = some u) :
    Play s slots I d P codec gate clock loans p h events u := by
  induction events generalizing p i h with
  | nil =>
    cases Option.some.inj owner
    exact .nil (prepare ok atPC safe).1 (owns safe)
  | cons e rest ih =>
    obtain ⟨dst,move,later⟩ := Option.bind_eq_some_iff.mp driver
    obtain ⟨mid,obs,remaining⟩ := Option.bind_eq_some_iff.mp owner
    have first : Installed.drive (table g) slots i [e] = some dst := by
      rw [Installed.drive,move]; rfl
    have seen : Installed.replay loans h [e] = some mid := by
      rw [Installed.replay,obs]; rfl
    obtain ⟨_,sourceStep,fit,after⟩ := preservation ok atPC safe first seen
    have edge := oneEvent sourceStep
    have names := (drive_iff.mp first).1
    exact .cons (owns safe) edge names (fragment ok atPC safe edge names obs agree)
      (ih fit after later remaining)

private theorem play_source
    (play : Play s slots I d P codec gate clock loans p h events u) :
    named slots events = true ∧
      (∃ q, run (source s) p (polls events) = some (offers events,q)) ∧
      Installed.replay loans h events = some u := by
  induction play with
  | nil => exact ⟨rfl,⟨_,rfl⟩,rfl⟩
  | @cons p e q mid _ _ _ _ step name part _ ih =>
    obtain ⟨names,⟨last,sourceTail⟩,replay⟩ := ih
    obtain ⟨_,_,_,_,taken,_⟩ := part
    have obs := Installed.projects taken
    simp only [config,Installed.view] at obs
    refine ⟨?_,⟨last,?_⟩,by rw [Installed.replay,obs]; exact replay⟩
    · cases e with
      | host => exact names
      | poll => exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _ |>.mp name).1,names⟩
    · cases e with
      | host =>
        change q = p at step
        subst q
        exact sourceTail
      | poll a r =>
        change source s (input r) p = some (actionTag a,q) at step
        simp [polls,offers,run,step,sourceTail]

/-- An arbitrary sequence of checked worker changes preserves exactly the
    finite plays, including exits chosen by a message and pending releases.
    Reentry takes no poll. The calls to close and release remain visible. -/
theorem live_iff (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (agree : codec.agrees P) (script : List Live.Command) (same : Live.polls script = polls events) :
    Play s slots I d P codec gate clock loans (.again s.start) (initial s) events u ↔
    (named slots events = true ∧
      (∃ last, Live.drive (g,0) script = some (offers events,last)) ∧
      Installed.replay loans (initial s) events = some u) := by
  obtain ⟨fit,safe⟩ := start (loans := loans) ok schema
  rw [← Role.Execution.replacement ok fit script same]
  constructor
  · intro play
    exact (accepts_iff ok fit).mpr (play_source play)
  · rintro ⟨⟨_,driver⟩,owner⟩
    exact reconstruct ok fit safe agree driver owner

theorem dispatch (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (play : Play s slots I d P codec gate clock loans (.again s.start) (initial s) events u) :
    ∃ pc, Result s g es slots loans events pc u ∧
      Installed.dispatch (table g) 0 (events.flatMap Event.replies) =
        some (pc,(events.flatMap Event.replies).length) := by
  have fit := (start (loans := loans) ok schema).1
  obtain ⟨⟨pc,drive⟩,owner⟩ := (accepts_iff ok fit).mpr (play_source play)
  exact ⟨pc,soundness ok schema drive owner,Installed.erase_guards drive⟩

#print axioms dispatch
#print axioms boundary
#print axioms live_iff

end Koto.Segments
