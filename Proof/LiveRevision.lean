import Proof.GraphMinimum
import Proof.KernelEntry

/-! A revision table selects an address between polls. The destination
    keeps the same observable future, even when the two machines encode a
    receive differently. A sequence of revisions can therefore be checked
    locally and compiled to a single partial table. -/
namespace Koto.LiveRevision

open Branch (Code Program Represents)
open BranchExecution (Event)
open EndpointBehavior (normal)
open EndpointTarget (table)

structure Cursor where
  code : Code
  pc : Nat

def Same (a b : Cursor) : Prop :=
  ∃ p q, Represents a.code a.pc p ∧ Represents b.code b.pc q ∧ normal p = normal q

theorem Same.refl (h : Represents g i p) : Same ⟨g,i⟩ ⟨g,i⟩ := ⟨_,_,h,h,rfl⟩

theorem Same.symm (eq : Same a b) : Same b a := by
  obtain ⟨_,_,l,r,e⟩ := eq
  exact ⟨_,_,r,l,e.symm⟩

theorem Same.trans (ab : Same a b) (bc : Same b c) : Same a c := by
  obtain ⟨_,_,l,m,e⟩ := ab
  obtain ⟨_,_,m',r,f⟩ := bc
  cases EndpointReplacement.unique_residual m m'
  exact ⟨_,_,l,r,e.trans f⟩

/-- At represented, typed cuts, the relation captures exactly what an
    unrestricted host can distinguish, including outstanding requests. -/
theorem same_iff_physical (l : Represents g i p) (r : Represents h j q)
    (typed : Branch.Typed p s out) (wf : s.WF) (fresh : EndpointBehavior.Fresh s life) :
    Same ⟨g,i⟩ ⟨h,j⟩ ↔ HandlerCut.Equivalent loans s life p q := by
  rw [EndpointBehavior.physical_iff typed wf fresh]
  constructor
  · rintro ⟨_,_,a,b,e⟩
    cases EndpointReplacement.unique_residual l a
    cases EndpointReplacement.unique_residual r b
    exact e
  · exact fun e => ⟨p,q,l,r,e⟩

abbrev Rows := List (Option Nat)

def lookup (rows : Rows) (i : Nat) : Option Nat := rows[i]?.join

structure Valid (old new : Code) (rows : Rows) : Prop where
  size : rows.length = old.length
  move : ∀ {i j}, lookup rows i = some j → Same ⟨old,i⟩ ⟨new,j⟩

private theorem lookup_iff : lookup rows i = some j ↔ rows[i]? = some (some j) := by
  unfold lookup
  cases rows[i]? <;> simp

theorem direct (a : Represents old 0 p) (b : Represents new 0 q) :
    Valid old new (BehavioralRelocation.table old new p q) :=
  ⟨by simp [BehavioralRelocation.table], fun h =>
    BehavioralRelocation.represented_cut a b (lookup_iff.mp h)⟩

/-- An absent step refuses the entire move. No intermediate image is
    installed and no first-choice search is repeated across the endpoints. -/
def fuse (left right : Rows) : Rows :=
  let index := right.toArray
  left.map (fun step => step.bind (fun j => index[j]?.join))

private theorem fuse_eq (a b : Rows) : fuse a b = a.map (fun x => x.bind (lookup b)) := by
  simp only [fuse,List.getElem?_toArray]
  rfl

theorem lookup_fuse : lookup (fuse a b) i = (lookup a i).bind (lookup b) := by
  rw [fuse_eq]
  simp only [lookup, List.getElem?_map]
  cases a[i]? <;> rfl

theorem fuse_iff : lookup (fuse a b) i = some k ↔
    ∃ j, lookup a i = some j ∧ lookup b j = some k := by
  rw [lookup_fuse, Option.bind_eq_some_iff]

theorem fuse_assoc (a b c : Rows) : fuse (fuse a b) c = fuse a (fuse b c) := by
  rw [fuse_eq, fuse_eq, fuse_eq a, List.map_map]
  apply List.map_congr_left
  intro x _
  cases x with
  | none => rfl
  | some j => exact (lookup_fuse (a := b) (b := c) (i := j)).symm

theorem Valid.fuse (a : Valid g h left) (b : Valid h k right) :
    Valid g k (LiveRevision.fuse left right) := by
  refine ⟨by simp [LiveRevision.fuse,a.size], ?_⟩
  intro i dst row
  obtain ⟨_,x,y⟩ := fuse_iff.mp row
  exact (a.move x).trans (b.move y)

private def residual (p : Program) : Event → Program
  | .host _ => p
  | .poll _ r => if r.observation.control = .ok then EndpointBehavior.next p r.value else p

private theorem step_rep (rep : Represents g pc p)
    (step : Installed.next (table g) slots pc e = some j) :
    Represents g j (residual p e) := by
  cases e with
  | host => cases Option.some.inj step; exact rep
  | poll act r =>
    simp only [Installed.next, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
    obtain ⟨row,fetch,_,_,eq⟩ := step
    cases Option.some.inj eq
    cases rep with
    | pure h =>
      cases Option.some.inj ((EndpointTarget.ret_offer h).symm.trans fetch)
      simp [EndpointTarget.Row.next,residual,EndpointBehavior.next]
      exact .pure h
    | seq h rest =>
      cases Option.some.inj ((EndpointTarget.action_offer h).symm.trans fetch)
      by_cases ok : r.observation.control = .ok
      · simpa [residual,EndpointTarget.Row.next,ok,EndpointBehavior.next] using rest
      · simpa [residual,EndpointTarget.Row.next,ok] using Represents.seq h rest
    | receive h yes no =>
      cases Option.some.inj ((EndpointTarget.receive_offer h).symm.trans fetch)
      by_cases ok : r.observation.control = .ok
      · cases bit : r.value <;> simp [residual,EndpointTarget.Row.next,ok,bit,EndpointBehavior.next] <;> assumption
      · simpa [residual,EndpointTarget.Row.next,ok] using Represents.receive h yes no

theorem Same.step (eq : Same ⟨g,i⟩ ⟨h,j⟩)
    (a : Installed.next (table g) slots i e = some u)
    (b : Installed.next (table h) slots j e = some v) : Same ⟨g,u⟩ ⟨h,v⟩ := by
  obtain ⟨p,q,l,r,same⟩ := eq
  refine ⟨_,_,step_rep l a,step_rep r b,?_⟩
  cases e with
  | host => exact same
  | poll _ reply =>
    simp only [residual]
    split
    · exact EndpointBehavior.same_next same _
    · exact same

theorem Same.allowed (eq : Same ⟨g,i⟩ ⟨h,j⟩) :
    (Installed.next (table g) slots i e).isSome =
    (Installed.next (table h) slots j e).isSome := by
  obtain ⟨_,_,l,r,same⟩ := eq
  have offered := EndpointBehavior.same_offer l r same
  cases e with
  | host => rfl
  | poll =>
    cases a : (table g)[i]? <;> cases b : (table h)[j]? <;>
      simp [a,b] at offered <;> simp [Installed.next,a,b,offered,guard] <;> split <;> rfl

/-- A finite schedule with both continuations of each proposed change.
    The two branches consume the same external events. Neither a successful
    nor a refused change advances the host. -/
inductive Plan : Code → List Event → Type where
  | stop : Plan g []
  | input (e : Event) (tail : Plan g es) : Plan g (e :: es)
  | change (rows : Rows) (ok : Valid g h rows) (yes : Plan h es) (no : Plan g es) : Plan g es

def Plan.play (slots : Installed.Slots) : {g : Code} → {es : List Event} →
    Plan g es → Nat → Option Cursor
  | g,_,.stop,i => some ⟨g,i⟩
  | g,_,.input e tail,i => (Installed.next (table g) slots i e).bind (tail.play slots)
  | _,_,.change rows _ yes no,i =>
    match lookup rows i with
    | some j => yes.play slots j
    | none => no.play slots i

theorem simulation (plan : Plan g es) (rel : Same ⟨orig,pc⟩ ⟨g,i⟩) :
    Option.Rel (fun j dst => Same ⟨orig,j⟩ dst)
      (Installed.drive (table orig) slots pc es) (plan.play slots i) := by
  induction plan generalizing i pc with
  | stop => exact .some rel
  | @input g es e tail ih =>
    have agree := Same.allowed (slots := slots) (e := e) rel
    simp only [Installed.drive,Plan.play]
    cases a : Installed.next (table orig) slots pc e <;>
      cases b : Installed.next (table g) slots i e <;> simp [a,b] at agree
    · exact .none
    · exact ih (rel.step a b)
  | change rows valid yes no iy ino =>
    simp only [Plan.play]
    split
    next eq => exact iy (rel.trans (valid.move eq))
    next => exact ino rel

theorem uninterrupted (plan : Plan g es) (rep : Represents g pc p)
    (ok : plan.play slots pc = some dst) :
    ∃ j, Installed.drive (table g) slots pc es = some j ∧ Same ⟨g,j⟩ dst := by
  have sim := simulation (slots := slots) plan (.refl rep)
  rw [ok] at sim
  generalize Installed.drive _ _ _ _ = d at sim ⊢
  cases sim with
  | some rel => exact ⟨_,rfl,rel⟩

theorem exact_run (plan : Plan g es) (ready : Installed.Ready slots g pc s out) :
    ((plan.play slots pc).isSome ∧ (Installed.replay loans (Installed.view s) es).isSome) ↔
    (BranchExecution.execute loans s es).isSome := by
  rw [← Installed.exact_run ready]
  have sim := simulation (slots := slots) plan (.refl ready.2.2)
  generalize Installed.drive _ _ _ _ = d at sim ⊢
  generalize plan.play slots pc = r at sim ⊢
  cases sim <;> rfl

/-- Compare schedules even when their changes fall on opposite sides of
    a poll, choose different intermediate workers or fail at different cuts. -/
theorem confluence (rep : Represents g pc p) (a b : Plan g es)
    (left : a.play slots pc = some u) (right : b.play slots pc = some v) : Same u v := by
  obtain ⟨_,orig,one⟩ := uninterrupted a rep left
  obtain ⟨_,orig',two⟩ := uninterrupted b rep right
  cases Option.some.inj (orig.symm.trans orig')
  exact one.symm.trans two

theorem unique_position (rep : Represents g pc p) (a b : Plan g es)
    (left : a.play slots pc = some ⟨h,i⟩) (right : b.play slots pc = some ⟨h,j⟩)
    (separate : (h.map SharedReceive.discardEqual).Nodup) : i = j := by
  obtain ⟨_,_,l,r,e⟩ := confluence rep a b left right
  exact GraphMinimum.unique_destination separate l r e

theorem Same.transfer (rel : Same ⟨g,i⟩ dst) (ready : Installed.Ready slots g i s out) :
    ∃ q, normal s.source.program = normal q ∧
      Installed.Ready slots dst.code dst.pc ⟨⟨q,s.source.state⟩,s.lifetime⟩ out := by
  obtain ⟨_,q,l,r,eq⟩ := rel
  cases EndpointReplacement.unique_residual ready.2.2 l
  obtain ⟨wf,typed⟩ := Branch.check_iff.mp ready.1
  exact ⟨q,eq,Branch.check_iff.mpr ⟨wf,EndpointBehavior.typed_of_equal eq typed⟩,ready.2.1,r⟩


/-- Erase host-only events, action tags and proof arguments. A poll reads
    one row. A requested revision reads one entry of the precomputed map. -/
inductive Schedule where
  | stop
  | poll (committed value : Bool) (tail : Schedule)
  | change (rows : Array (Option Nat)) (target : Array EndpointTarget.Row) (yes no : Schedule)

def Plan.erase : Plan g es → Schedule
  | .stop => .stop
  | .input (.host _) tail => tail.erase
  | .input (.poll _ r) tail =>
    .poll (r.observation.control == .ok) r.value tail.erase
  | @Plan.change _ h _ rows _ yes no => .change rows.toArray (table h).toArray yes.erase no.erase

def Schedule.run : Schedule → Array EndpointTarget.Row → Nat →
    Option (Array EndpointTarget.Row × Nat × Nat)
  | .stop,code,i => some (code,i,0)
  | .poll committed value tail,code,i => do
    let row ← code[i]?
    let (last,j,n) ← tail.run code (row.next i committed value)
    return (last,j,n+1)
  | .change rows target yes no,code,i =>
    match rows[i]?.join with
    | some j => yes.run target j
    | none => no.run code i

theorem erase_guards (plan : Plan g es) (ok : plan.play slots pc = some dst) :
    plan.erase.run (table g).toArray pc =
      some ((table dst.code).toArray,dst.pc,(es.flatMap Event.replies).length) := by
  induction plan generalizing pc with
  | stop =>
    cases Option.some.inj ok
    rfl
  | input e tail ih =>
    obtain ⟨_,move,run⟩ := Option.bind_eq_some_iff.mp ok
    cases e with
    | host =>
      cases Option.some.inj move
      exact ih run
    | poll =>
      simp only [Installed.next, Option.bind_eq_bind, Option.bind_eq_some_iff] at move
      obtain ⟨row,fetch,_,_,same⟩ := move
      cases Option.some.inj same
      simp [Plan.erase,Schedule.run,Event.replies,fetch,ih run]
  | change rows valid yes no iy ino =>
    simp only [Plan.play] at ok
    simp only [Plan.erase,Schedule.run,List.getElem?_toArray]
    unfold lookup at ok
    split at ok <;> simp_all only <;> assumption


open Installed (Host Ready view replay)
open StagedExecution (Live)

/-- Recover the original execution and a well-typed continuation on the
    installed image. The two descriptions share the entire physical state. -/
theorem reconstruct (plan : Plan g es) (initial : Live slots loans c g i h s)
    (play : plan.play slots i = some dst) (host : replay loans h es = some j) :
    ∃ t q, BranchExecution.Run loans s es t ∧ normal t.source.program = normal q ∧
      view t = j ∧ Live slots loans c dst.code dst.pc j ⟨⟨q,t.source.state⟩,t.lifetime⟩ ∧
      Installed.Progress loans slots (table dst.code) dst.pc j c.output := by
  obtain ⟨addr,old,rel⟩ := uninterrupted plan initial.1.2.2 play
  suffices ∃ t, BranchExecution.Run loans s es t ∧ Live slots loans c g addr j t by
    obtain ⟨t,trace,current⟩ := this
    obtain ⟨q,same,ready⟩ := rel.transfer current.1
    have last : Live slots loans c dst.code dst.pc j ⟨⟨q,t.source.state⟩,t.lifetime⟩ :=
      ⟨ready,current.2.1,current.2.2⟩
    have progress := Installed.progress (loans := loans) ready (last.2.1.symm ▸ last.2.2.2.1)
    rw [last.2.1] at progress
    exact ⟨t,q,trace,same,current.2.1,last,progress⟩
  clear play plan rel
  induction es generalizing i h s with
  | nil =>
    cases Option.some.inj old
    cases Option.some.inj host
    exact ⟨s,.nil,initial⟩
  | cons e es ih =>
    obtain ⟨_,next,tail⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨_,record,rest⟩ := Option.bind_eq_some_iff.mp host
    obtain ⟨_,step,live⟩ := StagedExecution.live_poll initial next record
    obtain ⟨_,run,last⟩ := ih live rest tail
    exact ⟨_,.cons step run,last⟩

/-- A source contract for every future schedule, including revisions
    proposed after a blocked attempt or while the host holds loans. -/
def Correct (p : Surface.Program) (s : Sequence.State) (out : Sequence.Result) (g : Code) : Prop :=
  ∀ {es slots loans dst snapshot} (plan : Plan g es), Installed.fits slots s.owned →
    plan.play slots 0 = some dst → replay loans ⟨s.owned,{}⟩ es = some snapshot →
    (∃ q env t next, Surface.Run ⟨p,[],s⟩ (es.flatMap Event.replies) ⟨q,env,t.source.state⟩ ∧
      Surface.Specializes q env t.source.program ∧ normal t.source.program = normal next ∧
      Ready slots dst.code dst.pc ⟨⟨next,t.source.state⟩,t.lifetime⟩ out ∧
      view t = snapshot ∧ Lifetime.Safe loans snapshot.ledger ∧
      Lifetime.WellFormed snapshot.ledger ∧ BranchExecution.Owned loans t ∧
      Lifetime.Run loans {} (es.flatMap Event.lifetimes) snapshot.ledger) ∧
    (∀ v, dst.code[dst.pc]? = some (.ret v) →
      v.type = out.type ∧ snapshot.held = out.state.owned ∧
        ∃ q env, Surface.Run ⟨p,[],s⟩ (es.flatMap Event.replies) ⟨q,env,out.state⟩ ∧
          Surface.Returns q env v) ∧
    plan.erase.run (table g).toArray 0 = some ((table dst.code).toArray,dst.pc,(es.flatMap Event.replies).length)

theorem source (accepted : Surface.check p forbidden s = some out)
    (spec : Surface.specialize p [] = some b) (image : Branch.matchCode g 0 b = true) :
    Correct p s out g := by
  intro es slots loans dst snapshot plan fits play host
  obtain ⟨_,driver,eq⟩ := uninterrupted plan (Branch.matchCode_sound image) play
  refine ⟨?_,?_,erase_guards plan play⟩
  · obtain ⟨q,env,t,run,specialized,ready,rest⟩ := Installed.source accepted spec image fits driver host
    obtain ⟨next,same,live⟩ := eq.transfer ready
    exact ⟨q,env,t,next,run,specialized,same,live,rest⟩
  · intro v ret
    apply Installed.return_value accepted spec image fits driver host
    obtain ⟨_,_,a,b,e⟩ := eq
    have same := EndpointBehavior.same_offer a b e
    obtain ⟨row,h,tag⟩ := Installed.returned.mpr ret
    rw [h,Option.map_some,tag] at same
    exact Option.map_eq_some_iff.mp same


open Kernel
variable {V W : Type} {I : Interface V} {P : Kernel.Program V} {g : Gate V W}
  {slots : Installed.Slots} {loans : Lifetime.Loans} {ambient : W → Prop}
  {c : StagedExecution.Contract} {κ : Codec V} {b : Branch.Program} {t : Clock W} {h : Host}

/-- Installation at any reachable finite cut of an open kernel term.
    Source replay follows the original term. The actual worker can finish
    on another program with a different syntax for the same behavior. -/
theorem end_to_end (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient start.world) (wf : c.input.WF) (fits : Installed.fits slots c.input.owned)
    (typed : Typed I [] d c.input p (κ.port d c.output).result c.output.state)
    (pre : Run P g loans ⟨.active p,start,⟨c.input.owned,{}⟩⟩ before
      ⟨.active (expand κ b),t,h⟩)
    (agree : κ.agrees P) (code : Branch.matchCode graph pc b = true)
    (plan : Plan graph es) (play : plan.play slots pc = some dst)
    (host : replay loans h es = some j) :
    ∃ rest : BranchExecution.State, ∃ ls q, Run P g loans ⟨.active p,start,⟨c.input.owned,{}⟩⟩ (before ++ ls)
        ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = es ∧ (ls.map Label.spent).sum = 0 ∧
      replay loans ⟨c.input.owned,{}⟩ (before.flatMap Label.events ++ es) = some j ∧
      normal rest.source.program = normal q ∧
      Live slots loans c dst.code dst.pc j ⟨⟨q,rest.source.state⟩,rest.lifetime⟩ ∧
      Safe I ambient slots loans c.input.owned (κ.port d c.output)
        ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      Installed.Progress loans slots (table dst.code) dst.pc j c.output ∧
      plan.erase.run (table graph).toArray pc =
        some ((table dst.code).toArray,dst.pc,(es.flatMap Event.replies).length) := by
  have ok := (execution (Z := κ.port d c.output) checked gate world wf fits typed pre).1
  obtain ⟨s,initial⟩ := install (c := c) (κ := κ) (d := d) ok code
  obtain ⟨rest,q,trace,eq,seen,live,progress⟩ := reconstruct plan initial play host
  obtain ⟨ls,post,events,cost⟩ := reflect_trace (g := g) (t := t) agree trace
  rw [initial.2.1,seen] at post
  have all := pre.append post
  have replayed := all.account.2.2
  rw [List.flatMap_append,events] at replayed
  exact ⟨rest,ls,q,all,events,cost,replayed,eq,live,post.preserves checked gate ok,progress,
    erase_guards plan play⟩

/-- The executable interpreter may obtain the installed program from a
    resource-bearing argument. Replay includes the caller's disjoint frame. -/
theorem installed_execution {readout : RunnerBoundary.Term → V} {start : Clock W}
    (checked : Checked I P) (gate : g.Valid I ambient) (agree : κ.agrees P)
    (sup : StagedExecution.Supplies c e) (eval : StagedExecution.Evaluates e v)
    (world : ambient start.world) (fits : Installed.fits slots c.input.owned)
    (body : Typed I [Argument c readout] d c.input p (κ.port d c.output).result c.output.state)
    (pre : execute P g loans (enter p readout v start) before =
      some ⟨.active (expand κ b),t,h⟩)
    (image : Branch.matchCode graph pc b = true)
    (plan : Plan graph es) (play : plan.play slots pc = some dst)
    (host : replay loans h es = some j) :
    ∃ rest : BranchExecution.State, ∃ ls q,
      execute P g loans (enter p readout v start) (before ++ ls) =
        some ⟨.active (expand κ rest.source.program),t,j⟩ ∧
      ls.flatMap Label.events = es ∧ Custody c loans j ∧
      normal rest.source.program = normal q ∧
      Live slots loans c dst.code dst.pc j ⟨⟨q,rest.source.state⟩,rest.lifetime⟩ ∧
      Installed.Progress loans slots (table dst.code) dst.pc j c.output ∧
      plan.erase.run (table graph).toArray pc =
        some ((table dst.code).toArray,dst.pc,(es.flatMap Event.replies).length) := by
  have ok := entry (Z := κ.port d c.output) (loans := loans) sup eval world fits body
  have first := (execute_iff checked gate ok).mp pre
  obtain ⟨supply,value⟩ := input sup eval
  have wf : c.input.WF := (List.nodup_append.mp sup.1.1).1
  unfold enter at first
  rw [supply.2] at first
  obtain ⟨rest,ls,q,all,io,_,_,eq,live,safe,progress,cost⟩ :=
    end_to_end checked gate world wf fits (body.beta ⟨v,value,supply,rfl⟩) first agree image plan play host
  refine ⟨rest,ls,q,(execute_iff checked gate ok).mpr ?_,io,custody sup safe,eq,live,progress,cost⟩
  simpa only [enter,supply.2] using all

end Koto.LiveRevision
