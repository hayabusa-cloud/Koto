import Proof.SurfaceTyping
import Proof.BranchExecution
import Proof.EndpointTarget

/-! The target driver has only a counter and the emitted rows. The host
    owns the handles and the request ledger. Neither reads a source term,
    a residual session or the other's state. Both see the same events. -/
namespace Koto.Installed
open Sequence (Resource Action)
open Branch (Code Represents Reply)
open BranchExecution (Event)
open EndpointTarget (Row table actionTag valueTag)

abbrev Slots := Nat → Sequence.Kind

def fits (slots : Slots) (rs : List Resource) : Prop :=
  ∀ r ∈ rs, slots r.name = r.kind

/-- Resources keep their original numbers when the inventory shrinks.
    The default outside the inventory is immaterial to a checked driver. -/
def slotsOf : List Resource → Slots
  | [], _ => .fd
  | r :: rs, i => if r.name = i then r.kind else slotsOf rs i

theorem fits_of_distinct {rs : List Resource} (ids : (rs.map Resource.name).Nodup) :
    fits (slotsOf rs) rs := by
  induction rs with
  | nil => simp [fits]
  | cons r rs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ids
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [slotsOf]
    · have ne : r.name ≠ q.name := fun eq => fresh (eq.symm ▸ List.mem_map_of_mem mem)
      simpa only [slotsOf,ne,ite_false] using ih rest q mem

/-- Ownership distinguishes a descriptor from a buffer. Numeric release
    tags retain only the number, so it must identify at most one kind. -/
theorem fits_iff_distinct {rs : List Resource} (wf : rs.Nodup) :
    (∃ slots, fits slots rs) ↔ (rs.map Resource.name).Nodup := by
  refine ⟨?_,fun ids => ⟨_,fits_of_distinct ids⟩⟩
  rintro ⟨slots,ok⟩
  induction rs with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp wf
    refine List.nodup_cons.mpr ⟨?_,ih rest (fun q h => ok q (List.mem_cons_of_mem _ h))⟩
    intro hit
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp hit
    have same : q.kind = r.kind := (ok q (by simp [mem])).symm.trans
      ((congrArg slots eq).trans (ok r (by simp)))
    have ident : q = r := by cases q; cases r; simp only [Resource.mk.injEq]; exact ⟨same,eq⟩
    exact fresh (ident ▸ mem)

/-- A certificate checks the numbering of the declarations once. -/
theorem numbered {rs : List Resource} (ids : rs.map Resource.name = List.range rs.length) :
    fits (slotsOf rs) rs := by
  apply fits_of_distinct
  rw [ids]
  exact List.nodup_range

def named (slots : Slots) : Action → Bool
  | .release r => slots r.name == r.kind
  | _ => true

theorem named_valid {s : Sequence.State} (schema : fits slots s.owned) (valid : Action.Valid a s u) :
    named slots a = true := by
  cases valid with
  | release h => exact beq_iff_eq.mpr (schema _ h)
  | _ => rfl

def decode (slots : Slots) : Nat → Option Action
  | 3 => some (.send .unit)
  | 4 => some (.send (.bool false))
  | 5 => some (.send (.bool true))
  | 6 => some (.recv .unit)
  | 7 => some (.recv .bool)
  | 8 => some .close
  | n + 9 => some (.release ⟨slots n,n⟩)
  | _ => none

theorem decode_action (h : named slots a = true) :
    decode slots (actionTag a) = some a := by
  cases a with
  | close => rfl
  | send v =>
    cases v with
    | unit => rfl
    | bool b => cases b <;> rfl
  | recv t => cases t <;> rfl
  | release r =>
    rcases r with ⟨k,n⟩
    simp only [named,beq_iff_eq] at h
    rw [actionTag,Nat.add_comm]
    change some (Action.release ⟨slots n,n⟩) = _
    rw [h]

/-- The numeric ABI uses one namespace for released resources. -/
theorem action_eq {slots : Slots} {a b : Action}
    (left : named slots a = true) (right : named slots b = true)
    (same : actionTag a = actionTag b) : a = b := by
  exact Option.some.inj ((decode_action left).symm.trans
    ((congrArg (decode slots) same).trans (decode_action right)))

def next (rows : List Row) (slots : Slots) (pc : Nat) : Event → Option Nat
  | .host _ => some pc
  | .poll a reply => do
    let row ← rows[pc]?
    guard (named slots a && row.offer == actionTag a)
    return row.next pc (reply.observation.control == .ok) reply.value

def drive (rows : List Row) (slots : Slots) : Nat → List Event → Option Nat
  | pc, [] => some pc
  | pc, e :: es => (next rows slots pc e).bind fun j => drive rows slots j es

structure Host where
  held : List Resource
  ledger : Lifetime.State

def view (s : BranchExecution.State) : Host := ⟨s.source.state.owned, s.lifetime⟩

def observe (loans : Lifetime.Loans) (h : Host) : Event → Option Host
  | .host ev =>
    if Execution.HostAllowed loans ⟨h.held, none⟩ ev then
      (Lifetime.advance loans h.ledger ev).map (fun l => ⟨h.held,l⟩)
    else none
  | .poll a reply =>
    if reply.observation.control = .ok then
      (Execution.retire loans a h.ledger).map fun l =>
        match a with
        | .release r => ⟨h.held.erase r,l⟩
        | _ => ⟨h.held,l⟩
    else some h

def replay (loans : Lifetime.Loans) : Host → List Event → Option Host
  | h, [] => some h
  | h, e :: es => (observe loans h e).bind fun j => replay loans j es

variable {slots : Slots} {code : Code} {pc dst : Nat} {loans : Lifetime.Loans}
  {s t : BranchExecution.State} {e : Event} {events : List Event}

theorem projects (step : BranchExecution.Step loans s e t) :
    observe loans (view s) e = some (view t) := by
  cases step with
  | @host ev _ _ c allowed actual =>
    have hx : Execution.HostAllowed loans ⟨c.state.owned,none⟩ ev := by
      cases ev <;> exact allowed
    simp [observe,view,hx,Lifetime.advance_iff.mpr actual]
  | @commit a _ _ _ _ _ _ _ h flow =>
    have retired := Execution.retire_iff.mpr flow
    cases h <;> simp [observe, view, retired]
  | receive h => cases h; rfl
  | wait ne => simp [observe,ne]
  | waitReceive ne => simp [observe,ne]

theorem schema_step (step : BranchExecution.Step loans s e t)
    (schema : fits slots (view s).held) : fits slots (view t).held := by
  intro r mem
  cases step with
  | commit valid _ => exact schema _ (valid.no_mint mem)
  | receive valid => exact schema _ (valid.no_mint mem)
  | _ => exact schema r mem

private theorem offered {row : Row} (fetch : (table code)[pc]? = some row)
    (valid : named slots a = true) (offer : row.offer = actionTag a) (reply : Reply) :
    next (table code) slots pc (.poll b reply) = some dst ↔
      a = b ∧ row.next pc (reply.observation.control == .ok) reply.value = dst := by
  simp only [next, fetch, Option.bind_eq_bind, Option.bind_some, guard, Bool.and_eq_true,
    beq_iff_eq, offer]
  split
  next h =>
    have eq := action_eq valid h.1 h.2
    simp [eq]
  next h =>
    have ne : a ≠ b := by rintro rfl; exact h ⟨valid,rfl⟩
    simp [ne, failure]

theorem offered_iff {row : Row} (fetch : (table code)[pc]? = some row)
    (valid : named slots a = true) (offer : row.offer = actionTag a) (reply : Reply) :
    (next (table code) slots pc (.poll b reply)).isSome ↔ b = a := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨dst,step⟩
    exact ((offered fetch valid offer reply).mp step).1.symm
  · rintro rfl
    exact ⟨_,(offered fetch valid offer reply).mpr ⟨rfl,rfl⟩⟩

theorem distinct_tags (v : Sequence.Value) (a : Action) :
    valueTag v ≠ actionTag a := by
  have small (u : Sequence.Value) : valueTag u < 3 := by
    cases u with
    | unit => decide
    | bool b => cases b <;> decide
  have lower : 3 ≤ actionTag a := by
    cases a with
    | send => rw [actionTag]; omega
    | recv t => cases t <;> decide
    | close => decide
    | release => rw [actionTag]; omega
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (small _) lower)

/-- The only observation needed for a return is the numeric offer. -/
theorem returned {v : Sequence.Value} :
    (∃ row, (table code)[pc]? = some row ∧ row.offer = valueTag v) ↔
    code[pc]? = some (.ret v) := by
  constructor
  · rintro ⟨row,fetch,tag⟩
    rw [EndpointTarget.fetch] at fetch
    obtain ⟨i,atPC,rfl⟩ := Option.map_eq_some_iff.mp fetch
    rw [atPC]
    cases i with
    | action a _ => exact (distinct_tags v a tag.symm).elim
    | receive => exact (distinct_tags v (.recv .bool) tag.symm).elim
    | ret u =>
      have inj : Function.Injective valueTag := by
        intro x y
        cases x <;> cases y <;> decide +revert
      rw [inj (show valueTag u = valueTag v from tag)]
  · intro h
    exact ⟨_,EndpointTarget.ret_offer h,rfl⟩

private theorem stopped (fetch : code[pc]? = some (.ret v)) (a : Action) (r : Reply) :
    next (table code) slots pc (.poll a r) = none := by
  have clash := distinct_tags v a
  simp [next,EndpointTarget.ret_offer fetch,clash,guard]

theorem reflect_step {h : Host}
    (typed : Branch.Typed s.source.program s.source.state out)
    (schema : fits slots (view s).held) (rep : Represents code pc s.source.program)
    (move : next (table code) slots pc e = some dst)
    (record : observe loans (view s) e = some h) :
    ∃ t, BranchExecution.Step loans s e t ∧ Represents code dst t.source.program ∧ view t = h := by
  rcases s with ⟨⟨p,base⟩,life⟩
  change Branch.Typed p base out at typed
  change Represents code pc p at rep
  cases e with
  | host ev =>
    cases Option.some.inj move
    simp only [observe] at record
    split at record
    next allow =>
      obtain ⟨l,step,rfl⟩ := Option.map_eq_some_iff.mp record
      have ok : Execution.HostAllowed loans base ev := by cases ev <;> exact allow
      exact ⟨_,.host ok (Lifetime.advance_iff.mp step),rep,rfl⟩
    next => contradiction
  | poll a r =>
    rcases r with ⟨⟨progress,ctrl⟩,bit⟩
    cases rep with
    | pure fetch => rw [stopped fetch] at move; contradiction
    | seq fetch tail =>
      cases typed with
      | seq valid _ =>
        obtain ⟨rfl,pcEq⟩ := (offered (EndpointTarget.action_offer fetch)
          (named_valid schema valid) rfl _).mp move
        by_cases ok : ctrl = .ok
        · subst ctrl
          simp [Row.next] at pcEq
          subst dst
          simp only [observe,view,ite_true] at record
          obtain ⟨l,retired,rfl⟩ := Option.map_eq_some_iff.mp record
          refine ⟨_,.commit valid (Execution.retire_iff.mp retired),tail,?_⟩
          cases valid <;> rfl
        · simp [Row.next,ok] at pcEq
          subst dst
          exact ⟨_,.wait ok,.seq fetch tail,by simpa [observe,ok] using record⟩
    | receive fetch left right =>
      cases typed with
      | receive valid _ _ =>
        obtain ⟨rfl,pcEq⟩ := (offered (EndpointTarget.receive_offer fetch)
          (named_valid schema valid) rfl _).mp move
        by_cases ok : ctrl = .ok
        · subst ctrl
          simp [Row.next] at pcEq
          subst dst
          refine ⟨_,.receive valid,?_,?_⟩
          · cases bit <;> assumption
          · cases valid; exact Option.some.inj record
        · simp [Row.next,ok] at pcEq
          subst dst
          exact ⟨_,.waitReceive ok,.receive fetch left right,by simpa [observe,ok] using record⟩

theorem project_step (step : BranchExecution.Step loans s e t)
    (typed : Branch.Typed s.source.program s.source.state out)
    (schema : fits slots (view s).held) (rep : Represents code pc s.source.program) :
    ∃ dst, next (table code) slots pc e = some dst ∧ Represents code dst t.source.program := by
  rcases s with ⟨⟨p,base⟩,life⟩
  change Branch.Typed p base out at typed
  change Represents code pc p at rep
  cases step with
  | host => exact ⟨_, rfl, rep⟩
  | commit valid _ =>
    cases rep with
    | seq fetch tail =>
      exact ⟨_,(offered (EndpointTarget.action_offer fetch) (named_valid schema valid) rfl _).mpr
        ⟨rfl, by simp [Row.next]⟩,tail⟩
  | @receive _ _ _ _ _ _ bit valid =>
    cases rep with
    | receive fetch l r =>
      refine ⟨_,(offered (EndpointTarget.receive_offer fetch)
        (named_valid schema valid) rfl _).mpr ⟨rfl,rfl⟩,?_⟩
      cases bit <;> assumption
  | wait ne =>
    cases rep with
    | seq fetch tail =>
      cases typed with
      | seq valid _ =>
        exact ⟨pc,(offered (EndpointTarget.action_offer fetch)
          (named_valid schema valid) rfl _).mpr ⟨rfl,by simp [Row.next,ne]⟩,.seq fetch tail⟩
  | waitReceive ne =>
    cases rep with
    | receive fetch l r =>
      exact ⟨pc,(offered (EndpointTarget.receive_offer fetch)
        (a := .recv .bool) (slots := slots) rfl rfl _).mpr
        ⟨rfl,by simp [Row.next,ne]⟩,.receive fetch l r⟩

def Ready (slots : Slots) (code : Code) (pc : Nat) (s : BranchExecution.State)
    (out : Sequence.Result) : Prop :=
  Branch.check s.source.program s.source.state = some out ∧
  fits slots (view s).held ∧ Represents code pc s.source.program

theorem Ready.after (h : Ready slots code pc s out)
    (step : BranchExecution.Step loans s e t) (rep : Represents code dst t.source.program) :
    Ready slots code dst t out := by
  obtain ⟨wf,typed⟩ := Branch.check_iff.mp h.1
  exact ⟨Branch.check_iff.mpr (step.source_run.preserves wf typed),schema_step step h.2.1,rep⟩

theorem project (h : Ready slots code pc s out) (run : BranchExecution.Run loans s events t) :
    replay loans (view s) events = some (view t) ∧
    ∃ dst, drive (table code) slots pc events = some dst ∧ Ready slots code dst t out := by
  induction run generalizing pc with
  | nil => exact ⟨rfl, _, rfl, h⟩
  | cons step _ ih =>
    obtain ⟨_,move,rep⟩ := project_step step (Branch.check_iff.mp h.1).2 h.2.1 h.2.2
    obtain ⟨record,_,tail,ready⟩ := ih (h.after step rep)
    exact ⟨by simp [replay,projects step,record],_,by simp [drive,move,tail],ready⟩

/-- Exact factorization of admission, including prefixes that stop at a
    pending instruction. The independent runs share only the event list. -/
theorem exact_run (h : Ready slots code pc s out) :
    ((drive (table code) slots pc events).isSome ∧
      (replay loans (view s) events).isSome) ↔
    (BranchExecution.execute loans s events).isSome := by
  constructor
  · induction events generalizing s pc with
    | nil => exact fun _ => rfl
    | cons e es ih =>
      rintro ⟨move,record⟩
      obtain ⟨_,d⟩ := Option.isSome_iff_exists.mp move
      obtain ⟨_,r⟩ := Option.isSome_iff_exists.mp record
      obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp d
      obtain ⟨_,seen,rest⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨t,step,rep,rfl⟩ := reflect_step (Branch.check_iff.mp h.1).2 h.2.1 h.2.2 head seen
      simpa only [BranchExecution.execute, BranchExecution.advance_iff.mpr step,
        Option.bind_some] using ih (h.after step rep)
          ⟨Option.isSome_iff_exists.mpr ⟨_,tail⟩,Option.isSome_iff_exists.mpr ⟨_,rest⟩⟩
  · intro accepted
    obtain ⟨_,exec⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨host,_,target,_⟩ := project h (BranchExecution.execute_iff.mp exec)
    simp [host,target]

theorem reconstruct (h : Ready slots code pc s out)
    (driver : drive (table code) slots pc events = some dst)
    (host : replay loans (view s) events = some snapshot) :
    ∃ t, BranchExecution.Run loans s events t ∧
      Ready slots code dst t out ∧ view t = snapshot := by
  have someRun := (exact_run (loans := loans) (events := events) h).mp (by simp [driver,host])
  obtain ⟨t,exec⟩ := Option.isSome_iff_exists.mp someRun
  have run := BranchExecution.execute_iff.mp exec
  obtain ⟨host',_,driver',ready⟩ := project h run
  cases Option.some.inj (driver'.symm.trans driver)
  exact ⟨t,run,ready,Option.some.inj (host'.symm.trans host)⟩

/-- At an admitted cut, the same earlier host evidence suffices for every
    suffix of a replacement with the same residual. This includes refusals. -/
theorem replace (old : Ready slots code pc s out) (fresh : Represents other dst s.source.program)
    (host : replay loans (view s) events = some snapshot) :
    (drive (table code) slots pc events).isSome =
      (drive (table other) slots dst events).isSome := by
  have new : Ready slots other dst s out := ⟨old.1,old.2.1,fresh⟩
  have eq := (exact_run (events := events) (loans := loans) old).trans (exact_run new).symm
  simpa [host] using eq

def start (p : Branch.Program) (s : Sequence.State) : BranchExecution.State :=
  ⟨⟨p,s⟩,{}⟩

/-- Reconstruct an actual execution of the named source. The physical
    history can interleave host events even after the last logical poll. -/
theorem source {p : Surface.Program} {s : Sequence.State} {b : Branch.Program}
    (accepted : Surface.check p forbidden s = some out)
    (spec : Surface.specialize p [] = some b) (image : Branch.matchCode code 0 b = true)
    (schema : fits slots s.owned)
    (driver : drive (table code) slots 0 events = some dst)
    (host : replay loans ⟨s.owned,{}⟩ events = some snapshot) :
    ∃ q env t, Surface.Run ⟨p,[],s⟩ (events.flatMap Event.replies) ⟨q,env,t.source.state⟩ ∧
      Surface.Specializes q env t.source.program ∧ Ready slots code dst t out ∧
      view t = snapshot ∧ Lifetime.Safe loans snapshot.ledger ∧
      Lifetime.WellFormed snapshot.ledger ∧ BranchExecution.Owned loans t ∧
      Lifetime.Run loans {} (events.flatMap Event.lifetimes) snapshot.ledger := by
  have good := Surface.checked_specializes accepted spec
  have h : Ready slots code 0 (start b s) out :=
    ⟨good,schema,Branch.matchCode_sound image⟩
  obtain ⟨t,run,ready,rfl⟩ := reconstruct h driver host
  obtain ⟨q,env,namedRun,specialized⟩ :=
    Surface.Specializes.source_run run.source_run (Surface.specialize_sound spec)
  obtain ⟨_,_,safe,wf,owned⟩ := BranchExecution.checked_execution_preserves good run
  exact ⟨q,env,t,namedRun,specialized,ready,rfl,safe,wf,owned,run.lifetime_run⟩

theorem return_value {p : Surface.Program} {s : Sequence.State} {b : Branch.Program}
    (accepted : Surface.check p forbidden s = some out)
    (spec : Surface.specialize p [] = some b) (image : Branch.matchCode code 0 b = true)
    (schema : fits slots s.owned)
    (driver : drive (table code) slots 0 events = some dst)
    (host : replay loans ⟨s.owned,{}⟩ events = some snapshot)
    (result : ∃ row, (table code)[dst]? = some row ∧ row.offer = valueTag v) :
    v.type = out.type ∧ snapshot.held = out.state.owned ∧
    ∃ q env, Surface.Run ⟨p,[],s⟩ (events.flatMap Event.replies) ⟨q,env,out.state⟩ ∧
      Surface.Returns q env v := by
  obtain ⟨q,env,⟨⟨rest,u⟩,l⟩,run,spec',ready,rfl,_⟩ :=
    source accepted spec image schema driver host
  have returned := returned.mp result
  have rep : Represents code dst rest := ready.2.2
  have typed : Branch.Typed rest u out := (Branch.check_iff.mp ready.1).2
  cases rep with
  | pure fetch =>
    cases Option.some.inj (fetch.symm.trans returned)
    cases typed
    exact ⟨rfl,rfl,q,env,run,spec'.source_return⟩
  | seq fetch => simp_all
  | receive fetch => simp_all

/-- The unchecked dispatch path needs only a row and the two reply bits.
    Its cost counts row reads. A failed lookup produces no result. -/
def dispatch (rows : List Row) : Nat → List Reply → Option (Nat × Nat)
  | pc, [] => some (pc,0)
  | pc, r :: tail => do
    let row ← rows[pc]?
    let (dst,reads) ← dispatch rows
      (row.next pc (r.observation.control == .ok) r.value) tail
    return (dst,reads+1)

/-- Erasing the guards after admission preserves the counter, with exactly
    one read per poll, including retries, and none for host-only events. -/
theorem erase_guards {rows : List Row} (accepted : drive rows slots pc events = some dst) :
    dispatch rows pc (events.flatMap Event.replies) =
      some (dst,(events.flatMap Event.replies).length) := by
  induction events generalizing pc with
  | nil =>
    cases Option.some.inj accepted
    rfl
  | cons e es ih =>
    obtain ⟨j,move,run⟩ := Option.bind_eq_some_iff.mp accepted
    cases e with
    | host =>
      cases Option.some.inj move
      exact ih run
    | poll a r =>
      simp only [next, Option.bind_eq_bind, Option.bind_eq_some_iff] at move
      obtain ⟨row,fetch,_,_,same⟩ := move
      cases Option.some.inj same
      simp [Event.replies, dispatch, fetch, ih run]

/-- The slot premise is essential even if both drivers use the same
    tables. A descriptor and a buffer can have identical action tags. -/
theorem different_handles (n : Nat) (r : Reply) :
    actionTag (.release ⟨.fd,n⟩) = actionTag (.release ⟨.buffer,n⟩) ∧
    next [⟨9+n,1,1⟩] (fun _ => .fd) 0 (.poll (.release ⟨.buffer,n⟩) r) = none :=
  ⟨rfl,rfl⟩

end Koto.Installed
