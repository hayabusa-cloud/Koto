import Proof.LiveRevision
import Proof.RoleHistory
import Proof.RoleExecution

/-! A compact endpoint may merge addresses that the replacement keeps
    separate. A tag maintained from entry recovers the exact destination
    without storing the event log. The host retains the ownership ledger. -/
namespace Koto.EndpointHistory

open Branch (Code)
open BranchExecution (Event)
open EndpointTarget (table)
open Installed (drive)
open LiveRevision (Same)
open Role.Execution (drive_iff polls offers)

variable {a b : Code} {rows : Role.History.Table} {slots : Installed.Slots}
  {events : List Event} {i j : Nat}

private theorem follow (same : Same ⟨a,i⟩ ⟨b,j⟩)
    (left : drive (table a) slots i events = some u)
    (right : drive (table b) slots j events = some v) :
    Same ⟨a,u⟩ ⟨b,v⟩ := by
  induction events generalizing i j with
  | nil =>
    cases Option.some.inj left
    cases Option.some.inj right
    exact same
  | cons e es ih =>
    obtain ⟨_,l,ls⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨_,r,rs⟩ := Option.bind_eq_some_iff.mp right
    exact ih (same.step l r) ls rs

/-- The address at the cut is the one reached by running the new layout
    on this very prefix. The residual behaviors agree for every suffix. -/
theorem cut (ok : Role.History.check a b rows = true) (entry : Same ⟨a,0⟩ ⟨b,0⟩)
    (before : drive (table a) slots 0 events = some i) :
    ∃ tag j, Role.run (Role.History.step a rows) (0,0) (polls events) =
        some (offers events,i,tag) ∧ Role.History.resume rows (i,tag) = some j ∧
      drive (table b) slots 0 events = some j ∧ Same ⟨a,i⟩ ⟨b,j⟩ := by
  obtain ⟨names,old⟩ := drive_iff.mp before
  obtain ⟨ops,⟨pc,tag⟩,j,ha,track,hb,dst⟩ := Role.History.exact_prefix ok (polls events)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans old))
  have revised := drive_iff.mpr ⟨names,hb⟩
  exact ⟨tag,j,track,dst,revised,follow entry before revised⟩

/-- The exact address accepts the original session and owned values. A
    single host replay accounts for all loans and releases on both sides. -/
def Correct (p : Surface.Program) (initial : Sequence.State) (out : Sequence.Result)
    (a b : Code) (rows : Role.History.Table) : Prop :=
  ∀ {slots loans events i snapshot}, Installed.fits slots initial.owned →
    drive (table a) slots 0 events = some i →
    Installed.replay loans ⟨initial.owned,{}⟩ events = some snapshot →
    ∃ tag j q env t next,
      Role.run (Role.History.step a rows) (0,0) (polls events) = some (offers events,i,tag) ∧
      Role.History.resume rows (i,tag) = some j ∧ drive (table b) slots 0 events = some j ∧
      Surface.Run ⟨p,[],initial⟩ (events.flatMap Event.replies) ⟨q,env,t.source.state⟩ ∧
      Surface.Specializes q env t.source.program ∧
      EndpointBehavior.normal t.source.program = EndpointBehavior.normal next ∧
      Installed.Ready slots b j ⟨⟨next,t.source.state⟩,t.lifetime⟩ out ∧
      Installed.view t = snapshot ∧ Lifetime.Safe loans snapshot.ledger ∧
      Lifetime.WellFormed snapshot.ledger ∧ BranchExecution.Owned loans t ∧
      Lifetime.Run loans {} (events.flatMap Event.lifetimes) snapshot.ledger

theorem source (ok : Role.History.check a b rows = true) (entry : Same ⟨a,0⟩ ⟨b,0⟩)
    (accepted : Surface.check p forbidden initial = some out)
    (spec : Surface.specialize p [] = some body) (image : Branch.matchCode a 0 body = true) :
    Correct p initial out a b rows := by
  intro slots loans events i snapshot schema before host
  obtain ⟨tag,j,track,dst,revised,same⟩ := cut ok entry before
  obtain ⟨q,env,t,run,specialized,ready,account⟩ :=
    Installed.source accepted spec image schema before host
  obtain ⟨next,equal,transferred⟩ := same.transfer ready
  exact ⟨tag,j,q,env,t,next,track,dst,revised,run,specialized,equal,transferred,account⟩

open Branch (Program Represents)
open HandlerCut (frontier)
open EndpointBehavior (normal Fresh)

/-- Keep only commits before return. Each witness starts with an empty
    ledger and issues no loans, so release never has to wait. -/
private def witness (p : Program) : List Role.Poll → List Event
  | [] => []
  | ⟨false,_⟩ :: qs => witness p qs
  | ⟨true,bit⟩ :: qs =>
    match frontier p with
    | .returned _ => witness p qs
    | .offered act =>
      .poll act ⟨⟨0,.ok⟩,bit⟩ :: witness (EndpointBehavior.next p bit) qs

private theorem witness_eq (eq : normal p = normal q) (qs) : witness p qs = witness q qs := by
  induction qs generalizing p q with
  | nil => rfl
  | cons poll qs ih =>
    cases poll with
    | mk commit bit =>
      cases commit
      · exact ih eq
      · simp only [witness, EndpointBehavior.same_frontier eq]
        cases frontier q with
        | returned => exact ih eq
        | offered => exact congrArg (List.cons _) (ih (EndpointBehavior.same_next eq bit))

private theorem realize (loans : Lifetime.Loans)
    (h : Installed.Ready slots a i ⟨⟨p,s⟩,life⟩ out)
    (empty : life.live = []) (fresh : Fresh s life)
    (run : Role.run (Role.target a) i qs = some (ops,j)) :
    drive (table a) slots i (witness p qs) = some j ∧
    (Installed.replay loans ⟨s.owned,life⟩ (witness p qs)).isSome := by
  induction qs generalizing i p s life ops with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    exact ⟨rfl,rfl⟩
  | cons poll qs ih =>
    obtain ⟨op,d,tail,step,rest,rfl⟩ := Role.Live.run_cons run
    obtain ⟨row,fetch,eq⟩ := Option.map_eq_some_iff.mp step
    have dest := (Prod.mk.inj eq).2
    rcases poll with ⟨commit,bit⟩
    cases commit
    · change i = d at dest
      subst d
      exact ih h empty fresh rest
    rw [witness]
    cases head : frontier p with
    | returned v =>
      have rep : Represents a i p := h.2.2
      cases rep with
      | pure hit =>
        rw [EndpointTarget.ret_offer hit] at fetch
        cases Option.some.inj fetch
        simp [EndpointTarget.Row.next] at dest
        subst d
        exact ih h empty fresh rest
      | _ => cases head
    | offered act =>
      obtain ⟨wf,typed⟩ := Branch.check_iff.mp h.1
      obtain ⟨after,valid,_⟩ := EndpointBehavior.typed_offer typed head
      obtain ⟨ledger,flow,noLive,fresh'⟩ := EndpointBehavior.free_commit valid wf empty fresh loans
      have event := EndpointBehavior.commit (progress := 0) (b := bit) head valid flow
      obtain ⟨k,move,rep⟩ := Installed.project_step event typed h.2.1 h.2.2
      have kd : k = d := by
        simp only [Installed.next,fetch,Option.bind_eq_bind,Option.bind_some,guard] at move
        split at move
        · exact (Option.some.inj move).symm.trans dest
        · contradiction
      subst k
      obtain ⟨driven,replayed⟩ := ih (h.after event rep) noLive fresh' rest
      have record := Installed.projects event
      simp only [Installed.view] at record
      exact ⟨by simpa only [drive,move,Option.bind_some] using driven,
        by simpa only [Installed.replay,record,Option.bind_some] using replayed⟩

/-- Even an encoder of the complete event history needs one name per
    cell at this address. Correctness is required only on prefixes accepted
    by both drivers and the host, with a common resource schema. -/
def LowerBound (initial : Sequence.State) (a b : Code) (rows : Role.History.Table) : Prop :=
  ∀ {slots loans} {i : Nat} {row : List Role.History.Cell} {M : Type},
    Installed.fits slots initial.owned → rows[i]? = some row →
    ∀ (encode : List Event → M) (decode : Nat → M → Nat),
    (∀ es x y, drive (table a) slots 0 es = some x →
      drive (table b) slots 0 es = some y →
      (Installed.replay loans ⟨initial.owned,{}⟩ es).isSome → decode x (encode es) = y) →
    ∃ names : List M, names.length = row.length ∧ names.Nodup

theorem necessary (ok : Role.History.check a b rows = true) (entry : Same ⟨a,0⟩ ⟨b,0⟩)
    (checked : Branch.check p initial = some out) (image : Represents a 0 p) :
    LowerBound initial a b rows := by
  intro slots loans i row M schema hit encode decode correct
  have ready : Installed.Ready slots a 0 (Installed.start p initial) out := ⟨checked,schema,image⟩
  obtain ⟨q,same,revised⟩ := entry.transfer ready
  apply Role.History.necessary ok hit (fun qs => encode (witness p qs)) decode
  intro qs ops x y left right
  have fresh : Fresh initial {} := by simp [Fresh]
  obtain ⟨old,host⟩ := realize loans ready rfl fresh left
  have new := (realize loans revised rfl fresh right).1
  rw [← witness_eq same qs] at new
  exact correct _ x y old new host

end Koto.EndpointHistory
