import Proof.RoleLive
import Proof.CapturedRelease
import Proof.KernelHost

/-! The source unfolds one guarded turn at a time. The installed table sees
    only a row number. Host events update a single ledger across all turns. -/
namespace Koto.Role.Execution
open Sequence (Action Resource State Session)
open EndpointTarget (actionTag table)
open Installed (Slots Host)
open BranchExecution (Event)
open Kernel (Physical)

def session : List Bool → Session
  | [] => .end
  | true :: w => .send .bool (session w)
  | false :: w => .recv .bool (session w)

def cleanup (rs : List Resource) : Plan :=
  rs.foldr (fun r p => .send (.release r) p) .done

/-- The end of a word permits recurrence or close. After close only the
    remaining releases are possible. No back edge creates a new owner. -/
inductive Shape (s : Spec) : Plan → State → Prop where
  | turn : Follows s.owned w p → Shape s p ⟨s.owned, some (session w)⟩
  | exit : Shape s (cleanup rs) ⟨rs, none⟩

variable {s : Spec} {g : Branch.Code} {es : Entries} {i j : Nat}
  {slots : Slots} {loans : Lifetime.Loans} {h h' : Host} {p p' : Plan}
  {u : State} {q : Poll} {tag : Nat} {events : List Event}

def Safe (s : Spec) (slots : Slots) (loans : Lifetime.Loans) (p : Plan) (h : Host) : Prop :=
  ∃ u, Shape s p u ∧ Physical slots loans s.owned u h

private def Offered (s : Spec) (u : State) (q : Poll) (tag : Nat) (p' : Plan) : Prop :=
  (tag = 0 ∧ u.owned = []) ∨
    ∃ a t, tag = actionTag a ∧ a.Valid u t ∧ Shape s p' (if q.commit then t else u)

private theorem Shape.offered (shape : Shape s p u)
    (act : p.poll q = some (tag, p')) : Offered s u q tag p' := by
  cases shape with
  | @exit rs =>
    cases rs with
    | nil =>
      cases Option.some.inj act
      exact .inl ⟨rfl,rfl⟩
    | cons r rs =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj act)
      refine .inr ⟨.release r,_,rfl,.release (by simp),?_⟩
      cases q with
      | mk c b =>
        cases c
        · exact .exit (rs := r :: rs)
        · simp only [List.erase_cons_head]
          exact .exit (rs := rs)
  | turn h =>
    cases h with
    | recur => contradiction
    | finish =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj act)
      refine .inr ⟨.close,_,rfl,.close,?_⟩
      cases q with
      | mk c b =>
        cases c
        · exact .turn .finish
        · exact .exit
    | @send w rest bit tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj act)
      refine .inr ⟨.send (.bool bit),_,rfl,.send,?_⟩
      cases q with
      | mk c b =>
        cases c
        · exact .turn (.send tail)
        · exact .turn tail
    | recv yes no =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj act)
      refine .inr ⟨.recv .bool,_,rfl,.recv,?_⟩
      cases q with
      | mk c b =>
        cases c
        · exact .turn (.recv yes no)
        · cases b
          · exact .turn no
          · exact .turn yes

private theorem Safe.offered (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h) (act : source s q p = some (tag,p')) :
    ∃ st, Physical slots loans s.owned st h ∧ Offered s st q tag p' := by
  obtain ⟨st,shape,physical⟩ := safe
  cases p with
  | again k =>
    obtain ⟨body,entry,follows,_⟩ := turn_contract ok atPC
    rw [source,entry,Option.bind_some] at act
    have owned : st.owned = s.owned := by
      generalize eq : Plan.again k = x at shape
      cases shape with
      | turn => rfl
      | @exit rs => cases rs <;> contradiction
    cases st with
    | mk rs session =>
      change rs = _ at owned
      subst rs
      exact ⟨⟨s.owned,some (Execution.session s.word)⟩,
        ⟨physical.wf,physical.schema,physical.held,physical.owned,physical.partition,
        physical.safe,physical.valid⟩,(Shape.turn follows).offered act⟩
  | _ => exact ⟨_,physical,shape.offered act⟩

def input (r : Branch.Reply) : Poll := ⟨r.observation.control == .ok,r.value⟩

def polls : List Event → List Poll
  | [] => []
  | .host _ :: rest => polls rest
  | .poll _ r :: rest => input r :: polls rest

def offers : List Event → List Nat
  | [] => []
  | .host _ :: rest => offers rest
  | .poll a _ :: rest => actionTag a :: offers rest

def named (slots : Slots) : List Event → Bool
  | [] => true
  | .host _ :: rest => named slots rest
  | .poll a _ :: rest => Installed.named slots a && named slots rest

/-- Table execution reads the full interleaved report. Dropping host-only
    events produces precisely the polls and action names it can accept. -/
theorem drive_iff :
    Installed.drive (table g) slots i events = some j ↔ named slots events = true ∧
      run (target g) i (polls events) = some (offers events,j) := by
  induction events generalizing i with
  | nil => simp [Installed.drive,named,polls,offers,run]
  | cons e rest ih =>
    cases e with
    | host => exact ih
    | poll a r =>
      cases fetch : (table g)[i]? with
      | none => simp [Installed.drive,Installed.next,fetch,run,target,polls,offers]
      | some row =>
        by_cases name : Installed.named slots a = true
        · by_cases eq : row.offer = actionTag a
          · simp [Installed.drive,Installed.next,fetch,guard,name,eq,ih,run,target,polls,
              offers,named,input,Option.bind_eq_some_iff]
          · simp [Installed.drive,Installed.next,fetch,guard,name,eq,run,target,polls,
              offers,Option.bind_eq_some_iff]
        · simp [Installed.drive,Installed.next,fetch,guard,name,named,failure]

/-- The host checks admission and settlement independently of the table.
    This equivalence also covers prefixes either side refuses. -/
theorem accepts_iff (ok : check s g es = true) (atPC : fits g es i p = true) :
    ((∃ j, Installed.drive (table g) slots i events = some j) ∧
      Installed.replay loans h events = some h') ↔
    (named slots events = true ∧
      (∃ last, run (source s) p (polls events) = some (offers events,last)) ∧
      Installed.replay loans h events = some h') := by
  obtain ⟨ops,last,dst,hs,ht,_⟩ := simulation ok (polls events) atPC
  simp only [drive_iff,hs,ht,Option.some.injEq,Prod.mk.injEq]
  simp [and_assoc]

private theorem Safe.advance {a : Action} {r : Branch.Reply}
    (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h) (name : Installed.named slots a = true)
    (seen : source s (input r) p = some (actionTag a, p'))
    (obs : Installed.observe loans h (.poll a r) = some h') :
    Safe s slots loans p' h' := by
  obtain ⟨st,phys,off⟩ := safe.offered ok atPC seen
  rcases off with ⟨bad,_⟩ | ⟨b,t,same,valid,shape⟩
  · exact False.elim (Installed.distinct_tags .unit a bad.symm)
  cases Installed.action_eq name (Installed.named_valid phys.schema valid) same
  by_cases success : r.observation.control = .ok
  · simp [input,success] at shape
    rcases r with ⟨⟨n,c⟩,b⟩
    change c = _ at success
    subst c
    exact ⟨_,shape,phys.commit valid obs⟩
  · simp [input,success] at shape
    simp [Installed.observe,success] at obs
    subst h'
    exact ⟨_,shape,phys⟩

/-- Preservation at any cut, including an arbitrary number of back edges.
    Neither of the two executing machines carries a source plan. -/
theorem preservation (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h)
    (driver : Installed.drive (table g) slots i events = some j)
    (owner : Installed.replay loans h events = some h') :
    ∃ last, run (source s) p (polls events) = some (offers events,last) ∧
      fits g es j last = true ∧ Safe s slots loans last h' := by
  obtain ⟨names,steps⟩ := drive_iff.mp driver
  clear driver
  induction events generalizing p i h with
  | nil =>
    have eq : i = j := (Prod.mk.inj (Option.some.inj steps)).2
    cases eq
    cases Option.some.inj owner
    exact ⟨p,rfl,atPC,safe⟩
  | cons e rest ih =>
    obtain ⟨next,obs,tail⟩ := Option.bind_eq_some_iff.mp owner
    cases e with
    | host =>
      obtain ⟨st,shape,phys⟩ := safe
      exact ih atPC ⟨_,shape,phys.host obs⟩ tail names steps
    | poll a r =>
      obtain ⟨op,d,ops,ht,later,eq⟩ := Live.run_cons steps
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      obtain ⟨_,body,_,hs,machine,fit⟩ := step ok (input r) atPC
      cases Option.some.inj (machine.symm.trans ht)
      obtain ⟨name,more⟩ := Bool.and_eq_true _ _ |>.mp names
      obtain ⟨last,run',target',safe'⟩ :=
        ih fit (safe.advance ok atPC name hs obs) tail more later
      exact ⟨last,by simp [run,polls,offers,hs,run'],target',safe'⟩

/-- At a return no handle is held. Otherwise there is a single next
    action. A successful release requires exactly clearance of its loans. -/
theorem progress (ok : check s g es = true) (atPC : fits g es i p = true)
    (safe : Safe s slots loans p h) :
    Installed.Progress loans slots (table g) i h ⟨.unit,⟨[],none⟩⟩ := by
  obtain ⟨tag,last,dst,hs,ht,_⟩ := step ok ⟨false,false⟩ atPC
  obtain ⟨row,fetch,eq⟩ := Option.map_eq_some_iff.mp ht
  have value : row.offer = tag := (Prod.mk.inj eq).1
  obtain ⟨st,phys,off⟩ := safe.offered ok atPC hs
  refine ⟨row,fetch,?_⟩
  rcases off with ⟨rfl,empty⟩ | ⟨a,t,rfl,valid,_⟩
  · exact .inl ⟨.unit,value,rfl,phys.held.trans empty⟩
  have name := Installed.named_valid phys.schema valid
  refine .inr ⟨a,value.symm ▸ Installed.decode_action name,?_⟩
  intro b r
  rw [Installed.offered_iff fetch name value]
  exact and_congr_right fun same => same.symm ▸ phys.permitted valid r

def initial (s : Spec) : Host := ⟨s.owned,{}⟩

/-- A pending release must wait for exactly the live borrowers of its slot. -/
def blockers (slots : Slots) (loans : Lifetime.Loans) (h : Host) (tag : Nat) :
    List Lifetime.Key :=
  match Installed.decode slots tag with
  | some (.release r) => h.ledger.live.filter fun q => (loans q).contains r
  | _ => []

theorem clear_iff {r : Resource} (name : slots r.name = r.kind) :
    blockers slots loans h (actionTag (.release r)) = [] ↔ Lifetime.Clear loans h.ledger r := by
  have n : Installed.named slots (.release r) = true := by simp [Installed.named,name]
  simp [blockers,Installed.decode_action n,List.filter_eq_nil_iff,Lifetime.Clear]

theorem start (ok : check s g es = true) (schema : Installed.fits slots s.owned) :
    fits g es 0 (.again s.start) = true ∧ Safe s slots loans (.again s.start) (initial s) := by
  simp only [check, Bool.and_eq_true] at ok
  have unique := of_decide_eq_true ok.1.1.1.2
  have wf : s.owned.Nodup :=
    List.Pairwise.of_map Resource.name (fun _ _ ne eq => ne (congrArg _ eq)) unique
  exact ⟨ok.1.2,_,.turn .recur,Physical.start (s := ⟨s.owned,some .end⟩) wf schema⟩

/-- An accepted run has a source residual, the original ownership partition,
    and an exact next-action contract. It is safe to stop recording mid-turn. -/
def Result (s : Spec) (g : Branch.Code) (es : Entries) (slots : Slots)
    (loans : Lifetime.Loans) (events : List Event) (j : Nat) (h : Host) : Prop :=
  (∃ last, run (source s) (.again s.start) (polls events) = some (offers events,last) ∧
    fits g es j last = true ∧ Safe s slots loans last h) ∧
  Installed.Partition s.owned h ∧ Lifetime.Safe loans h.ledger ∧
  Lifetime.WellFormed h.ledger ∧
  (∀ k ∈ h.ledger.live, ∀ r ∈ loans k, r ∈ h.held) ∧
  Installed.Progress loans slots (table g) j h ⟨.unit,⟨[],none⟩⟩

theorem soundness (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (driver : Installed.drive (table g) slots 0 events = some j)
    (owner : Installed.replay loans (initial s) events = some h) :
    Result s g es slots loans events j h := by
  obtain ⟨entry,safe⟩ := start (loans := loans) ok schema
  obtain ⟨last,hs,fit,held⟩ := preservation ok entry safe driver owner
  obtain ⟨_,_,phys⟩ := id held
  exact ⟨⟨last,hs,fit,held⟩,phys.partition,phys.safe,phys.valid,
    by rw [phys.held]; exact phys.owned,progress ok fit held⟩

/-- At a release, the reported blockers characterize exactly which replies
    the two machines can take together. A retry needs no clearance. -/
theorem release_iff (res : Installed.Progress loans slots (table g) j h ⟨.unit,⟨[],none⟩⟩)
    {n : Nat} (offer : (table g)[j]?.map (·.offer) = some (9 + n))
    (r : Branch.Reply) :
    let e := Event.poll (.release ⟨slots n,n⟩) r
    ((Installed.next (table g) slots j e).isSome ∧ (Installed.observe loans h e).isSome) ↔
      (r.observation.control = .ok → blockers slots loans h (9 + n) = []) := by
  obtain ⟨row,get,step⟩ := res
  rw [get,Option.map_some,Option.some.injEq] at offer
  have tag : 9 + n = actionTag (.release ⟨slots n,n⟩) := rfl
  rcases step with ⟨v,ret,_⟩ | ⟨a,decode,ok⟩
  · exact False.elim (Installed.distinct_tags v _ (ret.symm.trans (offer.trans tag)))
  · have name : Installed.named slots (.release ⟨slots n,n⟩) = true := by simp [Installed.named]
    rw [offer,tag,Installed.decode_action name] at decode
    cases Option.some.inj decode
    dsimp only
    rw [ok, tag, clear_iff (r := ⟨slots n,n⟩) rfl]
    simp [Installed.Permitted]

private theorem completions {l l' : Lifetime.State} {ks : List Lifetime.Key}
    (run : Lifetime.Run loans l (ks.map fun k => .cqe k false) l') (rs : List Resource) :
    Installed.replay loans ⟨rs,l⟩ (ks.map fun k => .host (.cqe k false)) = some ⟨rs,l'⟩ := by
  induction ks generalizing l with
  | nil => cases run; rfl
  | cons k ks ih =>
    cases run with
    | cons step rest =>
      simp [Installed.replay,Installed.observe,Koto.Execution.HostAllowed,
        Lifetime.advance_iff.mpr step,ih rest]

open CapturedRelease in
/-- Keep the set of admissions fixed. Given any selection of independently
    deliverable terminal receipts, the role stays put while the owner drains
    them. The demand row exactly predicts whether release can then commit. -/
theorem Result.release_after (res : Result s g es slots loans events j h)
    (ok : check s g es = true) {n : Nat} (offer : (table g)[j]?.map (·.offer) = some (9 + n))
    (terminal : Terminal) (sent : List Nat) (r : Branch.Reply) :
    let keys := h.ledger.live.filter (ready terminal sent)
    let receipts := keys.map fun k => Event.host (.cqe k false)
    let after : Host := ⟨h.held,drain h.ledger keys⟩
    let e := Event.poll (.release ⟨slots n,n⟩) r
    Installed.drive (table g) slots j receipts = some j ∧
    Installed.replay loans h receipts = some after ∧
    (((Installed.next (table g) slots j e).isSome ∧ (Installed.observe loans after e).isSome) ↔
      (r.observation.control = .ok → allows (demand loans h.ledger.live ⟨slots n,n⟩ terminal) sent)) := by
  obtain ⟨⟨p,_,fit,safe⟩,_,_,wf,_⟩ := res
  obtain ⟨drained,clear⟩ := release_exact loans h.ledger ⟨slots n,n⟩ terminal sent wf.2.1
  have owner := completions drained h.held
  have fixed (ks : List Lifetime.Key) :
      Installed.drive (table g) slots j (ks.map fun k => .host (.cqe k false)) = some j := by
    induction ks with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine ⟨fixed _,owner,?_⟩
  obtain ⟨_,_,rel,valid⟩ := preservation ok fit safe (fixed _) owner
  refine (release_iff (progress ok rel valid) offer r).trans (imp_congr_right fun _ => ?_)
  exact (clear_iff (r := ⟨slots n,n⟩) rfl).trans clear

/-- Checked changes affect only the code and address. Even a refused
    recording stays refused. The same owner processes all host events. -/
theorem replacement (ok : check s g es = true) (atPC : fits g es i p = true)
    (script : List Live.Command) (same : Live.polls script = polls events) :
    ((∃ dst, Installed.drive (table g) slots i events = some dst) ∧
      Installed.replay loans h events = some h') ↔
    (named slots events = true ∧
      (∃ last, Live.drive (g,i) script = some (offers events,last)) ∧
      Installed.replay loans h events = some h') := by
  obtain ⟨ops,_,dst,_,fixed,_⟩ := simulation ok (polls events) atPC
  obtain ⟨last,live⟩ := Live.replay script (same.symm ▸ fixed :
    run (target g) i (Live.polls script) = some (ops,dst))
  simp only [drive_iff,fixed,live,Option.some.injEq,Prod.mk.injEq]
  simp [and_assoc]

end Koto.Role.Execution
