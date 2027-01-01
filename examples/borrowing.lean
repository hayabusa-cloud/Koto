import Proof.Audit

/-! Which caller handles must a replacement worker retain?
    For a trace, account for loans already live and requests admitted
    in the trace. For every possible future, it suffices to consider
    single admissions available at the cut. Local typing justifies
    every release. No search through control states is needed. -/
namespace Koto.Examples.Borrowing

open Kernel
open Sequence (Resource State)
open BranchExecution (Event)
open Installed (Host observe)

variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {ambient : W → Prop} {Z : Port V} {loans : Lifetime.Loans}
  {base extra : List Resource} {s : State} {ledger : Lifetime.State}
  {f : Focus V} {t : Clock W} {l : Label V W} {n : Node V W}

def need (loans : Lifetime.Loans) (base : List Resource) : Event → List Resource
  | .host (.admit k) => (loans k).filter fun r => decide (r ∉ base)
  | _ => []

def required (loans : Lifetime.Loans) (base : List Resource) (es : List Event) :=
  (es.flatMap (need loans base)).eraseDups

theorem required_iff :
    required loans base es ⊆ extra ↔
      ∀ k, Event.host (.admit k) ∈ es → ∀ r ∈ loans k, r ∉ base → r ∈ extra := by
  constructor
  · intro cover k admitted r borrowed foreign
    apply cover
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨_,admitted,List.mem_filter.mpr ⟨borrowed,decide_eq_true foreign⟩⟩)
  · intro cover r mem
    obtain ⟨e,seen,hit⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp mem)
    cases e with
    | poll => contradiction
    | host e =>
      cases e <;> try contradiction
      obtain ⟨borrowed,foreign⟩ := List.mem_filter.mp hit
      exact cover _ seen _ borrowed (of_decide_eq_true foreign)

theorem combined (left right : List Event) :
    required loans base (left ++ right) ⊆ extra ↔
      required loans base left ⊆ extra ∧ required loans base right ⊆ extra := by
  simp only [required,List.flatMap_append,List.subset_def,List.mem_eraseDups,
    List.mem_append,or_imp,forall_and]

def point (f : Focus V) (t : Clock W) (s : State) (d : Lifetime.State)
    (rs : List Resource) : Node V W := ⟨f,t,⟨s.owned ++ rs,d⟩⟩

/-- A successful admission still has to mention a presently held handle.
    A previously released local handle cannot turn into a caller loan. -/
private theorem admission (sub : s.owned ⊆ base) (apart : ∀ r ∈ base, r ∉ extra)
    (ok : ∀ r ∈ loans k, r ∈ s.owned ++ extra) (rs : List Resource) :
    (∀ r ∈ loans k, r ∈ s.owned ++ rs) ↔
      required loans base [.host (.admit k)] ⊆ rs := by
  rw [required_iff]
  constructor
  · intro h j seen r loan foreign
    simp at seen
    subst j
    exact (List.mem_append.mp (h r loan)).resolve_left (fun mem => foreign (sub mem))
  · intro cover r loan
    by_cases mem : r ∈ base
    · exact List.mem_append_left _ ((List.mem_append.mp (ok r loan)).resolve_right
        (apart r mem))
    · exact List.mem_append_right _ (cover _ (by simp) r loan mem)

private theorem host (sub : s.owned ⊆ base) (apart : ∀ r ∈ base, r ∉ extra)
    (seen : observe loans ⟨s.owned ++ extra,ledger⟩ (.host e) = some j) :
    ∃ d, j = ⟨s.owned ++ extra,d⟩ ∧ ∀ rs,
      observe loans ⟨s.owned ++ rs,ledger⟩ (.host e) =
        if required loans base [.host e] ⊆ rs then some ⟨s.owned ++ rs,d⟩ else none := by
  simp only [observe] at seen
  split at seen
  next ok =>
    obtain ⟨d,changed,rfl⟩ := Option.map_eq_some_iff.mp seen
    refine ⟨d,rfl,fun rs => ?_⟩
    simp only [observe,changed,Option.map_some]
    cases e with
    | admit k =>
      simp only [Execution.HostAllowed,admission (k := k) (loans := loans) sub apart ok rs]
    | release => contradiction
    | _ => simp [Execution.HostAllowed,required,need]
  next => contradiction

private theorem commit (valid : Sequence.Action.Valid a s u)
    (seen : observe loans ⟨s.owned ++ extra,ledger⟩ (.poll a ⟨⟨count,.ok⟩,bit⟩) = some j) :
    ∃ d, j = ⟨u.owned ++ extra,d⟩ ∧ ∀ rs,
      observe loans ⟨s.owned ++ rs,ledger⟩ (.poll a ⟨⟨count,.ok⟩,bit⟩) =
        some ⟨u.owned ++ rs,d⟩ := by
  have ok := seen
  simp only [observe,ite_true] at ok
  obtain ⟨d,paid,_⟩ := Option.map_eq_some_iff.mp ok
  have all (rs : List Resource) :=
    Installed.projects (BranchExecution.Step.commit (p := .pure .unit)
      (progress := count) (value := bit) (valid.frame rs) (Execution.retire_iff.mp paid))
  exact ⟨d,Option.some.inj (seen.symm.trans (all extra)),all⟩

/-- Invert each successful move using the local source contract. In
    particular, the validity of a release comes from the offered action,
    even if the host happens to hold more than the endpoint. -/
private theorem one (checked : Checked I P) (gate : g.Valid I ambient)
    (sub : s.owned ⊆ base) (apart : ∀ r ∈ base, r ∉ extra)
    (world : ambient t.world) (active : At I Z s f)
    (step : Move P g loans (point f t s ledger extra) l n) :
    ∃ next clock u d, n = point next clock u d extra ∧
      ambient clock.world ∧ u.owned ⊆ base ∧ At I Z u next ∧
      ∀ rs, advance P g loans (point f t s ledger rs) l =
        if required loans base l.events ⊆ rs then some (point next clock u d rs) else none := by
  unfold point at step
  cases step with
  | reduce h =>
    refine ⟨_,_,s,_,rfl,world,sub,preservation checked active h,fun rs => ?_⟩
    simp [Label.events,required]
    exact Move.advance (.reduce h)
  | save h =>
    refine ⟨_,_,s,_,rfl,world,sub,h.cut checked active,fun rs => ?_⟩
    simp [Label.events,required]
    exact Move.advance (.save h)
  | resume ext passed =>
    obtain ⟨arg,_,hole⟩ := active
    have updated := gate.extend _ _ world ext
    refine ⟨_,_,s,_,rfl,updated,sub,hole [] _ (.lit (gate.answer _ _ _ _ updated arg passed)),fun rs => ?_⟩
    simp [Label.events,required]
    exact Move.advance (.resume ext passed)
  | host obs =>
    obtain ⟨d,rfl,record⟩ := host sub apart obs
    refine ⟨_,_,s,d,rfl,world,sub,active,fun rs => ?_⟩
    simp only [point,advance,record,Label.events]
    split <;> rename_i test <;> simp [test]
  | poll offer obs =>
    rename_i r _
    rcases r with ⟨⟨progress,ctrl⟩,bit⟩
    by_cases ok : ctrl = .ok
    · subst ctrl
      obtain ⟨u,act,_⟩ := offer.cut active
      obtain ⟨d,rfl,record⟩ := commit act obs
      refine ⟨_,_,u,d,rfl,world,fun _ x => sub (act.no_mint x),
        offer.commit checked active (Sequence.Action.advance_iff.mpr act) bit,fun rs => ?_⟩
      simp [Label.events,required,need]
      exact Move.advance (.poll offer (record rs))
    · simp [observe,ok] at obs
      subst_vars
      refine ⟨_,_,s,_,rfl,world,sub,by simpa [deliver,ok] using active,fun rs => ?_⟩
      simp [Label.events,required,need]
      exact Move.advance (.poll offer (by simp [observe,ok]))

private theorem transfer (checked : Checked I P) (gate : g.Valid I ambient)
    (apart : ∀ r ∈ base, r ∉ extra)
    (sub : s.owned ⊆ base) (world : ambient t.world) (active : At I Z s f)
    (run : Run P g loans (point f t s ledger extra) ls n) :
    ∃ rest : Node V W, n = rest.frame extra ∧
      ∀ rs, execute P g loans (point f t s ledger rs) ls =
        if required loans base (ls.flatMap Label.events) ⊆ rs then some (rest.frame rs) else none := by
  induction ls generalizing f t s ledger with
  | nil =>
    cases run
    exact ⟨⟨f,t,⟨s.owned,ledger⟩⟩,rfl,by
      intro rs
      simp [execute,required]
      rfl⟩
  | cons l ls ih =>
    cases run with
    | cons step suffix =>
      obtain ⟨q,u,b,d,rfl,world',sub',active',head⟩ :=
        one checked gate sub apart world active step
      obtain ⟨rest,final,tail⟩ := ih sub' world' active' suffix
      refine ⟨rest,final,fun rs => ?_⟩
      rw [execute,head rs,List.flatMap_cons]
      by_cases covers : required loans base l.events ⊆ rs
      · simp [covers,combined,tail]
      · simp [covers,combined]

variable {slots : Installed.Slots} {ls : List (Label V W)}

private theorem extend (body : At I Z s f) (rs : List Resource) :
    At (I.frame rs) (Z.frame rs) (s.frame rs) f := by
  cases f with
  | active => exact Typed.frame body rs
  | parked =>
    obtain ⟨arg,row,hole⟩ := body
    exact ⟨arg,⟨_,row,rfl⟩,fun Γ x h => (hole Γ x h).frame rs⟩

private theorem asRun (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    (run : execute P g loans (point f t s ledger extra) ls = some n) :
    Run P g loans (point f t s ledger extra) ls n := by
  have valid : g.Valid (I.frame extra) ambient := ⟨gate.extend,gate.answer⟩
  have safe : Safe (I.frame extra) ambient slots loans initial (Z.frame extra)
      (point f t s ledger extra) :=
    ⟨world,s.frame extra,host,extend body extra⟩
  exact (execute_iff (checked.frame extra) valid safe).mp run

/-- The same control, clock and ledger suffice for every caller frame.
    This compares raw executions. At a cut, replacing caller holdings
    must also keep the starting loans covered, as checked by at_cut. -/
theorem replay (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    (run : execute P g loans (point f t s ledger extra) ls = some n) :
    ∃ rest : Node V W, n = rest.frame extra ∧
      ∀ rs, execute P g loans (point f t s ledger rs) ls =
        if required loans s.owned (ls.flatMap Label.events) ⊆ rs then some (rest.frame rs)
        else none := by
  have apart (r) (mem : r ∈ s.owned) (other : r ∈ extra) :=
    (List.nodup_append.mp host.wf).2.2 r mem r other rfl
  exact transfer checked gate apart (fun _ h => h) world body
    (asRun checked gate world body host run)

/-- The visible resources at restart are the local inventory and the
    retained part of the caller frame. Earlier releases stay retired. -/
def Covered (slots : Installed.Slots) (loans : Lifetime.Loans)
    (s : State) (ledger : Lifetime.State) (rs : List Resource) :=
  Physical slots loans (s.owned ++ rs ++ ledger.retired) (s.frame rs) ⟨s.owned ++ rs,ledger⟩

def outstanding (loans : Lifetime.Loans) (base : List Resource) (ledger : Lifetime.State) :=
  (ledger.live.flatMap loans).filter fun r => decide (r ∉ base)

def retain (loans : Lifetime.Loans) (base : List Resource)
    (ledger : Lifetime.State) (es : List Event) :=
  (outstanding loans base ledger ++ es.flatMap (need loans base)).eraseDups

theorem retain_iff :
    retain loans base ledger es ⊆ rs ↔
      outstanding loans base ledger ⊆ rs ∧ required loans base es ⊆ rs := by
  simp only [retain,required,List.subset_def,List.mem_eraseDups,List.mem_append,or_imp,forall_and]

private theorem covered_iff
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    (sub : rs ⊆ extra) (unique : rs.Nodup) :
    Covered slots loans s ledger rs ↔ outstanding loans s.owned ledger ⊆ rs := by
  constructor
  · intro smaller r member
    obtain ⟨loan,foreign⟩ := List.mem_filter.mp member
    obtain ⟨_,live,borrow⟩ := List.mem_flatMap.mp loan
    exact (List.mem_append.mp (smaller.owned _ live r borrow)).resolve_left
      (of_decide_eq_true foreign)
  · intro support
    have subset : s.owned ++ rs ⊆ s.owned ++ extra :=
      fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp_right (fun mem => sub mem))
    have wf := List.nodup_append.mp host.wf
    refine ⟨List.nodup_append.mpr ⟨wf.1,unique,fun r h x mem =>
      wf.2.2 r h x (sub mem)⟩,fun r h => host.schema r (subset h),rfl,?_,
      ⟨fun _ => List.mem_append,fun r h => host.partition.2 r (subset h)⟩,host.safe,host.valid⟩
    intro k live r loan
    by_cases mem : r ∈ s.owned
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (support (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨k,live,loan⟩,decide_eq_true mem⟩))

/-- For a checked execution with a fixed schedule, retain is the least
    caller inventory that can safely replay the suffix. Changing the
    worker cannot abandon a live loan, even when the next event settles it.
    A handle omitted from this lane stays with the caller. -/
theorem at_cut (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    (run : execute P g loans (point f t s ledger extra) ls = some n) :
    let keep := retain loans s.owned ledger (ls.flatMap Label.events)
    keep.Nodup ∧ keep ⊆ extra ∧
      ∃ rest : Node V W, n = rest.frame extra ∧
        ∀ rs, rs ⊆ extra → rs.Nodup → ∀ y,
          (Covered slots loans s ledger rs ∧
            execute P g loans (point f t s ledger rs) ls = some y) ↔
          keep ⊆ rs ∧ y = rest.frame rs := by
  obtain ⟨rest,final,all⟩ := replay checked gate world body host run
  have fresh := (List.nodup_append.mp host.wf).2.1
  have initialCover : Covered slots loans s ledger extra :=
    { host with partition := ⟨fun _ => List.mem_append,host.partition.2⟩ }
  refine ⟨Port.Cut.Handoff.distinct _,retain_iff.mpr
    ⟨(covered_iff host (fun _ h => h) fresh).mp initialCover,?_⟩,
    rest,final,fun rs sub unique y => ?_⟩
  · rw [all extra] at run
    split at run
    · assumption
    · contradiction
  · rw [covered_iff host sub unique,all rs,retain_iff]
    split <;> rename_i covers <;> simp [covers,eq_comm]

#koto_audit required_iff
#koto_audit combined
#koto_audit replay
#koto_audit retain_iff
#koto_audit at_cut

/-- No transition adds a handle, forgets a request key or restores
    a retired identity. -/
private theorem monotone (seen : observe loans h e = some j) :
    j.held ⊆ h.held ∧ h.ledger.issued ⊆ j.ledger.issued ∧
    h.ledger.retired ⊆ j.ledger.retired := by
  cases e with
  | host ev =>
    simp only [observe] at seen
    split at seen
    · obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp seen
      cases Lifetime.advance_iff.mp step <;> simp [Lifetime.State.complete]
    · contradiction
  | poll a r =>
    simp only [observe] at seen
    split at seen
    · obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp seen
      cases a with
      | release x =>
        cases Lifetime.advance_iff.mp (show Lifetime.advance loans _ (.release x) = _ from step)
        simp [List.erase_subset]
      | _ => simp [Execution.retire] at step; subst_vars; simp
    · cases seen; simp

private theorem enabled (h : Host) :
    (observe loans h (.host (.admit k))).isSome ↔
      (∀ r ∈ loans k, r ∈ h.held) ∧ k ∉ h.ledger.issued ∧
      ∀ r ∈ loans k, r ∉ h.ledger.retired := by
  simp [observe,Execution.HostAllowed,Lifetime.advance]
  split <;> rename_i held <;> simp [held]
  exact fun _ _ => held

/-- Every admission in an accepted trace was already possible at the
    start. The open host can submit a request even while control is parked. -/
theorem earlier (accepted : Installed.replay loans h es = some j)
    (seen : Event.host (.admit k) ∈ es) :
    (observe loans h (.host (.admit k))).isSome := by
  induction es generalizing h with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨u,step,later⟩ := Option.bind_eq_some_iff.mp accepted
    rcases List.mem_cons.mp seen with rfl | mem
    · exact Option.isSome_iff_exists.mpr ⟨_,step⟩
    obtain ⟨held,issued,retired⟩ := monotone step
    obtain ⟨has,fresh,free⟩ := (enabled u).mp (ih later mem)
    exact (enabled h).mpr ⟨fun r hr => held (has r hr),fun old => fresh (issued old),
      fun r hr used => free r hr (retired used)⟩

/-- An admission can be tested in isolation because it does not depend
    on the current instruction or on whether the worker has resumed. -/
private theorem single (rs : List Resource) :
    (execute P g loans (point f t s ledger rs) [.io (.host (.admit k))]).isSome =
      (observe loans ⟨s.owned ++ rs,ledger⟩ (.host (.admit k))).isSome := by
  simp [execute,advance,point]

/-- Both executions refuse the schedule, or yield the same residual
    with their respective caller handles still present. -/
def Preserves (P : Program V) (g : Gate V W) (slots : Installed.Slots)
    (loans : Lifetime.Loans) (f : Focus V) (t : Clock W) (s : State)
    (ledger : Lifetime.State) (extra rs : List Resource) :=
  Covered slots loans s ledger rs ∧
    ∀ ls, ∃ rest : Option (Node V W),
      execute P g loans (point f t s ledger extra) ls = rest.map (·.frame extra) ∧
      execute P g loans (point f t s ledger rs) ls = rest.map (·.frame rs)

/-- For an unknown future, test just the live loans and the admissions
    enabled now. Every finite schedule then agrees, including refusals.
    The quantifier ranges over keys, with no finite key space assumed. -/
theorem futures (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    (sub : rs ⊆ extra) (unique : rs.Nodup) :
    Preserves P g slots loans f t s ledger extra rs ↔
    outstanding loans s.owned ledger ⊆ rs ∧
      ∀ k, (observe loans ⟨s.owned ++ extra,ledger⟩ (.host (.admit k))).isSome →
        (observe loans ⟨s.owned ++ rs,ledger⟩ (.host (.admit k))).isSome := by
  constructor
  · rintro ⟨covered,all⟩
    refine ⟨(covered_iff host sub unique).mp covered,fun k => ?_⟩
    obtain ⟨rest,left,right⟩ := all [.io (.host (.admit k))]
    rw [← single (P := P) (g := g) (f := f) (t := t) extra,
      ← single (P := P) (g := g) (f := f) (t := t) rs,left,right]
    simp
  · rintro ⟨live,allows⟩
    have covered := (covered_iff host sub unique).mpr live
    refine ⟨covered,fun ls => ?_⟩
    cases big : execute P g loans (point f t s ledger extra) ls with
    | none =>
      cases small : execute P g loans (point f t s ledger rs) ls with
      | none => exact ⟨none,rfl,rfl⟩
      | some y =>
        obtain ⟨_,_,all⟩ := replay checked gate world body covered small
        rw [all rs] at small
        split at small
        next needs =>
          rw [all extra,ite_eq_left (List.Subset.trans needs sub)] at big
          contradiction
        next => contradiction
    | some n =>
      obtain ⟨rest,result,all⟩ := replay checked gate world body host big
      refine ⟨some rest,congrArg some result,?_⟩
      have record := (asRun checked gate world body host big).account.2.2
      rw [all rs,ite_eq_left]
      · rfl
      apply required_iff.mpr
      intro k seen r borrowed foreign
      have next := (enabled _).mp (allows k (earlier record seen))
      exact (List.mem_append.mp (next.1 r borrowed)).resolve_left foreign

/-- Choose at most one enabled witness per handle, even if the space
    of request keys is infinite. No search procedure is assumed. -/
private theorem witnesses (can : Lifetime.Key → Prop) (loans : Lifetime.Loans)
    (inventory : List Resource) :
    ∃ keys : List Lifetime.Key, keys.length ≤ inventory.length ∧
      (∀ k ∈ keys, can k) ∧ ∀ r ∈ inventory,
        (∃ k, can k ∧ r ∈ loans k) → ∃ k ∈ keys, r ∈ loans k := by
  induction inventory with
  | nil => exact ⟨[],by simp⟩
  | cons r rs ih =>
    obtain ⟨keys,bound,valid,cover⟩ := ih
    by_cases wanted : ∃ k, can k ∧ r ∈ loans k
    · obtain ⟨k,yes,hit⟩ := wanted
      refine ⟨k :: keys,Nat.succ_le_succ bound,by simpa [yes] using valid,?_⟩
      intro x mem required
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨k,by simp,hit⟩
      obtain ⟨j,seen,has⟩ := cover x later required
      exact ⟨j,List.mem_cons_of_mem _ seen,has⟩
    · refine ⟨keys,Nat.le_succ_of_le bound,valid,?_⟩
      intro x mem required
      rcases List.mem_cons.mp mem with rfl | later
      · contradiction
      exact cover x later required

def tests (keys : List Lifetime.Key) : List Event :=
  keys.map fun k => .host (.admit k)

private theorem sufficient (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    {keys : List Lifetime.Key}
    (valid : ∀ k ∈ keys, (observe loans ⟨s.owned ++ extra,ledger⟩ (.host (.admit k))).isSome)
    (hit : ∀ r ∈ extra,
      (∃ k, (observe loans ⟨s.owned ++ extra,ledger⟩ (.host (.admit k))).isSome ∧ r ∈ loans k) →
        ∃ k ∈ keys, r ∈ loans k) :
    let keep := retain loans s.owned ledger (tests keys)
    keep.Nodup ∧ keep ⊆ extra ∧
      ∀ rs, rs ⊆ extra → rs.Nodup →
        (Preserves P g slots loans f t s ledger extra rs ↔ keep ⊆ rs) := by
  let h : Host := ⟨s.owned ++ extra,ledger⟩
  have included (k) (ok : (observe loans h (.host (.admit k))).isSome)
      (r) (mem : r ∈ loans k) (foreign : r ∉ s.owned) : r ∈ extra :=
    (List.mem_append.mp (((enabled h).mp ok).1 r mem)).resolve_left foreign
  have exactTest (rs : List Resource) (sub : rs ⊆ extra) (unique : rs.Nodup) :
      Preserves P g slots loans f t s ledger extra rs ↔
      retain loans s.owned ledger (tests keys) ⊆ rs := by
    rw [futures checked gate world body host sub unique,retain_iff,required_iff]
    apply and_congr_right
    intro _
    constructor
    · intro allows k seen r mem foreign
      have member : k ∈ keys := by simpa [tests] using seen
      have allowed := (enabled _).mp (allows k (valid k member))
      exact (List.mem_append.mp (allowed.1 r mem)).resolve_left foreign
    · intro got k ok
      refine (enabled _).mpr ⟨?_,((enabled h).mp ok).2⟩
      intro r mem
      by_cases localHandle : r ∈ s.owned
      · exact List.mem_append_left _ localHandle
      obtain ⟨j,seen,loan⟩ := hit r (included k ok r mem localHandle) ⟨k,ok,mem⟩
      exact List.mem_append_right _ (got j (by simpa [tests] using seen) r loan localHandle)
  refine ⟨Port.Cut.Handoff.distinct _,?_,exactTest⟩
  have unique := (List.nodup_append.mp host.wf).2.1
  rw [← exactTest extra (fun _ x => x) unique,futures checked gate world body host
    (fun _ x => x) unique]
  exact ⟨(covered_iff host (fun _ x => x) unique).mp
    {host with partition := ⟨fun _ => List.mem_append,host.partition.2⟩},fun _ ok => ok⟩

/-- All candidate handoffs share one finite set of admission tests.
    Each is made from the same initial state, never in sequence.
    The least caller inventory follows by the same calculation as for
    an individual trace. -/
theorem basis (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩) :
    ∃ keys : List Lifetime.Key, keys.length ≤ extra.length ∧
      (∀ k ∈ keys, (observe loans ⟨s.owned ++ extra,ledger⟩ (.host (.admit k))).isSome) ∧
      let keep := retain loans s.owned ledger (tests keys)
      keep.Nodup ∧ keep ⊆ extra ∧
        ∀ rs, rs ⊆ extra → rs.Nodup →
          (Preserves P g slots loans f t s ledger extra rs ↔ keep ⊆ rs) := by
  let h : Host := ⟨s.owned ++ extra,ledger⟩
  obtain ⟨keys,bound,valid,hit⟩ := witnesses
    (fun k => (observe loans h (.host (.admit k))).isSome) loans extra
  exact ⟨keys,bound,valid,sufficient checked gate world body host valid hit⟩

open Lifetime (Key)

def neighbors (k : Key) : List Key :=
  [⟨k.token + 1,k.generation⟩,⟨k.token,k.generation + 1⟩]

/-- A policy can change at a start. Elsewhere a nonempty loan on held
    resources must agree with a neighbor one step closer to (0,0). -/
def Starts (loans : Lifetime.Loans) (held : List Resource) (roots : List Key) : Prop :=
  ∀ k, loans k ⊆ held → loans k ≠ [] →
    k ∈ roots ∨ ∃ p, k ∈ neighbors p ∧ loans p = loans k

def search (roots issued : List Key) := roots ++ issued.flatMap neighbors

theorem search_size (roots issued : List Key) :
    (search roots issued).length = roots.length + 2 * issued.length := by
  unfold search
  induction issued with
  | nil => simp
  | cons k ks ih =>
    simp only [List.length_append, List.flatMap_cons, List.length_cons,
      neighbors, List.length_nil] at *
    omega

/-- A fresh key has a fresh representative with exactly the same loans.
    Descent stops at the first issued predecessor, even if a whole prefix
    of the generations of this token has already been used. -/
theorem representative {roots : List Key} (policy : Starts loans base roots)
    (issued : List Key) (k : Key) (fresh : k ∉ issued)
    (held : loans k ⊆ base) (nonempty : loans k ≠ []) :
    ∃ j ∈ search roots issued, j ∉ issued ∧ loans j = loans k := by
  rcases policy k held nonempty with atRoot | ⟨p,step,eq⟩
  · exact ⟨k,List.mem_append_left _ atRoot,fresh,rfl⟩
  by_cases used : p ∈ issued
  · exact ⟨k,List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,used,step⟩),fresh,rfl⟩
  obtain ⟨j,mem,unused,same⟩ := representative policy issued p used
    (eq.symm ▸ held) (eq.symm ▸ nonempty)
  exact ⟨j,mem,unused,same.trans eq⟩
termination_by k.token + k.generation
decreasing_by
  simp only [neighbors,List.mem_cons,List.not_mem_nil,or_false] at step
  rcases step with rfl | rfl <;> simp <;> omega

/-- Probe the original host independently at each candidate. Several
    caller handles can select the same request. -/
def select (loans : Lifetime.Loans) (h : Host) (roots : List Key)
    (caller : List Resource) : List Key :=
  let ready := (search roots h.ledger.issued).filter fun k =>
    (observe loans h (.host (.admit k))).isSome
  (caller.filterMap fun r => ready.find? fun k => decide (r ∈ loans k)).eraseDups

theorem computed_basis (checked : Checked I P) (gate : g.Valid I ambient)
    (world : ambient t.world) (body : At I Z s f)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    {roots : List Key} (policy : Starts loans (s.owned ++ extra) roots) :
    let keys := select loans ⟨s.owned ++ extra,ledger⟩ roots extra
    keys.length ≤ extra.length ∧
      (∀ k ∈ keys, (observe loans ⟨s.owned ++ extra,ledger⟩ (.host (.admit k))).isSome) ∧
      let keep := retain loans s.owned ledger (tests keys)
      keep.Nodup ∧ keep ⊆ extra ∧
        ∀ rs, rs ⊆ extra → rs.Nodup →
          (Preserves P g slots loans f t s ledger extra rs ↔ keep ⊆ rs) := by
  let h : Host := ⟨s.owned ++ extra,ledger⟩
  let ready := (search roots ledger.issued).filter fun k =>
    (observe loans h (.host (.admit k))).isSome
  let pick := fun r : Resource => ready.find? fun k => decide (r ∈ loans k)
  have valid : ∀ k ∈ (extra.filterMap pick).eraseDups,
      (observe loans h (.host (.admit k))).isSome := by
    intro k mem
    obtain ⟨r,_,found⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
    exact (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
  have bound := (Port.Cut.Handoff.distinct (extra.filterMap pick)).length_le_of_subset
    (l₂ := extra.filterMap pick) (fun _ mem => List.mem_eraseDups.mp mem)
  refine ⟨Nat.le_trans bound (List.length_filterMap_le _ _),valid,
    sufficient checked gate world body host valid ?_⟩
  rintro r mem ⟨k,can,borrowed⟩
  obtain ⟨held,fresh,free⟩ := (enabled h).mp can
  obtain ⟨j,seen,unused,same⟩ := representative policy _ k fresh
    (fun _ hit => held _ hit) (List.ne_nil_of_mem borrowed)
  have yes : j ∈ ready := List.mem_filter.mpr ⟨seen,(enabled h).mpr
    ⟨by rw [same]; exact held,unused,by rw [same]; exact free⟩⟩
  cases found : pick r with
  | none =>
    exact absurd (decide_eq_true (same.symm ▸ borrowed : r ∈ loans j))
      (List.find?_eq_none.mp found j yes)
  | some q =>
    exact ⟨q,List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨r,mem,found⟩),
      of_decide_eq_true (List.find?_some (p := fun k => decide (r ∈ loans k)) found)⟩

/-- A table of exceptions to a common loan has a finite set of starts
    even when the default itself borrows a caller handle. -/
def tableStarts (exceptions : List Key) : List Key :=
  ⟨0,0⟩ :: search exceptions exceptions

theorem table (entries : List Key) (fallback : List Resource)
    (lookup : ∀ k, k ∉ entries → loans k = fallback) :
    Starts loans base (tableStarts entries) := by
  intro k _ _
  by_cases root : k ∈ tableStarts entries
  · exact .inl root
  have ordinary : k ∉ entries :=
    fun mem => root (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
  have back : ∃ p, k ∈ neighbors p := by
    rcases k with ⟨_ | t, g⟩
    · cases g with
      | zero => exact absurd (List.mem_cons_self ..) root
      | succ g => exact ⟨⟨0,g⟩,by simp [neighbors]⟩
    · exact ⟨⟨t,g⟩,by simp [neighbors]⟩
  obtain ⟨p,step⟩ := back
  have prev : p ∉ entries := fun mem => root (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,mem,step⟩)))
  exact .inr ⟨p,step,(lookup p prev).trans (lookup k ordinary).symm⟩

#koto_audit search_size
#koto_audit representative
#koto_audit computed_basis
#koto_audit table

/-- On a schedule already taken, the host projection determines all
    changes due to a different initial inventory or ledger, including
    refusal. The control path and the resumption clock need no new checks. -/
theorem projection (run : Run P g loans m ls n) (h : Host) :
    execute P g loans {m with host := h} ls =
      (Installed.replay loans h (ls.flatMap Label.events)).map fun j => {n with host := j} := by
  induction run generalizing h with
  | nil => rfl
  | @cons m l u ls n step _ ih =>
    rw [execute,List.flatMap_cons]
    cases step with
    | reduce s | save s =>
      simpa [Label.events,advance,s.inspect] using ih h
    | resume ext pass =>
      simpa [Label.events,advance,guard,ext,pass] using ih h
    | @host _ ev _ _ _ _ =>
      cases obs : observe loans h (.host ev) with
      | none => simp [Label.events,Installed.replay,advance,obs]
      | some j => simpa [Label.events,Installed.replay,advance,obs] using ih j
    | @poll _ a _ _ r _ _ offer _ =>
      cases obs : observe loans h (.poll a r) with
      | none => simp [Label.events,Installed.replay,advance,offer.inspect,guard,obs]
      | some j => simpa [Label.events,Installed.replay,advance,offer.inspect,guard,obs] using ih j

/-! The installed language uses the identity encoding on endpoint
    values. Its expanded terms have no calls or handler invocations. -/
namespace Embedding
open Sequence (Value)

def clock : Clock Nat := ⟨0,0,1⟩
def allow : Gate Value Nat := ⟨fun _ _ => true,fun _ _ _ _ => true⟩
def program : Program Value where
  code := fun _ => .ret (.var 0)
  handler := fun _ => ⟨.ret (.var 0),fun _ => none⟩
  pureValue := fun _ => .unit
  reply := fun a b => match a with
    | .recv .bool => .bool b
    | _ => .unit

def answer : SortOf Value := fun _ => True
def done : State := ⟨[],none⟩
def output : Port Value := ⟨fun _ _ => True,answer,done⟩
def contract : Interface Value where
  input := fun _ => answer
  answer := fun _ => answer
  fn := fun _ => ⟨answer,done,output.effects,answer,done⟩
  region := fun _ => ⟨output,output⟩
  eval := fun _ => answer
  reply := fun _ => answer

theorem checked : Checked contract program where
  code := fun _ => .ret (.var rfl)
  handler := fun _ => {
    returns := .ret (.var rfl)
    forward := fun _ _ h _ => h
    cuts := by intros; contradiction }
  pureValue := fun _ _ _ _ => trivial
  reply := fun _ _ => trivial

def codec : Codec Value := ⟨id,fun _ _ eq => eq,fun v => v == .bool true⟩
theorem agrees : codec.agrees program := by intro b; cases b <;> rfl
theorem valid : allow.Valid contract (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩

end Embedding
open Embedding

/-- Replacement may reorder the rows. Each matching layout still needs
    exactly the same caller handles for this history and reads one row
    per poll. Host events consume no table reads. -/
theorem installed
    (ready : Installed.Ready slots code pc ⟨⟨b,s⟩,ledger⟩ out)
    (host : Physical slots loans initial (s.frame extra) ⟨s.owned ++ extra,ledger⟩)
    (drive : Installed.drive (EndpointTarget.table code) slots pc es = some dst)
    (trace : Installed.replay loans ⟨s.owned ++ extra,ledger⟩ es = some j)
    (fresh : Branch.Represents other startPC b) :
    ∃ last rest, Installed.drive (EndpointTarget.table other) slots startPC es = some last ∧
      Installed.dispatch (EndpointTarget.table other) startPC (es.flatMap Event.replies) =
        some (last,(es.flatMap Event.replies).length) ∧
      j = Installed.Host.frame extra rest ∧
      ∀ rs, rs ⊆ extra → rs.Nodup → ∀ y,
        (Covered slots loans s ledger rs ∧
          Installed.replay loans ⟨s.owned ++ rs,ledger⟩ es = some y) ↔
        retain loans s.owned ledger es ⊆ rs ∧ y = rest.frame rs := by
  have big := ready.frame host.wf (fun r mem => host.schema r (List.mem_append_right _ mem))
  obtain ⟨u,history,_,finish⟩ := Installed.reconstruct big drive trace
  obtain ⟨_,last,accepted,_⟩ := Installed.project (code := other) (pc := startPC) (out := out.frame extra)
    ⟨big.1,big.2.1,fresh⟩ history
  obtain ⟨labels,control,events,_⟩ :=
    reflect_trace (t := clock) (g := allow) agrees history
  have typed : At contract (codec.port output.effects out) s (.active (expand codec b)) :=
    expand_iff.mpr (Branch.check_iff.mp ready.1).2
  have apart (r) (mem : r ∈ s.owned) (other : r ∈ extra) :=
    (List.nodup_append.mp host.wf).2.2 r mem r other rfl
  obtain ⟨rest,equal,all⟩ := transfer (ledger := ledger) checked valid apart
    (fun _ h => h) trivial typed control
  refine ⟨last,rest.host,accepted,Installed.erase_guards accepted,
    finish.symm.trans (congrArg Node.host equal),fun rs sub unique y => ?_⟩
  have projected := projection control ⟨s.owned ++ rs,ledger⟩
  rw [events] at projected
  have replayed := congrArg (Option.map Node.host) (projected.symm.trans (all rs))
  rw [events] at replayed
  rw [covered_iff host sub unique,retain_iff]
  split at replayed <;> rename_i covers <;>
    simp [Option.map_map,Function.comp_def,Node.frame] at replayed <;>
    simp [covers,replayed,eq_comm]

#koto_audit earlier
#koto_audit futures
#koto_audit basis
#koto_audit projection
#koto_audit installed

/-! A request naming a single descriptor cannot test for any other
    descriptor. This family needs one admission per caller handle. -/
namespace Singleton
def fd (i : Nat) : Resource := ⟨.fd,i⟩
def inventory (n : Nat) := (List.range n).map fd
def singleLoan : Lifetime.Loans := fun k => [fd k.token]
def kinds : Installed.Slots := fun _ => .fd
def idle : Focus Sequence.Value := .active (.ret (.lit .unit))

theorem sharp (n : Nat) (keys : List Lifetime.Key)
    (available : ∀ k ∈ keys, (observe singleLoan ⟨inventory n,{}⟩ (.host (.admit k))).isSome)
    (sufficient : ∀ rs, rs ⊆ inventory n → rs.Nodup →
      retain singleLoan [] {} (tests keys) ⊆ rs →
      Preserves program allow kinds singleLoan idle clock done {} (inventory n) rs) :
    n ≤ keys.length := by
  have unique : (inventory n).Nodup :=
    List.nodup_range.map (f := fd) (fun _ _ ne eq => ne (congrArg Sequence.Resource.name eq))
  have body : At contract output done idle := Typed.ret (.lit trivial)
  have start := Physical.start (loans := singleLoan) (s := done.frame (inventory n))
    (slots := kinds) unique (by simp [Installed.fits,done,Sequence.State.frame,inventory,fd,kinds])
  let rs := (inventory n).filter fun r => decide (r.name ∈ keys.map Lifetime.Key.token)
  have sub : rs ⊆ inventory n := fun _ h => (List.mem_filter.mp h).1
  have cover := sufficient rs sub (unique.filter _) (by
    refine retain_iff.mpr ⟨by simp [outstanding],required_iff.mpr ?_⟩
    intro k seen r mem _
    have member : k ∈ keys := by simpa [tests] using seen
    have held := ((enabled _).mp (available k member)).1 r mem
    obtain rfl := List.mem_singleton.mp mem
    exact List.mem_filter.mpr ⟨held,decide_eq_true (List.mem_map_of_mem member)⟩)
  have all := ((futures checked valid trivial body start sub (unique.filter _)).mp cover).2
  have lower : List.range n ⊆ keys.map Lifetime.Key.token := by
    intro i mem
    have admitted := all ⟨i,0⟩ (by simpa [enabled,singleLoan,done,inventory,fd] using mem)
    simp [enabled,singleLoan,done] at admitted
    exact of_decide_eq_true (List.mem_filter.mp admitted).2
  simpa using List.nodup_range.length_le_of_subset lower

/-- The search attains the lower bound for every inventory size. Each
    descriptor's token can be requested at any generation. -/
theorem tight (n : Nat) :
    let roots := (List.range n).map fun i => Lifetime.Key.mk i 0
    (select singleLoan ⟨inventory n,{}⟩ roots (inventory n)).length = n := by
  let roots := (List.range n).map fun i => Lifetime.Key.mk i 0
  have policy : Starts singleLoan (inventory n) roots := by
    rintro ⟨i, _ | g⟩ held _
    · have mem : fd i ∈ inventory n := held (by simp [singleLoan])
      obtain ⟨j,h,eq⟩ := List.mem_map.mp mem
      have same : j = i := congrArg Resource.name eq
      subst j
      exact .inl (List.mem_map_of_mem h)
    · exact .inr ⟨⟨i,g⟩,by simp [neighbors],rfl⟩
  have body : At contract output done idle := Typed.ret (.lit trivial)
  have start := Physical.start (loans := singleLoan) (s := done.frame (inventory n))
    (slots := kinds) (List.nodup_range.map (f := fd)
      (fun _ _ ne eq => ne (congrArg Resource.name eq)))
    (by simp [Installed.fits,done,Sequence.State.frame,inventory,fd,kinds])
  obtain ⟨upper,validKeys,_,_,all⟩ := computed_basis checked valid trivial body start policy
  refine Nat.le_antisymm ?_ (sharp n _ validKeys (fun rs sub unique => (all rs sub unique).mpr))
  simpa only [done,List.nil_append,roots,inventory,List.length_map,List.length_range] using upper

/-- One caller descriptor, available exactly on the keys satisfying p. -/
def lend (p : Key → Bool) : Lifetime.Loans := fun k => if p k then [fd 0] else []

def canDrop (loans : Lifetime.Loans) : Prop :=
  Preserves program allow kinds loans idle clock done {} [fd 0] []

/-- Deciding whether to leave the descriptor behind already tests
    an arbitrary predicate on every request key. -/
theorem drop_iff (p : Key → Bool) : canDrop (lend p) ↔ ∀ k, p k = false := by
  have body : At contract output done idle := Typed.ret (.lit trivial)
  have start := Physical.start (loans := lend p) (s := done.frame [fd 0])
    (slots := kinds) (by simp [done,Sequence.State.frame,Sequence.State.WF])
    (by simp [Installed.fits,done,Sequence.State.frame,fd,kinds])
  unfold canDrop
  rw [futures checked valid trivial body start (by simp) (by simp)]
  simp only [outstanding,List.flatMap_nil,List.filter_nil,List.nil_subset,true_and]
  apply forall_congr'
  intro k
  cases hit : p k <;> simp [enabled,done,lend,hit]

/-- Even if a finite list of starts exists, finitely many answers
    cannot certify that all loans are empty. The second policy agrees on every
    queried key and needs the descriptor for one other admission. -/
theorem unseen (queries : List Key) :
    let empty := lend (fun _ => false)
    Starts empty [fd 0] [] ∧ canDrop empty ∧
      ∃ k ∉ queries, let one := lend (fun j => decide (j = k))
        Starts one [fd 0] [k] ∧ (∀ j ∈ queries, one j = empty j) ∧ ¬canDrop one := by
  let m := (queries.map Key.token).max?.getD 0
  let k : Key := ⟨m + 1,0⟩
  have fresh : k ∉ queries := fun mem => Nat.not_succ_le_self m
    (List.le_max?_getD_of_mem (List.mem_map_of_mem (f := Key.token) mem))
  refine ⟨by simp [Starts,lend],(drop_iff _).mpr (by simp),k,fresh,?_,?_,?_⟩
  · intro j _ ne
    exact .inl (by simpa [lend] using ne)
  · intro j mem
    have diff : j ≠ k := fun eq => fresh (eq ▸ mem)
    simp [lend,diff]
  · intro dropped
    simpa using (drop_iff _).mp dropped k

#koto_audit sharp
#koto_audit tight
#koto_audit drop_iff
#koto_audit unseen
end Singleton

namespace Reuse
open Koto.Examples.Borrowing.Singleton (fd)

/-- Token zero can borrow the first descriptor at any generation.
    Other tokens can borrow the second at generation zero only. -/
def loan (k : Key) : List Resource :=
  if k.token = 0 then [fd 0] else if k.generation = 0 then [fd 1] else []

def roots : List Key := [⟨0,0⟩,⟨1,0⟩]

theorem starts : Starts loan base roots := by
  rintro ⟨_ | t, _ | u⟩ _ nonempty
  · exact .inl (by decide)
  · exact .inr ⟨⟨0,u⟩,by simp [neighbors],rfl⟩
  · cases t with
    | zero => exact .inl (by decide)
    | succ t => exact .inr ⟨⟨t+1,0⟩,by simp [neighbors],rfl⟩
  · simp [loan] at nonempty

/-- Both starts were issued and neither is live. Checking just the starts
    would drop both handles. The third descriptor can stay with the caller. -/
theorem after_issue :
    let caller := [fd 0,fd 1,fd 2]
    let ledger : Lifetime.State := { issued := roots }
    let keys := select loan ⟨caller,ledger⟩ roots caller
    keys = [⟨0,1⟩,⟨2,0⟩] ∧ retain loan [] ledger (tests keys) = [fd 0,fd 1] :=
  ⟨rfl,rfl⟩

#koto_audit starts
#koto_audit after_issue
end Reuse

/-! A parked release straddles two uses of one request token. Each
    generation borrows the local buffer and a different descriptor. -/
namespace Example
open Sequence (Value)

open StagedExecution.Example (buf)
def old : Lifetime.Key := ⟨17,0⟩
def next : Lifetime.Key := ⟨17,1⟩
def first : Resource := ⟨.fd,1⟩
def second : Resource := ⟨.fd,2⟩
def spare : Resource := ⟨.fd,3⟩
def caller := [first,second,spare]
def kinds : Installed.Slots := fun n => if n = 0 then .buffer else .fd
def other : Lifetime.Key := ⟨18,0⟩
def borrow : Lifetime.Loans := fun k =>
  if k = other then [spare] else [buf,if k = old then first else second]

theorem policy : Starts borrow base (tableStarts [old,other]) := by
  apply table _ [buf,second]
  intro k h
  simp at h
  simp [borrow,h.1,h.2]

def live : Lifetime.State := {issued := [old],live := [old]}
def here : State := ⟨[buf],none⟩
def parked : Focus Value := .parked .ask .unit [.bind (.action (.release buf))]
def suffix : List (Label Value Nat) := [
  .io (.host (.cqe old false)),.io (.host (.admit next)),.resume 0 0 .unit,.silent,
  .io (.poll (.release buf) ⟨⟨0,.wouldBlock⟩,false⟩),.io (.host (.cqe next false)),
  .io (.poll (.release buf) ⟨⟨0,.ok⟩,false⟩)]

def run (rs : List Resource) :=
  execute program allow borrow (point parked clock here live rs) suffix

/-- The first completion removes the evidence of an uncovered loan.
    In contrast, the second admission checks its descriptor immediately. -/
theorem missing :
    required borrow here.owned (suffix.flatMap Label.events) = [second] ∧
    retain borrow here.owned live (suffix.flatMap Label.events) = [first,second] ∧
    (run [second]).isSome ∧ ¬ Covered kinds borrow here live [second] ∧
    run [first] = none := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro ok
  exact (by decide : first ∉ [buf,second]) (ok.owned old (by decide) first (by decide))

def finish (rs : List Resource) : Node Value Nat :=
  ⟨.active (.ret (.lit .unit)),⟨0,1,0⟩,⟨rs,{issued := [next,old],retired := [buf]}⟩⟩

theorem minimum (rs : List Resource) (sub : rs ⊆ caller) (unique : rs.Nodup) :
    (Covered kinds borrow here live rs ∧ run rs = some (finish rs)) ↔
      first ∈ rs ∧ second ∈ rs := by
  have body : At contract output here parked :=
    ⟨trivial,trivial,fun _ _ h => .bind (.ret h) (.action (.release (by simp)))⟩
  have start := Physical.start (loans := borrow) (s := here.frame caller)
    (slots := kinds) (by unfold Sequence.State.WF; decide) (by
      simp [Installed.fits,here,Sequence.State.frame,caller,buf,first,second,spare,kinds])
  have physical := start.host (e := .admit old) (j := ⟨here.owned ++ caller,live⟩) rfl
  have full : run caller = some (finish caller) := rfl
  obtain ⟨_,_,rest,eq,all⟩ := at_cut checked valid trivial body physical full
  have result : finish rs = rest.frame rs := by
    rcases rest with ⟨f,t,⟨held,d⟩⟩
    simp [finish,Node.frame,Installed.Host.frame] at eq ⊢
    exact eq
  rw [run,all rs sub unique,missing.2.1]
  simp [result,List.subset_def]

/-- The absent third descriptor is unnecessary for this replay, but
    a different request can borrow it before the first completion. -/
theorem recording_only :
    (Covered kinds borrow here live [first,second] ∧
      run [first,second] = some (finish [first,second])) ∧
    ¬ Preserves program allow kinds borrow parked clock here live caller [first,second] := by
  refine ⟨(minimum _ (by decide) (by decide)).mpr (by decide),?_⟩
  rintro ⟨_,all⟩
  obtain ⟨rest,full,small⟩ := all [.io (.host (.admit other))]
  cases rest with
  | none => contradiction
  | some => contradiction

#koto_audit missing
#koto_audit policy
#koto_audit recording_only
#koto_audit minimum

end Example
end Koto.Examples.Borrowing
