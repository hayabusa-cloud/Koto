import Proof.PortProgress
import Proof.PortSettlement

/-! An aligned cut fixes more than the types of the remaining replies.
    Project the committed prefix out of the owner's log and complete each
    role with exactly the ranks and result from the same link witness. -/
namespace Koto.Port.Cut

open Progress (ReplyAt Safe Returned terminals)

/-- A direct machine also owes the sender's calculation. A receive-only
    check on the projected register file would lose this obligation. -/
private def Follows (m : Direct) (x : Nat) : List (Option Nat) → Prop
  | [] => ∃ n w, m.rest = [.ret n w] ∧ w.eval m.data = x
  | v :: vs => ∃ a tail u, m.rest = a :: tail ∧ ReplyAt m.data a v ∧
      invoke m (true,v) = some u ∧ Follows u x vs

private def polls (worker : Nat) (vs : List (Option Nat)) :=
  vs.map fun v => Event.poll worker true v

private theorem witness {ps bs vs i p x} (valid : Interface.valid p)
    (atPort : ps[i]? = some p) (out : outcome ps bs vs i = some x)
    (ts : List (Nat × Nat)) (sizes : bs.length = ts.length) :
    Follows (erase (start p)) x ((expected bs vs ts i).map Prod.snd) := by
  have ok := Progress.preservation valid (Native.Frames.completes atPort out)
    (l := noLoans) (es := []) (d := start p) rfl
  unfold outcome at out
  simp only [bind,Option.bind_eq_some_iff,atPort,Option.some.injEq] at out
  obtain ⟨_,len,_,rfl,c,h,last⟩ := out
  have ev : polls 0 ((expected bs vs ts i).map Prod.snd) =
      (bs.zip vs).filterMap fun (b,v) => do
        let a ← b.atRole i
        guard (calls a = 1)
        return Event.poll 0 true v := by
    have eq : bs.length = vs.length := by
      by_cases e : bs.length = vs.length
      · exact e
      simp [guard,e,failure] at len
    clear h last len
    induction bs generalizing ts vs with
    | nil => simp [polls,expected]
    | cons b bs ih =>
      cases ts <;> cases vs <;> simp at sizes eq
      specialize ih _ sizes eq
      cases op : b.atRole i with
      | none => simpa [polls,expected,op] using ih
      | some a =>
        by_cases call : calls a = 1 <;>
          simpa [polls,expected,op,guard,call,failure] using ih
  simp only [bind] at ev
  rw [← ev] at h
  change run noLoans _ _ = _ at h
  split at last <;> try contradiction
  rename_i n w rest
  simp only [Option.bind_eq_some_iff, pure, Pure.pure, Option.some.injEq] at last
  obtain ⟨_,_,_,_,eq⟩ := last
  generalize (expected bs vs ts i).map Prod.snd = word at h ⊢
  generalize start p = z at ok h ⊢
  induction word generalizing z with
  | nil =>
    cases h
    exact ⟨n,w,rest,eq⟩
  | cons v vs ih =>
    obtain ⟨m,a,b⟩ := Option.bind_eq_some_iff.mp h
    have first : run noLoans z [.poll 0 true v] = some m := by rw [run,a]; rfl
    have all := (Progress.history first).2 ok
    simp [advance] at a
    cases head : z.rest with
    | nil => simp [poll,head] at a
    | cons op ops =>
      exact ⟨op,ops,_,head,((Progress.progress ok head v).mp ⟨_,a.2⟩).1,
        erase_poll a.2,ih m all b⟩

private theorem resumeAfter {l c log d} (h : run l c log = some d) {x vs}
    (f : Follows (erase c) x (log.filterMap success ++ vs)) :
    Follows (erase d) x vs := by
  induction log generalizing c with
  | nil => cases h; exact f
  | cons e log ih =>
    obtain ⟨m,a,b⟩ := Option.bind_eq_some_iff.mp h
    apply ih b
    have er := erase_step a
    cases e with
    | poll w yes v =>
      cases yes
      · rw [pending l c w v m a]
        exact f
      simp only [List.filterMap_cons,success,List.cons_append,Follows] at f
      obtain ⟨_,_,_,_,_,inv,tail⟩ := f
      simp [attempts,execute,inv] at er
      rw [← er]
      exact tail
    | host | move =>
      simp [attempts,execute] at er
      rw [← er]
      exact f

private theorem replay {l c x vs} (ok : Safe l c) (idle : c.ledger.live = [])
    (f : Follows (erase c) x vs) :
    ∃ d, run l c (polls c.worker vs) = some d ∧ Returned d ∧
      d.ledger.issued = c.ledger.issued ∧ vs.length + 1 = c.rest.length ∧
      vs.length = remaining (erase c) ∧ ∃ n w, d.rest = [.ret n w] ∧ w.eval d.data = x := by
  induction vs generalizing c with
  | nil =>
    obtain ⟨n,w,last,eq⟩ := f
    change c.rest = _ at last
    obtain ⟨_,empty,small⟩ := Progress.result ok last
    exact ⟨c,rfl,⟨idle,empty,n,w,last,small⟩,rfl,by simp [last],
      by simp [remaining,erase,last,calls],n,w,last,eq⟩
  | cons v vs ih =>
    obtain ⟨a,tail,u,head,rank,inv,more⟩ := f
    change c.rest = _ at head
    obtain ⟨m,h⟩ := (Progress.progress ok head v).mpr
      ⟨rank,by cases a <;> simp [Progress.Available,Lifetime.Clear,idle]⟩
    have first : advance l c (.poll c.worker true v) = some m := by simpa [advance] using h
    have path : run l c [.poll c.worker true v] = some m := by rw [run,first]; rfl
    have move := erase_poll h
    rw [move] at inv
    cases inv
    obtain ⟨rest,live,issue,worker⟩ := Progress.consumed head h
    obtain ⟨d,r,ret,same,len,cost,answer⟩ :=
      ih ((Progress.history path).2 ok) (live.trans idle) more
    rw [worker] at r
    refine ⟨d,?_,ret,same.trans issue,?_,?_,answer⟩
    · rw [polls,List.map_cons,run,first]; exact r
    · simp [rest] at len
      simp [head,len]
    · simp [invoke_cost move,cost]

/-- One host position per scheduled occurrence, even for roles that have
    already returned and exchanges that have only committed at the sender. -/
private theorem span {bs : List Beat} {vs : List (Option Nat)} {ts : List (Nat × Nat)} {n}
    (valid : bs.all (Beat.valid n)) (vals : bs.length = vs.length) (ids : bs.length = ts.length)
    (x : Lifetime.Causal.Counts Nat) (k : Nat) :
    (layout x bs).limit k = x k + (expected bs vs ts k).length := by
  induction bs generalizing vs ts x with
  | nil => simp [layout,expected]
  | cons b bs ih =>
    cases vs <;> cases ts <;> simp at vals ids
    simp only [List.all_cons,Bool.and_eq_true] at valid
    have step := ih valid.2 vals ids
    obtain ⟨ok,_⟩ := valid
    cases b with
    | localStep i a =>
      by_cases pos : k = i
      · subst k
        by_cases call : calls a = 1 <;>
          simp [layout,step,expected,Beat.atRole,call,guard,failure,Lifetime.Causal.nextCount,
            Nat.add_assoc,Nat.add_comm]
      by_cases call : calls a = 1 <;>
        simp [layout,step,expected,Beat.atRole,pos,call,Lifetime.Causal.nextCount]
    | exchange i j a b =>
      simp [Beat.valid] at ok
      have both : calls a = 1 ∧ calls b = 1 := by
        cases a <;> cases b <;> simp [dual,calls] at ok ⊢
      have ne : i ≠ j := ok.1.2
      by_cases left : k = i
      · subst k
        simp [layout,step,expected,Beat.atRole,ne,both,guard,Lifetime.Causal.nextCount,
          Nat.add_assoc,Nat.add_comm]
      by_cases right : k = j
      · subst k
        simp [layout,step,expected,Beat.atRole,left,both,guard,Lifetime.Causal.nextCount,
          Nat.add_assoc,Nat.add_comm]
      simp [layout,step,expected,Beat.atRole,left,right,Lifetime.Causal.nextCount]

def suffix (entries : List Entry) (r : Row) :=
  (entries.drop r.entries.length).map Prod.snd

/-- Charge only new local events. Each successful attempt spends its own
    credit. The outstanding requests are paid for once by their owner. -/
def Finishes (r : Row) (entries : List Entry) (limit x : Nat) : Prop :=
  let s := r.service
  let vs := suffix entries r
  let es := terminals s.final ++ vs.map (fun v => Event.poll s.final.worker true v)
  r.entries.length + vs.length = limit ∧
    meter s.residual (List.replicate vs.length true) = some [] ∧
    (∀ us u, run s.loans s.final us = some u → Returned u → es.length ≤ us.length) ∧
    ∃ d, run s.loans s.initial (s.log ++ es) = some d ∧ Returned d ∧
      d.ledger.issued = s.final.ledger.issued ∧
      execute (erase s.final) (attempts es) = some (erase d) ∧
      ∃ n w, d.rest = [.ret n w] ∧ w.eval d.data = x

private theorem pay (ns : List Nat) :
    meter ns (List.replicate ns.length true) = some [] := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simpa [List.replicate_succ,meter,spend] using ih

/-- Every recorded prefix of this participant has a shortest continuation
    with the original result. No assumptions on unobserved replies are added. -/
theorem finishesAs {ps bs vs ts rows n i r x}
    (link : linked ps bs) (all : aligned ps bs vs ts n rows)
    (atRow : rows[i]? = some r) (answer : outcome ps bs vs i = some x) :
    Finishes r (expected bs vs ts i) ((graph bs).limit i) x := by
  obtain ⟨p,atPort,alignedRow⟩ := at_role all atRow
  obtain ⟨valid,_⟩ := projects link (List.mem_zipIdx_iff_getElem?.mpr atPort)
  obtain ⟨⟨⟨_,vals⟩,ids⟩,_⟩ := (by simpa only [aligned,Bool.and_eq_true,beq_iff_eq] using all :
    ((ps.length = rows.length ∧ bs.length = vs.length) ∧ bs.length = ts.length) ∧ _)
  have full := witness valid atPort answer ts ids
  have first := r.service.observed
  have init : r.service.initial = start p := by
    simp [Row.aligned] at alignedRow
    exact alignedRow.1.1
  rw [init] at first
  have safe := Progress.preservation valid (Native.Frames.completes atPort answer) first
  have ledger := Row.values alignedRow
  obtain ⟨pref,_,res⟩ := role_prefix alignedRow
  let entries := expected bs vs ts i
  have split : r.entries ++ entries.drop r.entries.length = entries :=
    (congrArg (· ++ entries.drop r.entries.length) (List.prefix_iff_eq_take.mp pref)).trans
      (List.take_append_drop r.entries.length entries)
  have f : Follows (erase r.service.final) x (suffix entries r) := by
    apply resumeAfter first
    rw [← ledger,suffix,← List.map_append,split]
    exact full
  obtain ⟨m,settle,idle,code,issued,same⟩ := Progress.drain safe
  have settled : Follows (erase m) x (suffix entries r) := by
    apply resumeAfter settle
    have zero : (terminals r.service.final).filterMap success = [] := by
      rw [Progress.terminals,List.filterMap_map]
      apply List.filterMap_eq_nil_iff.mpr
      intros; rfl
    rw [zero,List.nil_append]; exact f
  obtain ⟨d,endPath,returned,history,len,cost,value⟩ :=
    replay ((Progress.history settle).2 safe) idle settled
  rw [same] at endPath
  have h := Port.append r.service.loans r.service.final (terminals r.service.final)
    (polls r.service.final.worker (suffix entries r))
  rw [settle,Option.bind_some,endPath] at h
  have beats := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1).2
  refine ⟨?_,?_,?_,d,?_,returned,history.trans issued,direct h,value⟩
  · have count := congrArg List.length split
    simp only [List.length_append] at count
    simpa [graph,span beats vals ids,suffix,entries] using count
  · rw [cost,show remaining (erase m) = remaining (erase r.service.final) by simp [remaining,erase,code],res]
    exact pay _
  · intro us u path ret
    have le := Progress.lower safe path
    obtain ⟨empty,_,_,_,last,_⟩ := ret
    simp [Progress.work,empty,last] at le
    rw [code] at len
    change (terminals _ ++ polls _ (suffix entries r)).length ≤ _
    simp only [Progress.terminals,polls,List.length_append,List.length_map]
    omega
  · rw [Port.append,r.service.observed,Option.bind_some]
    exact h

open Lifetime.Causal (Schedulable)

/-- Closing a cut lets the same plan schedule all local continuations.
    Each consumes its remaining entries, in order, through its last host
    position. This describes a possible run given the terminal evidence. -/
def Realizable (ps : List Interface) (bs : List Beat) (vs : List (Option Nat))
    (ts : List (Nat × Nat)) (rows : List Row) : Prop :=
  let g := graph bs
  let pos := counts (positions rows)
  Schedulable g.edges (fun _ => 0) pos ∧ Schedulable g.edges pos g.limit ∧
    ∀ i r, rows[i]? = some r →
      ∃ x, outcome ps bs vs i = some x ∧ Finishes r (expected bs vs ts i) (g.limit i) x

theorem realizable_iff {ps bs vs ts rows n} (link : linked ps bs)
    (all : aligned ps bs vs ts n rows)
    (results : (List.range rows.length).all (fun i => (outcome ps bs vs i).isSome)) :
    closed (graph bs) (positions rows) ↔ Realizable ps bs vs ts rows := by
  rw [reachable_iff]
  constructor
  · rintro ⟨past,future⟩
    refine ⟨past,future,fun i r atRow => ?_⟩
    have index := (List.getElem?_eq_some_iff.mp atRow).choose
    obtain ⟨x,answer⟩ := Option.isSome_iff_exists.mp
      (List.all_eq_true.mp results i (List.mem_range.mpr index))
    exact ⟨x,answer,finishesAs link all atRow answer⟩
  · exact fun h => ⟨h.1,h.2.1⟩

end Koto.Port.Cut
