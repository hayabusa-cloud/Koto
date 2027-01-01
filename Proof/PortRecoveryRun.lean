import Proof.PortContinuation
import Proof.PortHistory

/-! The joint execution of a checked finite protocol. The next label names
    one role. Its cursor and retry balance are local. Only a successful poll
    needs the causal predecessors of that call. -/
namespace Koto.Port.Cut.Match
open Lifetime.Causal
open Progress (Safe Returned)

structure Role where
  loans : Lifetime.Loans
  cursor : Cursor
  pc : Nat
  pending : List Entry
  credit : List Nat

structure Label where
  role : Nat
  event : Event
  mark : Option Mark

def startAt (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat))
    (rows : List Row) : List Role :=
  rows.zipIdx.map fun (r,i) =>
    ⟨r.service.loans, r.service.final, r.entries.length,
      (expected bs vs ts i).drop r.entries.length, r.service.residual⟩

def front (xs : List Role) := counts (xs.map Role.pc)

/-- Admission incurs the cost of admitting and of later settling the key.
    Only a terminal completion or a commitment pays down existing work. -/
def extra : Event → Nat
  | .poll _ true _ | .host (.cqe _ false) => 0
  | .host (.admit _) => 2
  | _ => 1

def Role.work (r : Role) := r.pending.length + r.cursor.ledger.live.length

def work (xs : List Role) := (xs.map Role.work).sum

/-- Pending entries are the specification against which a report is
    checked. A failed poll reports no payload and carries no ticket. -/
inductive Local (a : Role) : Event → Option Mark → Role → Prop where
  | commit (head : a.pending = (m,v) :: rest) (paid : a.credit = k :: ks)
      (ok : advance a.loans a.cursor (.poll w true v) = some d) :
      Local a (.poll w true v) (some m)
        {a with pc := a.pc + 1, pending := rest, credit := ks, cursor := d}
  | wait (head : a.pending = (m,v) :: rest) (paid : a.credit = (k+1) :: ks)
      (ok : advance a.loans a.cursor (.poll w false none) = some d) :
      Local a (.poll w false none) (some {m with ticket := 0})
        {a with credit := k :: ks, cursor := d}
  | move (ok : advance a.loans a.cursor (.move w owner) = some d) :
      Local a (.move w owner) none {a with cursor := d}
  | host (ok : advance a.loans a.cursor (.host e) = some d) :
      Local a (.host e) none {a with cursor := d}

inductive Step (g : Graph) (xs : List Role) : Label → List Role → Prop where
  | act (atRole : xs[i]? = some a) (next : Local a e mark b)
      (ready : (success e).isSome → Enabled g.edges (front xs) i) :
      Step g xs ⟨i,e,mark⟩ (xs.set i b)

inductive Run (g : Graph) : List Role → List Label → List Role → Prop where
  | nil : Run g xs [] xs
  | cons : Step g xs a ys → Run g ys es zs → Run g xs (a :: es) zs

/-- Predict only the part of the final state fixed by the link. In
    particular clearing the live set here grants no authority to poll. -/
def project (c : Cursor) : Cursor :=
  { c with worker := 0, ledger := {retired := c.ledger.retired} }

def Role.target (a : Role) :=
  run noLoans (project a.cursor) (a.pending.map fun e => Event.poll 0 true e.2)

def Answers (x : Nat) (d : Cursor) :=
  Returned d ∧ ∃ n w, d.rest = [.ret n w] ∧ w.eval d.data = x

structure Ready (limit : Nat) (answer : Option Nat) (a : Role) : Prop where
  safe : Safe a.loans a.cursor
  size : a.pc + a.pending.length = limit
  credits : a.credit.length = a.pending.length
  result : ∃ d x, a.target = some d ∧ answer = some x ∧ Answers x d

abbrev Results := Nat → Option Nat

structure Valid (g : Graph) (out : Results) (xs : List Role) : Prop where
  feasible : Schedulable g.edges (fun _ => 0) g.limit
  causal : Consistent g.edges (front xs)
  outside : ∀ i, xs.length ≤ i → g.limit i = 0
  roles : ∀ i a, xs[i]? = some a → Ready (g.limit i) (out i) a

variable {l : Lifetime.Loans} {c d : Cursor} {a b : Role} {xs ys zs : List Role}
  {g : Graph} {out : Results} {e : Event} {mark : Option Mark} {i : Nat}

private theorem passed (p : Prop) [Decidable p] : (∃ v, guard p = some v) ↔ p := by
  by_cases h : p <;> simp [guard,h]

private theorem project_give {r} (h : relinquish l c r = some d) :
    relinquish noLoans (project c) r = some (project d) := by
  simp [relinquish,bind,Option.bind_eq_some_iff,passed,Lifetime.advance] at h
  grind [relinquish, project, Lifetime.advance, Lifetime.Clear, noLoans, guard]

private theorem project_poll {v} (h : poll l c true v = some d) :
    poll noLoans (project c) true v = some (project d) := by
  unfold poll at h
  cases hr : c.rest with
  | nil => simp [hr] at h
  | cons op tail =>
    cases op <;> cases v <;> simp [hr,calls,bind,Option.bind_eq_some_iff,passed] at h
    case delegate.none | release.none =>
      simpa [poll,project,hr,calls,guard] using project_give h
    all_goals first | subst d | obtain ⟨hv,rfl⟩ := h
    all_goals simp_all [poll,project,calls,guard]

private theorem restore {v} (empty : c.ledger.live = [])
    (h : poll noLoans (project c) true v = some d) :
    ∃ u, poll l c true v = some u := by
  cases hr : c.rest with
  | nil => simp [poll,project,hr] at h
  | cons op tail =>
    cases op <;> cases v <;>
      simp [poll,project,hr,calls,relinquish,bind,Option.bind_eq_some_iff,
        passed,Lifetime.advance,Lifetime.Clear,empty] at h ⊢
    all_goals grind

private theorem project_host {ev} (h : advance l c (.host ev) = some d) :
    project c = project d := by
  cases ev <;> simp [advance,bind,Option.bind_eq_some_iff,passed] at h
  case' admit => replace h := h.2
  all_goals
    obtain ⟨_,a,rfl⟩ := h
    cases Lifetime.advance_iff.mp a <;> rfl

private theorem project_run {es} (h : run l c es = some d) :
    run noLoans (project c) ((es.filterMap success).map (Event.poll 0 true)) =
      some (project d) := by
  induction es generalizing c with
  | nil => cases h; rfl
  | cons e es ih =>
    obtain ⟨m,step,tail⟩ := Option.bind_eq_some_iff.mp h
    have more := ih tail
    cases e with
    | host => rw [← project_host step] at more; exact more
    | move =>
      simp [advance] at step
      rw [← step.2] at more
      exact more
    | poll w ok v =>
      cases ok
      · rw [pending l c w v m step] at more; exact more
      simp [advance] at step
      simp [success,run,advance,project_poll step.2,show (project c).worker = 0 from rfl,more]


/-- The starting position need not be quiescent. Use the proved local
    continuation solely to determine the target of each cursor. -/
private theorem seed {r : Row} {limit entries x}
    (h : Finishes r entries limit x) (safe : Safe r.service.loans r.service.final) :
    Ready limit (some x) ⟨r.service.loans,r.service.final,r.entries.length,
      entries.drop r.entries.length,r.service.residual⟩ := by
  obtain ⟨length,credit,_,d,path,ret,_,_,answer⟩ := h
  rw [Koto.Port.append,r.service.observed,Option.bind_some] at path
  have count : ∀ (n : Nat) (ks : List Nat),
      meter ks (List.replicate n true) = some [] → ks.length = n := by
    intro n
    induction n with
    | zero => simp [meter]
    | succ n ih =>
      intro ks
      cases ks <;> simp [List.replicate_succ,meter,spend]
      exact ih _
  have view := project_run path
  have none : (Progress.terminals r.service.final).filterMap success = [] := by
    simp [Progress.terminals,List.filterMap_map,Function.comp_def,success]
  refine ⟨safe,by simpa [suffix] using length,by simpa [suffix] using count _ _ credit,
    project d,x,?_,rfl,⟨rfl,ret.2⟩,answer⟩
  have vals : ∀ vs : List (Option Nat),
      (vs.map (Event.poll r.service.final.worker true)).filterMap success = vs := by
    intro vs
    induction vs <;> simp_all only [List.map_nil,List.map_cons,List.filterMap_nil,
      List.filterMap_cons,success]
  rw [List.filterMap_append,none,List.nil_append,vals] at view
  simpa [Role.target,suffix,Function.comp_def] using view

private theorem unused {n i : Nat} (large : n ≤ i) {bs : List Beat}
    (ok : bs.all (Beat.valid n)) (x : Counts Nat) :
    (layout x bs).limit i = x i := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | localStep j op =>
      have ne : i ≠ j := by simp [Beat.valid] at valid; omega
      by_cases c : calls op = 1 <;> simp [layout,c,ih rest,nextCount,ne]
    | exchange j k op t =>
      simp [Beat.valid] at valid
      have a : i ≠ j := by omega
      have b : i ≠ k := by omega
      simp [layout,ih rest,nextCount,a,b]

theorem current_positions {bs vs tickets rows} :
    front (startAt bs vs tickets rows) = counts (positions rows) := by
  funext i
  simp [front,counts,startAt,positions,List.getElem?_zipIdx,Function.comp_def]

theorem start_valid {ps bs vs ts rows n} (link : linked ps bs)
    (all : aligned ps bs vs ts n rows) (good : Realizable ps bs vs ts rows) :
    Valid (graph bs) (outcome ps bs vs) (startAt bs vs ts rows) := by
  have complete : Schedulable (graph bs).edges (fun _ => 0) (graph bs).limit := by
    have zero : closed (graph bs) [] := by simp [closed_iff,Lifetime.Causal.Valid,
      Below, Consistent,counts]
    have eq : counts [] = fun _ => 0 := by funext i; simp [counts]
    exact eq ▸ ((reachable_iff ..).mp zero).2
  refine ⟨complete,?_,?_,?_⟩
  · rw [current_positions]
    exact ((valid_iff_schedulable complete _).mpr ⟨good.1,good.2.1⟩).2
  · intro i large
    have size : ps.length = rows.length :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp all).1).1).1
    have bound : ps.length ≤ i := by simpa [startAt,size] using large
    exact unused bound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1).2 _
  · intro i a atRow
    simp only [startAt,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add,
      Option.map_eq_some_iff] at atRow
    obtain ⟨_,⟨r,mem,rfl⟩,rfl⟩ := atRow
    obtain ⟨p,atPort,row⟩ := at_role all mem
    obtain ⟨x,value,fin⟩ := good.2.2 i r mem
    have typed := (projects link (List.mem_zipIdx_iff_getElem?.mpr atPort)).1
    have log := r.service.observed
    rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).1] at log
    rw [value]
    exact seed fin (Progress.preservation typed (Native.Frames.completes atPort value) log)

theorem Local.target (h : Local a e mark b) : a.target = b.target := by
  cases h with
  | commit head _ ok =>
    simp [advance] at ok
    simp [Role.target,head,run,advance,project_poll ok.2,show (project a.cursor).worker = 0 from rfl]
  | wait _ _ ok => rw [pending _ _ _ _ _ ok]; rfl
  | move ok => simp [advance] at ok; rw [← ok.2]; rfl
  | host ok => simp [Role.target,project_host ok]

theorem Local.preserves {limit result} (h : Local a e mark b) (ok : Ready limit result a) :
    Ready limit result b := by
  obtain ⟨safe,len,budget,answer⟩ := ok
  rw [h.target] at answer
  refine ⟨?_,?_,?_,answer⟩
  · have act : a.loans = b.loans ∧ advance a.loans a.cursor e = some b.cursor := by
      cases h <;> exact ⟨rfl,by assumption⟩
    rw [← act.1]
    exact (Progress.history (es := [e]) (d := b.cursor)
      (by rw [run,act.2]; rfl : run a.loans a.cursor [e] = some b.cursor)).2 safe
  · cases h with
    | commit head _ _ => simp [head] at len; simp; omega
    | _ => exact len
  · cases h with
    | commit head paid _ => simpa [head,paid] using budget
    | wait _ paid _ => simpa [paid] using budget
    | _ => exact budget

private theorem settled (once : c.ledger.live.Nodup) (member : k ∈ c.ledger.live) :
    c.ledger.live.length = (c.ledger.live.filter (· != k)).length + 1 := by
  rw [← once.erase_eq_filter k,List.length_erase_of_mem member]
  have := List.length_pos_of_mem member
  omega

theorem Local.account (safe : Safe a.loans a.cursor) (h : Local a e mark b) :
    a.work + extra e = b.work + 1 := by
  cases h with
  | commit head _ ok =>
    simp [advance] at ok
    cases r : a.cursor.rest with
    | nil => simp [poll,r] at ok
    | cons op ops =>
      have live := (Progress.consumed r ok.2).2.1
      simp [Role.work,head,extra,live]; omega
  | wait _ _ ok => rw [pending _ _ _ _ _ ok]; rfl
  | move ok => simp [advance] at ok; rw [← ok.2]; rfl
  | host ok =>
    rename_i ev _
    cases ev <;> simp [advance,bind,Option.bind_eq_some_iff,passed] at ok
    case' admit => replace ok := ok.2
    all_goals
      obtain ⟨_,step,rfl⟩ := ok
      cases Lifetime.advance_iff.mp step
    case cqe.cqe k more live =>
      have n := settled (c := a.cursor) safe.2.2.1.2.1 live
      cases more <;> simp [Role.work,extra,Lifetime.State.complete] <;> omega
    all_goals simp [Role.work,extra] <;> omega


theorem here (h : xs[i]? = some a) : front xs i = a.pc := by
  simp [front,counts,h]

theorem elsewhere {j} (ne : i ≠ j) (b : Role) :
    front (xs.set i b) j = front xs j := by
  simp [front,counts,List.getElem?_set_ne ne]

theorem Step.preserves (ok : Valid g out xs) (move : Step g xs label ys) :
    Valid g out ys := by
  cases move with
  | @act i a e mark b atRole next ready =>
    have index := (List.getElem?_eq_some_iff.mp atRole).choose
    have now : (xs.set i b)[i]? = some b := List.getElem?_set_self index
    refine ⟨ok.feasible,?_,by simpa using ok.outside,?_⟩
    · have grows : Below (front xs) (front (xs.set i b)) := by
        intro j
        by_cases eq : i = j
        · subst j
          rw [here atRole,here now]
          cases next <;> simp
        exact Nat.le_of_eq (elsewhere eq b).symm
      intro d mem seen
      apply Nat.lt_of_lt_of_le _ (grows _)
      by_cases past : d.event.index < front xs d.event.lane
      · exact ok.causal d mem past
      have atLane : i = d.event.lane := by
        apply Classical.byContradiction
        intro other
        rw [elsewhere other b] at seen
        exact past seen
      rw [← atLane,here now] at seen
      rw [← atLane,here atRole] at past
      cases next
      case commit =>
        apply ready (by rfl) d mem atLane.symm
        rw [here atRole]
        change d.event.index < a.pc + 1 at seen
        omega
      all_goals exact (past seen).elim
    · intro j u member
      by_cases eq : i = j
      · subst j
        cases Option.some.inj (member.symm.trans now)
        exact next.preserves (ok.roles i a atRole)
      rw [List.getElem?_set_ne eq] at member
      exact ok.roles j u member

theorem change_sum {α : Type} {xs : List α} {a : α} (f : α → Nat) (h : xs[i]? = some a) (b : α) :
    ((xs.set i b).map f).sum + f a = (xs.map f).sum + f b := by
  induction xs generalizing i with
  | nil => simp at h
  | cons r rs ih =>
    cases i with
    | zero => cases Option.some.inj h; simp; omega
    | succ i =>
      have := ih (i := i) h
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons]
      omega

theorem Step.account (ok : Valid g out xs) (move : Step g xs label ys) :
    work xs + extra label.event = work ys + 1 := by
  cases move with
  | @act i a e mark b atRole next _ =>
    have := next.account (ok.roles i a atRole).safe
    have := change_sum Role.work atRole b
    change (xs.map Role.work).sum + extra e = ((xs.set i b).map Role.work).sum + 1
    omega

/-- Neither the order of the obligations nor the availability of a
    completion is part of this arithmetic. -/
def overhead (es : List Label) := (es.map fun a => extra a.event).sum

theorem Run.account {es} (ok : Valid g out xs) (h : Run g xs es ys) :
    Valid g out ys ∧ work xs + overhead es = es.length + work ys := by
  induction h with
  | nil => exact ⟨ok,by simp [overhead]⟩
  | cons step _ ih =>
    obtain ⟨valid,tail⟩ := ih (step.preserves ok)
    have := step.account ok
    refine ⟨valid,?_⟩
    simp only [overhead,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

/-- Completion means that each actual cursor has returned the prescribed
    rank and that both held resources and outstanding requests are empty. -/
def Done (out : Results) (xs : List Role) :=
  ∀ i a, xs[i]? = some a → ∃ x, out i = some x ∧ Answers x a.cursor

private theorem all_zero : work xs = 0 ↔ ∀ a ∈ xs, a.work = 0 := by
  induction xs with
  | nil => simp [work]
  | cons a xs ih =>
    rw [show work (a::xs) = a.work + work xs by simp [work]]
    simp [ih]

theorem Valid.done (ok : Valid g out xs) : Done out xs ↔ work xs = 0 := by
  rw [all_zero]
  constructor
  · intro complete r mem
    obtain ⟨i,atRole⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_,_,⟨idle,_,n,w,last,_⟩,_⟩ := complete i r atRole
    obtain ⟨d,_,target,_⟩ := (ok.roles i r atRole).result
    cases todo : r.pending with
    | nil => simp [Role.work,idle,todo]
    | cons h tail => simp [Role.target,todo,run,advance,poll,project,last,calls] at target
  · intro zero i r mem
    obtain ⟨d,x,target,value,answer⟩ := (ok.roles i r mem).result
    have paid := zero r (List.mem_of_getElem? mem)
    simp [Role.work] at paid
    simp [Role.target,paid.1,run] at target
    subst d
    exact ⟨x,value,⟨paid.2,answer.1.2⟩,answer.2⟩

theorem Valid.last (ok : Valid g out xs) (done : Done out xs) : front xs = g.limit := by
  funext i
  cases mem : xs[i]? with
  | none =>
    rw [ok.outside i (List.getElem?_eq_none_iff.mp mem)]
    simp [front,counts,mem]
  | some r =>
    have paid := all_zero.mp (ok.done.mp done) r (List.mem_of_getElem? mem)
    simp [Role.work] at paid
    rw [here mem]
    simpa [paid.1] using (ok.roles i _ mem).size

private theorem Valid.bounds (ok : Valid g out xs) : Below (front xs) g.limit := by
  intro i
  cases h : xs[i]? with
  | none => simp [front,counts,h]
  | some a =>
    rw [here h,← (ok.roles _ _ h).size]
    exact Nat.le_add_right ..

theorem first {x y : Counts Nat} {ds} (path : Schedulable ds x y) (different : x ≠ y) :
    ∃ i, x i < y i ∧ Enabled ds x i ∧ Schedulable ds (nextCount x i) y := by
  have le : ∀ {u v : Counts Nat}, Schedulable ds u v → Below u v := by
    intro u v p
    induction p with
    | done => exact fun i => Nat.le_refl _
    | step j _ _ ih =>
      intro k
      apply Nat.le_trans _ (ih k)
      simp [nextCount]
      split <;> omega
  cases path with
  | done => exact (different rfl).elim
  | step i can suffix =>
    exact ⟨i,by have h := le suffix i; simp [nextCount] at h; omega,can,suffix⟩

/-- A productive step is always possible given the required terminal
    evidence or delivery. Other enabled calls need not wait for that step. -/
theorem progress (ok : Valid g out xs) (left : work xs ≠ 0) :
    ∃ label ys, Step g xs label ys ∧ extra label.event = 0 := by
  by_cases live : ∃ a ∈ xs, ∃ k, k ∈ a.cursor.ledger.live
  · obtain ⟨r,mem,k,h⟩ := live
    obtain ⟨j,atRole⟩ := List.mem_iff_getElem?.mp mem
    have step : advance r.loans r.cursor (.host (.cqe k false)) =
        some {r.cursor with ledger := r.cursor.ledger.complete k false} := by
      simp [advance,Lifetime.advance,h]
    exact ⟨_,_,.act atRole (.host step) (by simp [success]),rfl⟩
  have idle (r : Role) (member : r ∈ xs) : r.cursor.ledger.live = [] := by
    cases rest : r.cursor.ledger.live with
    | nil => rfl
    | cons k ks => exact (live ⟨r,member,k,by simp [rest]⟩).elim
  have unfinished : front xs ≠ g.limit := by
    intro eq
    apply left
    apply all_zero.mpr
    intro r mem
    obtain ⟨j,atRole⟩ := List.mem_iff_getElem?.mp mem
    have size := (ok.roles j r atRole).size
    rw [← eq,here atRole] at size
    simp [Role.work,idle r mem]
    simpa using size
  have suffix := ((valid_iff_schedulable ok.feasible (front xs)).mp ⟨ok.bounds,ok.causal⟩).2
  obtain ⟨j,need,can,_⟩ := first suffix unfinished
  cases atRole : xs[j]? with
  | none =>
    rw [ok.outside j (List.getElem?_eq_none_iff.mp atRole)] at need
    omega
  | some r =>
    rw [here atRole] at need
    obtain ⟨_,size,credits,_,_,target,_⟩ := ok.roles j r atRole
    cases todo : r.pending with
    | nil => simp [todo] at size; omega
    | cons p rest =>
      obtain ⟨m,v⟩ := p
      cases paid : r.credit with
      | nil => simp [todo,paid] at credits
      | cons k ks =>
        simp only [Role.target,todo,List.map_cons,run,advance,
          show (project r.cursor).worker = 0 from rfl,ite_true,Option.bind_eq_some_iff] at target
        obtain ⟨u,h,_⟩ := target
        obtain ⟨d,got⟩ := restore (l := r.loans) (idle r (List.mem_of_getElem? atRole)) h
        have step : advance r.loans r.cursor (.poll r.cursor.worker true v) = some d := by
          simpa [advance] using got
        exact ⟨_,_,.act atRole (.commit todo paid step) (fun _ => can),rfl⟩


variable {es past : List Label}

/-- The environment can finish without another admission, retry, move
    or intermediate completion. The choice of enabled role is free. -/
theorem completion (ok : Valid g out xs) :
    ∃ es ys, Run g xs es ys ∧ Done out ys ∧ overhead es = 0 := by
  generalize eq : work xs = n
  induction n generalizing xs with
  | zero => exact ⟨[],xs,.nil,ok.done.mpr eq,rfl⟩
  | succ n ih =>
    obtain ⟨a,t,h,zero⟩ := progress ok (by omega)
    have := h.account ok
    obtain ⟨es,ys,path,done,free⟩ := ih (h.preserves ok) (by omega)
    exact ⟨a::es,ys,.cons h path,done,by simpa [overhead,zero] using free⟩

theorem Run.exact_cost (ok : Valid g out xs) (path : Run g xs es ys)
    (done : Done out ys) : es.length = work xs + overhead es := by
  obtain ⟨valid,balance⟩ := path.account ok
  simpa [valid.done.mp done] using balance.symm

theorem minimum (ok : Valid g out xs) (k : Nat) :
    (∃ es ys, Run g xs es ys ∧ Done out ys ∧ es.length ≤ k) ↔ work xs ≤ k := by
  constructor
  · rintro ⟨es,ys,path,done,bound⟩
    rw [path.exact_cost ok done] at bound
    omega
  · intro bound
    obtain ⟨es,ys,path,done,free⟩ := completion ok
    exact ⟨es,ys,path,done,by rw [path.exact_cost ok done,free,Nat.add_zero]; exact bound⟩

/-- For *every* legal interleaving so far, the recorded surcharges exactly
    determine which total budgets still suffice. -/
theorem continuation (ok : Valid g out xs) (path : Run g xs past ys) (k : Nat) :
    (∃ es zs, Run g ys es zs ∧ Done out zs ∧ past.length + es.length ≤ k) ↔
      work xs + overhead past ≤ k := by
  obtain ⟨valid,balance⟩ := path.account ok
  rw [balance]
  constructor
  · rintro ⟨es,zs,tail,done,bound⟩
    rw [tail.exact_cost valid done] at bound
    omega
  · intro bound
    obtain ⟨es,zs,tail,done,free⟩ := completion valid
    exact ⟨es,zs,tail,done,by rw [tail.exact_cost valid done,free,Nat.add_zero]; exact bound⟩

/-- No choice of productive steps leads into a dead end. -/
theorem maximal (ok : Valid g out xs) (path : Run g xs es ys) (free : overhead es = 0)
    (stop : ∀ a zs, Step g ys a zs → extra a.event ≠ 0) :
    Done out ys ∧ es.length = work xs := by
  obtain ⟨valid,balance⟩ := path.account ok
  have zero : work ys = 0 := by
    apply Classical.byContradiction
    intro left
    obtain ⟨a,zs,h,paid⟩ := progress valid left
    exact stop a zs h paid
  exact ⟨valid.done.mpr zero,by omega⟩

/-- A shortest suffix cannot alter the worker or the owner's historical
    records. Its last cursor also contains the retirements predicted by
    the link. No live keys remain after all obligations are paid. -/
private def history (c : Cursor) : Nat × Lifetime.State :=
  (c.worker,{c.ledger with live := [], retired := []})

private theorem history_give {r} (h : relinquish l c r = some d) :
    history c = history d := by
  simp [relinquish,bind,Option.bind_eq_some_iff,passed,Lifetime.advance] at h
  grind [history]

private theorem history_poll {v} (h : poll l c true v = some d) :
    history c = history d := by
  unfold poll at h
  cases hr : c.rest with
  | nil => simp [hr] at h
  | cons op tail =>
    cases op <;> cases v <;> simp [hr,calls,bind,Option.bind_eq_some_iff,passed] at h
    case delegate.none | release.none => exact history_give (c := {c with rest := tail}) h
    all_goals first | subst d; rfl | obtain ⟨_,rfl⟩ := h; rfl

private def forecast (a : Role) : Cursor :=
  let d := a.target.getD {rest := [],held := []}
  {d with
    worker := (history a.cursor).1
    ledger := {(history a.cursor).2 with retired := d.ledger.retired}}

private theorem Local.forecast_eq (h : Local a e mark b) (free : extra e = 0) :
    forecast a = forecast b := by
  have same : history a.cursor = history b.cursor := by
    cases h with
    | commit _ _ ok => simp [advance] at ok; exact history_poll ok.2
    | wait | move => contradiction
    | host ok =>
      rename_i ev _
      cases ev <;> simp [extra] at free
      rename_i k more
      cases more <;> simp at free
      simp [advance,Lifetime.advance,bind,Option.bind_eq_some_iff] at ok
      grind [history,Lifetime.State.complete]
  unfold forecast
  rw [h.target,same]

private theorem Step.forecast_eq (h : Step g xs label ys) (free : extra label.event = 0) :
    xs.map forecast = ys.map forecast := by
  cases h with
  | @act i a e mark b atRole next ready =>
    have same := next.forecast_eq free
    clear next ready free
    induction xs generalizing i with
    | nil => simp at atRole
    | cons x xs ih =>
      cases i with
      | zero => cases Option.some.inj atRole; simp [same]
      | succ i => simp only [List.set_cons_succ,List.map_cons,ih (i := i) atRole]

private theorem Run.final_cursors (ok : Valid g out xs) (path : Run g xs es ys)
    (done : Done out ys) (shortest : es.length = work xs) :
    ys.map Role.cursor = xs.map forecast := by
  have cost := path.exact_cost ok done
  have free : overhead es = 0 := by omega
  have same : xs.map forecast = ys.map forecast := by
    clear done shortest ok cost
    induction path with
    | nil => rfl
    | cons step _ ih =>
      simp [overhead] at free
      exact (step.forecast_eq free.1).trans (ih free.2)
  rw [same]
  have zero := all_zero.mp ((path.account ok).1.done.mp done)
  apply List.map_congr_left
  intro r mem
  have paid := zero r mem
  simp [Role.work] at paid
  simp [forecast,Role.target,paid.1,run,history,project,← paid.2]

/-- Changing the order of productive polls and settlements leaves even
    the final worker identities and owner ledgers unchanged. -/
theorem unique {other : List Label} (ok : Valid g out xs)
    (p : Run g xs es ys) (q : Run g xs other zs)
    (left : Done out ys) (right : Done out zs)
    (hp : es.length = work xs) (hq : other.length = work xs) :
    ys.map Role.cursor = zs.map Role.cursor :=
  (p.final_cursors ok left hp).trans (q.final_cursors ok right hq).symm

/-- Project an interleaving to the original event API of a single role. -/
def events (i : Nat) (es : List Label) : List Event :=
  es.filterMap fun a => if i = a.role then some a.event else none

def marks (i : Nat) (es : List Label) : List Mark :=
  es.filterMap fun a => if i = a.role then a.mark else none

private theorem Local.marked {tail : List Event} {ms : List Mark} (step : Local a e mark b)
    (ok : agrees b.pending ms (attempts tail)) :
    agrees a.pending (mark.toList ++ ms) (attempts (e :: tail)) := by
  cases step with
  | commit head _ _ | wait head _ _ => simpa [agrees,attempts,head] using ok
  | move | host => exact ok

private theorem Local.apply_events {tail : List Event} {q} (step : Local a e mark b)
    (ok : meter b.credit ((attempts tail).map Prod.fst) = some q) :
    meter a.credit ((attempts (e :: tail)).map Prod.fst) = some q := by
  cases step with
  | commit _ paid _ | wait _ paid _ => rw [paid]; exact ok
  | move | host => exact ok

/-- This correspondence also holds midway through a retry or handoff.
    The per-role run and meter start where the supplied history stopped. -/
theorem Run.replay (path : Run g xs es ys) (atRole : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧ a.loans = b.loans ∧
      Segment a.loans a.cursor a.credit a.pending (events i es) (marks i es) b.cursor b.credit := by
  induction path generalizing a with
  | nil => exact ⟨a,atRole,rfl,rfl,rfl,rfl⟩
  | @cons xs label ys tail zs h _ ih =>
    cases h with
    | @act j r ev m u atJ step _ =>
      by_cases eq : i = j
      · subst j
        cases Option.some.inj (atJ.symm.trans atRole)
        have now := List.getElem?_set_self (a := u) (List.getElem?_eq_some_iff.mp atRole).choose
        obtain ⟨v,h,loans,played,paid,tagged⟩ := ih now
        have act : a.loans = u.loans ∧ advance a.loans a.cursor ev = some u.cursor := by
          cases step <;> exact ⟨rfl,by assumption⟩
        refine ⟨v,h,act.1.trans loans,?_,?_,?_⟩
        · rw [show events i (⟨i,ev,m⟩::tail) = ev :: events i tail by simp [events],
            run,act.2,act.1]
          exact played
        · simpa [events] using step.apply_events (tail := events i tail) paid
        · have agreement := step.marked (ms := marks i tail) (tail := events i tail) tagged
          cases m <;> simpa [events,marks] using agreement
      · have other : (xs.set j u)[i]? = some a := by
          rw [List.getElem?_set_ne (Ne.symm eq),atRole]
        simpa [events,marks,eq] using ih other

/-- Erasure drops the owner traffic. Each projected poll has exactly one
    direct reply, including unsuccessful polls. The result holds for every
    register layout representing the actual cursor. -/
theorem Run.lowered (path : Run g xs es ys) (atRole : xs[i]? = some a) :
    ∃ b, ys[i]? = some b ∧
      execute (erase a.cursor) (attempts (events i es)) = some (erase b.cursor) ∧
      (attempts (events i es)).length + charge b.credit ≤ charge a.credit ∧
      ∀ (storage : Target.Layout) x, storage.Represents (erase a.cursor) x →
        ∃ y, storage.play x (attempts (events i es)) = some y ∧
          storage.Represents (erase b.cursor) y := by
  obtain ⟨b,h,_,played,paid,_⟩ := path.replay atRole
  refine ⟨b,h,direct played,by simpa using Port.progress paid,?_⟩
  intro storage x represents
  have exactPlay := Target.Layout.play_exact represents (attempts (events i es))
  rw [direct played] at exactPlay
  generalize storage.play x (attempts (events i es)) = state at *
  cases exactPlay with
  | some eq => exact ⟨_,rfl,eq⟩

end Koto.Port.Cut.Match
