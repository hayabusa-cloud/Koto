import Proof.PortRecoveryRun

/-! Reconstruct one execution from the per-role histories. Only successful
    polls require a common ordering. Each owner's other events keep their
    local order, even when a worker changes between attempts. -/
namespace Koto.Port.Cut.Match
open Lifetime.Causal

structure Log where
  events : List Event
  marks : List Mark

def recording (i : Nat) (es : List Label) : Log := ⟨events i es,marks i es⟩

private def Log.push (t : Log) (e : Event) (m : Option Mark) : Log :=
  ⟨e :: t.events,m.toList ++ t.marks⟩

private inductive Plays : Role → Log → Role → Prop where
  | nil : Plays a ⟨[],[]⟩ a
  | cons : Local a e m b → Plays b t c → Plays a (t.push e m) c

variable {g : Graph} {xs ys zs : List Role} {a b c : Role} {t : Log}
  {e : Event} {m : Option Mark} {i : Nat} {es : List Label}

private def finish (a : Role) (log : List Event) (ms : List Mark) (d : Cursor)
    (q : List Nat) : Role :=
  let n := (commits ms (attempts log)).length
  {a with cursor := d, credit := q, pending := a.pending.drop n, pc := a.pc + n}

private theorem local_path {log ms d q}
    (h : Segment a.loans a.cursor a.credit a.pending log ms d q) :
    Plays a ⟨log,ms⟩ (finish a log ms d q) := by
  induction log generalizing a ms with
  | nil =>
    simp only [Segment,run,attempts,List.filterMap_nil,List.map_nil,meter,Option.some.injEq] at h
    obtain ⟨rfl,rfl,ag⟩ := h
    cases ms with
    | nil => simpa [finish,attempts,commits] using Plays.nil (a := a)
    | cons => simp [agrees] at ag
  | cons e tail ih =>
    obtain ⟨path,paid,ag⟩ := h
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp path
    cases e with
    | host event =>
      exact Plays.cons (.host step) (ih (a := {a with cursor := u}) (ms := ms) ⟨rest,paid,ag⟩)
    | move w owner =>
      exact Plays.cons (.move step) (ih (a := {a with cursor := u}) (ms := ms) ⟨rest,paid,ag⟩)
    | poll w ok v =>
      change agrees a.pending ms ((ok,v) :: attempts tail) = true at ag
      change meter a.credit (ok :: (attempts tail).map Prod.fst) = some q at paid
      cases head : a.pending with
      | nil => simp [head,agrees] at ag
      | cons p ps =>
        cases ms with
        | nil => simp [agrees] at ag
        | cons tag ns =>
          cases credit : a.credit with
          | nil => simp [credit,meter,spend] at paid
          | cons k ks =>
            cases ok <;> simp [head,agrees] at ag
            · obtain ⟨⟨rfl,rfl⟩,next⟩ := ag
              cases k with
              | zero => simp [credit,meter,spend] at paid
              | succ k =>
                rw [credit] at paid
                have suffix := ih (a := {a with cursor := u, credit := k :: ks})
                  (ms := ns) ⟨rest,paid,by simpa [head] using next⟩
                exact Plays.cons (.wait head credit step) suffix
            · obtain ⟨rfl,next⟩ := ag
              rw [credit] at paid
              have suffix := ih (a := {a with cursor := u, pending := ps, credit := ks, pc := a.pc + 1}) (ms := ns) ⟨rest,paid,next⟩
              have joined := Plays.cons (.commit head credit step) suffix
              simpa [Log.push,finish,attempts,commits,head,Nat.add_assoc,Nat.add_comm 1] using joined

private theorem Plays.monotone (h : Plays a t b) : a.pc ≤ b.pc := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons step _ ih =>
    apply Nat.le_trans _ ih
    cases step <;> simp

private theorem update_front (atRole : xs[i]? = some a) (step : Local a e m b) :
    front (xs.set i b) = if (success e).isSome then nextCount (front xs) i else front xs := by
  have now := List.getElem?_set_self (a := b) (List.getElem?_eq_some_iff.mp atRole).choose
  funext j
  by_cases eq : i = j
  · subst j
    cases step <;> simp [success,nextCount,here atRole,here now]
  rw [elsewhere eq]
  split <;> simp [nextCount,Ne.symm eq]

theorem Run.schedule (h : Run g xs es ys) :
    Schedulable g.edges (front xs) (front ys) := by
  induction h with
  | nil => exact .done
  | cons move _ ih =>
    cases move with
    | act atRole step enable =>
      rw [update_front atRole step] at ih
      split at ih
      · exact .step _ (enable (by assumption)) ih
      · exact ih

private structure Logs (xs : List Role) (ts : List Log) (ys : List Role) : Prop where
  size : xs.length = ys.length
  count : xs.length = ts.length
  paths : ∀ (i : Nat) t, ts[i]? = some t → ∃ a b, xs[i]? = some a ∧ ys[i]? = some b ∧ Plays a t b

private def cost (ts : List Log) := (ts.map fun t => t.events.length).sum

variable {ts : List Log}

private theorem Logs.update (h : Logs xs ts ys) (slot : ts[i]? = some (t.push e m))
    (left : xs[i]? = some a) (right : ys[i]? = some c) (suffix : Plays b t c) :
    Logs (xs.set i b) (ts.set i t) ys := by
  refine ⟨by simp [h.size],by simp [h.count],?_⟩
  intro j u found
  by_cases eq : i = j
  · subst j
    have now := List.getElem?_set_self (a := t) (List.getElem?_eq_some_iff.mp slot).choose
    cases Option.some.inj (now.symm.trans found)
    exact ⟨b,c,List.getElem?_set_self (List.getElem?_eq_some_iff.mp left).choose,right,suffix⟩
  rw [List.getElem?_set_ne eq] at found
  rw [List.getElem?_set_ne eq]
  exact h.paths j u found

private theorem Logs.empty (h : Logs xs ts ys) (zero : ∀ t ∈ ts, t.events = []) :
    xs = ys ∧ ∀ i t, ts[i]? = some t → recording i [] = t := by
  have each (i t) (slot : ts[i]? = some t) : xs[i]? = ys[i]? ∧ recording i [] = t := by
    obtain ⟨a,b,left,right,path⟩ := h.paths i t slot
    have nil := zero t (List.mem_of_getElem? slot)
    cases path with
    | nil => exact ⟨left.trans right.symm,rfl⟩
    | cons => contradiction
  refine ⟨List.ext_getElem? fun i => ?_,fun i t slot => (each i t slot).2⟩
  cases slot : ts[i]? with
  | some t => exact (each i t slot).1
  | none =>
    have bound := List.getElem?_eq_none_iff.mp slot
    rw [← h.count] at bound
    rw [List.getElem?_eq_none bound,List.getElem?_eq_none (h.size ▸ bound)]

/-- A local log with no remaining commits can drain its owner events
    even after the schedule of calls ends. Otherwise select the first
    scheduled role, including its retries before that commitment. -/
private theorem Logs.pick (h : Logs xs ts ys)
    (plan : Schedulable g.edges (front xs) (front ys)) (left : ¬∀ t ∈ ts, t.events = []) :
    ∃ (i : Nat) (t : Log), ts[i]? = some t ∧ t.events ≠ [] ∧
      (front xs i < front ys i → Enabled g.edges (front xs) i ∧
        Schedulable g.edges (nextCount (front xs) i) (front ys)) := by
  by_cases same : front xs = front ys
  · apply Classical.byContradiction
    intro contra
    apply left
    intro t mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    apply Classical.byContradiction
    intro nonempty
    exact contra ⟨i,t,slot,nonempty,by simp [same]⟩
  obtain ⟨i,lt,enable,rest⟩ := first plan same
  cases slot : ts[i]? with
  | none =>
    have bound := List.getElem?_eq_none_iff.mp slot
    have absent : ys[i]? = none := List.getElem?_eq_none (by rw [← h.size,h.count]; exact bound)
    simp [front,counts,absent] at lt
  | some t =>
    obtain ⟨_,_,a,b,path⟩ := h.paths i _ slot
    refine ⟨i,t,slot,?_,fun _ => ⟨enable,rest⟩⟩
    rw [here a,here b] at lt
    cases path with
    | nil => exact (Nat.lt_irrefl _ lt).elim
    | cons => intro h; contradiction

private theorem weave (h : Logs xs ts ys) (plan : Schedulable g.edges (front xs) (front ys)) :
    ∃ es, Run g xs es ys ∧ ∀ i t, ts[i]? = some t → recording i es = t := by
  generalize len : cost ts = n
  induction n using Nat.strongRecOn generalizing xs ts with
  | ind n ih =>
    by_cases empty : ∀ t ∈ ts, t.events = []
    · obtain ⟨rfl,logs⟩ := h.empty empty
      exact ⟨[],.nil,logs⟩
    obtain ⟨i,t,slot,nonempty,enable⟩ := h.pick (g := g) plan empty
    obtain ⟨a,c,atRole,goal,path⟩ := h.paths _ _ slot
    cases path with
    | nil => contradiction
    | @cons a e m b tail c step path =>
      have may (commit : (success e).isSome) := enable (by
        rw [here atRole,here goal]
        apply Nat.lt_of_lt_of_le _ path.monotone
        cases step <;> simp [success] at commit ⊢)
      have next : Schedulable g.edges (front (xs.set i b)) (front ys) := by
        rw [update_front atRole step]
        split
        · exact (may (by assumption)).2
        · exact plan
      have less : cost (ts.set i tail) < n := by
        have charge := change_sum (fun (t : Log) => t.events.length) slot tail
        change cost (ts.set i tail) + (tail.events.length + 1) = cost ts + tail.events.length at charge
        omega
      obtain ⟨es,run,exactLogs⟩ := ih _ less (h.update slot atRole goal path) next rfl
      refine ⟨_,.cons (.act atRole step (fun c => (may c).1)) run,?_⟩
      intro j u found
      by_cases eq : i = j
      · subst j
        cases Option.some.inj (slot.symm.trans found)
        have got := exactLogs i tail (List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot).choose)
        rw [← got]
        cases m <;> simp [recording,events,marks,Log.push]
      · have got := exactLogs j u (by rw [List.getElem?_set_ne eq,found])
        simpa [recording,events,marks,Ne.symm eq] using got

def opening (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat))
    (rows : List Row) : List Role :=
  rows.zipIdx.map fun (r,i) =>
    ⟨r.service.loans,r.service.initial,0,expected bs vs ts i,r.service.budget⟩

def Recorded (rows : List Row) (es : List Label) :=
  ∀ i r, rows[i]? = some r → recording i es = ⟨r.service.log,r.marks⟩

private theorem initial_positions {bs vs tickets rows} :
    front (opening bs vs tickets rows) = fun _ => 0 := by
  funext i
  cases h : rows[i]? <;> simp [front,counts,opening,List.getElem?_zipIdx,h]

theorem reconstruct {ps bs vs tickets n rows} (all : aligned ps bs vs tickets n rows)
    (plan : Schedulable (graph bs).edges (fun _ => 0) (counts (positions rows))) :
    ∃ es, Run (graph bs) (opening bs vs tickets rows) es (startAt bs vs tickets rows) ∧
      Recorded rows es := by
  let logs := rows.map fun r => Log.mk r.service.log r.marks
  have h : Logs (opening bs vs tickets rows) logs (startAt bs vs tickets rows) := by
    refine ⟨by simp [opening,startAt],by simp [opening,logs],?_⟩
    intro i t slot
    obtain ⟨r,atRole,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ slot)
    obtain ⟨_,_,row⟩ := at_role all atRole
    have path := local_path (a := ⟨r.service.loans,r.service.initial,0,
        expected bs vs tickets i,r.service.budget⟩)
      (log := r.service.log) (ms := r.marks) (d := r.service.final) (q := r.service.residual)
      ⟨r.service.observed,r.service.paid,(Bool.and_eq_true_iff.mp row).2⟩
    simpa [opening,startAt,List.getElem?_zipIdx,atRole,finish,Row.entries] using path
  obtain ⟨es,run,recorded⟩ := weave (g := graph bs) h (by
    rw [initial_positions,current_positions]
    exact plan)
  exact ⟨es,run,fun i r atRole => recorded i _ (by simp [logs,atRole])⟩

/-- The entire history of each role is a projection of one run through
    the cut. Its continuation realizes the original results with the
    minimum possible number of further events. -/
def Joint (ps : List Interface) (bs : List Beat) (vs : List (Option Nat))
    (ts : List (Nat × Nat)) (rows : List Row) :=
  let g := graph bs
  let paused := startAt bs vs ts rows
  ∃ past future final,
    Run g (opening bs vs ts rows) past paused ∧ Recorded rows past ∧
    Run g paused future final ∧ front final = g.limit ∧ Done (outcome ps bs vs) final ∧
    future.length = work paused

theorem joint_iff {ps bs vs tickets rows n} (link : linked ps bs)
    (all : aligned ps bs vs tickets n rows)
    (results : (List.range rows.length).all (fun i => (outcome ps bs vs i).isSome)) :
    closed (graph bs) (positions rows) ↔ Joint ps bs vs tickets rows := by
  constructor
  · intro causal
    have feasible := (realizable_iff link all results).mp causal
    obtain ⟨past,path,logs⟩ := reconstruct all feasible.1
    have valid := start_valid link all feasible
    obtain ⟨future,final,tail,done,free⟩ := completion valid
    exact ⟨past,future,final,path,logs,tail,(tail.account valid).1.last done,done,
      by rw [tail.exact_cost valid done,free,Nat.add_zero]⟩
  · rintro ⟨past,future,final,path,_,tail,last,_⟩
    exact (reachable_iff ..).mpr ⟨by simpa [initial_positions,current_positions] using path.schedule,
      by simpa [current_positions,last] using tail.schedule⟩

private theorem Local.location (step : Local a e m b) :
    b.pc + b.cursor.rest.length = a.pc + a.cursor.rest.length := by
  cases step with
  | commit _ _ ok =>
    simp [advance] at ok
    cases rest : a.cursor.rest with
    | nil => simp [poll,rest] at ok
    | cons op ops => simp [(Progress.consumed rest ok.2).1]; omega
  | wait _ _ ok => rw [pending _ _ _ _ _ ok]
  | move ok => simp [advance] at ok; rw [← ok.2]
  | host ok =>
    rename_i ev _
    cases ev <;> simp [advance,bind,Option.bind_eq_some_iff] at ok
    case' admit => replace ok := ok.2
    all_goals obtain ⟨_,_,rfl⟩ := ok; rfl

def retries (rs : List Reply) := (rs.filter fun r => !r.1).length

/-- The linked position is the actual dispatch address. A change of worker
    neither advances the address nor consumes a call. -/
theorem Run.positions (h : Run g xs es ys) (src : xs[i]? = some a) (dst : ys[i]? = some b) :
    b.pc + b.cursor.rest.length = a.pc + a.cursor.rest.length ∧
    b.pc + retries (attempts (events i es)) = a.pc + (attempts (events i es)).length := by
  induction h generalizing a with
  | nil => cases Option.some.inj (src.symm.trans dst); exact ⟨rfl,rfl⟩
  | @cons xs label ys tail zs move _ ih =>
    cases move with
    | @act j r ev m u atJ step _ =>
      by_cases eq : i = j
      · subst j
        cases Option.some.inj (atJ.symm.trans src)
        have now := List.getElem?_set_self (a := u) (List.getElem?_eq_some_iff.mp src).choose
        obtain ⟨len,paid⟩ := ih now dst
        refine ⟨len.trans step.location,?_⟩
        rw [show events i (⟨i,ev,m⟩::tail) = ev :: events i tail by simp [events]]
        cases step with
        | host | move => exact paid
        | commit | wait =>
          simp [attempts,retries] at paid ⊢
          omega
      · have other : (xs.set j u)[i]? = some a := by rw [List.getElem?_set_ne (Ne.symm eq),src]
        simpa [events,eq] using ih other dst

private theorem no_retries (i : Nat) (free : overhead es = 0) :
    retries (attempts (events i es)) = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp [overhead] at free
    have tail := ih free.2
    by_cases eq : i = a.role
    · obtain ⟨j,e,m⟩ := a
      simp only at eq
      subst j
      cases e with
      | host | move => simpa [events,attempts] using tail
      | poll w ok v =>
        cases ok
        · exact (Nat.succ_ne_zero 0 free.1).elim
        simpa [events,attempts,retries] using tail
    simpa [events,eq] using tail

/-- Project any interval of a linked run onto the statically selected
    calls of one participant. The initial bank is reconstructed from the
    actual prefix. Static lookup and dynamic resolution agree on every
    dispatch, and each dispatch pays for a commit or an observed retry. -/
theorem Run.native {ps bs vs tickets n logs past p} {cs : List Native.Call} {bank : Target.Layout}
    (link : linked ps bs) (all : aligned ps bs vs tickets n logs) (port : ps[i]? = some p)
    (layout : bank.valid p.code) (compiled : Native.code (Native.rows i bs) bank = cs.map some)
    (origin : Run (graph bs) (opening bs vs tickets logs) past xs)
    (path : Run (graph bs) xs es ys) :
    let rs := attempts (events i es)
    ∃ a b trace x y, xs[i]? = some a ∧ ys[i]? = some b ∧
      Native.Drive.walk (Native.Drive.resolve (Native.rows i bs) bank) a.pc rs = some trace ∧
      Native.Drive.walk (fun j => cs[j]?) a.pc rs = some trace ∧
      trace.length = rs.length ∧ a.pc + trace.length = b.pc + retries rs ∧
      (overhead es = 0 → a.pc + trace.length = b.pc) ∧
      bank.play (bank.initial p) (attempts (events i past)) = some x ∧
      bank.Represents (erase a.cursor) x ∧ bank.play x rs = some y ∧
      bank.Represents (erase b.cursor) y ∧
      ∀ w, Target.Layout.room w 0 p.code → y.bank.length ≤ w := by
  have size : ps.length = logs.length :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp all).1).1).1
  have idx : i < logs.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp port).choose
  let r := logs[i]
  have slot : logs[i]? = some r := List.getElem?_eq_getElem idx
  obtain ⟨q,atQ,row⟩ := at_role all slot
  cases Option.some.inj (port.symm.trans atQ)
  have initial : r.service.initial = start p :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).1
  have startRole : (opening bs vs tickets logs)[i]? =
      some ⟨r.service.loans,start p,0,expected bs vs tickets i,r.service.budget⟩ := by
    simp [opening,List.getElem?_zipIdx,slot,initial]
  obtain ⟨a,here,_,first,_,_⟩ := origin.replay startRole
  obtain ⟨x,hx,rep⟩ := Target.Layout.replay layout first
  obtain ⟨b,last,exactRun,_,lower⟩ := path.lowered here
  obtain ⟨y,hy,result⟩ := lower bank x rep
  have proj := (projects link (List.mem_zipIdx_iff_getElem?.mpr port)).2
  have len := congrArg List.length ((Native.localCode i bs).trans proj)
  have eq := congrArg List.length compiled
  simp only [Native.code,List.length_map,List.length_zipIdx] at len eq
  have address : a.pc + (erase a.cursor).rest.length = cs.length := by
    simpa [erase,start,← eq,len] using (origin.positions startRole here).1
  obtain ⟨trace,walk,cost⟩ := Native.Drive.cost address exactRun
  refine ⟨a,b,trace,x,y,here,last,by rw [Native.Drive.eraseLookup compiled]; exact walk,walk,
    cost,by rw [cost]; exact (path.positions here last).2.symm,?_,hx,rep,hy,result,?_⟩
  · intro free
    rw [cost,(path.positions here last).2.symm,no_retries i free,Nat.add_zero]
  intro w fits
  rw [result.size]
  exact Target.Layout.optimal layout fits

end Koto.Port.Cut.Match
