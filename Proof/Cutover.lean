import Proof.LoanFrontier

/-! Worker replacement at a surviving physical custodian. Physical reports
    are correlated at ingress. A worker can lose a reply, retry, or be replaced
    while those reports continue to arrive. -/
namespace Koto.Cutover

open BranchExecution (Event)
open Lifetime (Loans Key)

structure State where
  endpoint : BranchExecution.State
  ticket : Nat
  deriving DecidableEq

inductive Packet where
  | take
  | host (event : Lifetime.Event)
  | poll (ticket : Nat) (action : Sequence.Action) (reply : Branch.Reply)

/-- The optional output records an accepted event of the physical machine.
    A refused proposal has performed no host action. Every accepted poll,
    including a noncommitting observation, spends its ticket. -/
def deliver (loans : Loans) (s : State) : Packet → Option (State × Option Event)
  | .take => some (⟨s.endpoint,s.ticket+1⟩,none)
  | .host h => (BranchExecution.advance loans s.endpoint (.host h)).map
      (fun next => (⟨next,s.ticket⟩,some (.host h)))
  | .poll t a reply =>
    if t < s.ticket then some (s,none)
    else if t = s.ticket then
      match BranchExecution.advance loans s.endpoint (.poll a reply) with
      | none => some (s,none)
      | some next => some (⟨next,s.ticket+1⟩,some (.poll a reply))
    else none

inductive Run (loans : Loans) : State → List Packet → List Event → State → Prop where
  | nil : Run loans s [] [] s
  | cons (one : deliver loans s packet = some (mid,out))
      (rest : Run loans mid packets events last) :
      Run loans s (packet :: packets) (out.toList ++ events) last

private theorem one_step (one : deliver loans s packet = some (mid,out)) :
    BranchExecution.Run loans s.endpoint out.toList mid.endpoint ∧ s.ticket ≤ mid.ticket := by
  cases packet with
  | take =>
    simp only [deliver,Option.some.injEq,Prod.mk.injEq] at one
    obtain ⟨rfl,rfl⟩ := one
    exact ⟨.nil,Nat.le_succ _⟩
  | host h =>
    obtain ⟨next,ok,eq⟩ := Option.map_eq_some_iff.mp one
    cases eq
    exact ⟨.cons (BranchExecution.advance_iff.mp ok) .nil,Nat.le_refl _⟩
  | poll t a reply =>
    simp only [deliver] at one
    split at one
    · cases one; exact ⟨.nil,Nat.le_refl _⟩
    · split at one
      · split at one
        · cases one; exact ⟨.nil,Nat.le_refl _⟩
        · rename_i next ok
          cases one
          exact ⟨.cons (BranchExecution.advance_iff.mp ok) .nil,Nat.le_succ _⟩
      · contradiction

private theorem append (a : BranchExecution.Run loans s xs mid) (b : BranchExecution.Run loans mid ys last) :
    BranchExecution.Run loans s (xs ++ ys) last := by
  induction a with
  | nil => exact b
  | cons one _ ih => exact .cons one (ih b)

theorem projection (run : Run loans start packets events last) :
    BranchExecution.Run loans start.endpoint events last.endpoint ∧ start.ticket ≤ last.ticket := by
  induction run with
  | nil => exact ⟨.nil,Nat.le_refl _⟩
  | cons one _ ih =>
    have ⟨step,mono⟩ := one_step one
    exact ⟨append step ih.1,Nat.le_trans mono ih.2⟩

/-- Every physical run can change workers before every event. -/
theorem complete (run : BranchExecution.Run loans start es last) (ticket : Nat) :
    ∃ packets final, Run loans ⟨start,ticket⟩ packets es ⟨last,final⟩ := by
  induction run generalizing ticket with
  | nil => exact ⟨[],ticket,.nil⟩
  | @cons s e mid rest last step _ ih =>
    have ok := BranchExecution.advance_iff.mpr step
    cases e with
    | host h =>
      obtain ⟨ps,t,tail⟩ := ih (ticket+1)
      refine ⟨.take :: .host h :: ps,t, .cons (out:=none) rfl ?_⟩
      exact .cons (out:=some (.host h)) (by simp [deliver,ok]) tail
    | poll a r =>
      obtain ⟨ps,t,tail⟩ := ih (ticket+2)
      refine ⟨.take :: .poll (ticket+1) a r :: ps,t,.cons (out:=none) rfl ?_⟩
      exact .cons (out:=some (.poll a r)) (by simp [deliver,ok]) tail

theorem spent (stale : t < s.ticket) (run : Run loans s packets events last) :
    deliver loans last (.poll t a r) = some (last,none) := by
  simp [deliver,Nat.lt_of_lt_of_le stale (projection run).2]

theorem lost_reply (ok : BranchExecution.advance loans s.endpoint (.poll a r) = some next)
    (run : Run loans ⟨next,s.ticket+1⟩ packets events last) :
    deliver loans s (.poll s.ticket a r) = some (⟨next,s.ticket+1⟩,some (.poll a r)) ∧
    deliver loans last (.poll s.ticket a r) = some (last,none) :=
  ⟨by simp [deliver,ok],spent (Nat.lt_succ_self _) run⟩

/-- At a grant, the actual state includes every host report linearized before
    it. The existing projected loan table then checks every later admitted
    event, including fresh admissions and further worker replacements. -/
theorem recovery (before : Run loans first xs past cut)
    (after : Run loans ⟨cut.endpoint,cut.ticket+1⟩ ys future last) :
    BranchExecution.execute loans first.endpoint (past ++ future) = some last.endpoint ∧
    BranchExecution.execute
      (LoanFrontier.install (LoanFrontier.snapshot loans cut.endpoint) cut.endpoint.lifetime.issued loans)
      cut.endpoint future = some last.endpoint := by
  have pre := (projection before).1
  have post := (projection after).1
  exact ⟨BranchExecution.execute_iff.mpr (append pre post),
    (LoanFrontier.snapshot_execution _ _ _).trans (BranchExecution.execute_iff.mpr post)⟩

/-- Ingress refers to the physical trace. A worker may refer to a poll there
    or supply its proposed action and reply directly. -/
inductive Command where
  | take
  | takeDrained
  | host (index : Nat)
  | poll (ticket index : Nat)
  | offer (ticket : Nat) (action : Sequence.Action) (reply : Branch.Reply)
  deriving DecidableEq

def Command.resolve (events : List Event) : Command → Option (Packet × Option Nat)
  | .take | .takeDrained => some (.take,none)
  | .offer t a r => some (.poll t a r,none)
  | .host i => match events[i]? with
    | some (.host e) => some (.host e,some i)
    | _ => none
  | .poll t i => match events[i]? with
    | some (.poll a r) => some (.poll t a r,some i)
    | _ => none

structure Counts where
  grants : Nat := 0
  stale : Nat := 0
  refused : Nat := 0
  deriving DecidableEq

/-- An ordinary grant retains its reachable I/O custodian. Detaching from that
    custodian requires a terminal report for every admitted request. -/
def Command.permitted (c : Command) (s : State) : Bool :=
  match c with
  | .takeDrained => s.endpoint.lifetime.live.isEmpty
  | _ => true

private def unrecorded (n : Counts) (ticket : Nat) : Packet → Counts
  | .take => {n with grants := n.grants+1}
  | .poll t _ _ => if t < ticket then {n with stale := n.stale+1} else {n with refused := n.refused+1}
  | .host _ => n

/-- The checker also requires that every accepted event occur at its own
    original input position. Equal-valued events retain distinct positions. -/
def replay (loans : Loans) (events : List Event) (s : State) (pos : Nat) (counts : Counts) :
    List Command → Option (State × Nat × Counts)
  | [] => some (s,pos,counts)
  | c :: cs => if c.permitted s then do
    let (packet,index) ← c.resolve events
    let (mid,out) ← deliver loans s packet
    match out with
    | none => replay loans events mid pos (unrecorded counts s.ticket packet) cs
    | some e =>
      if index.getD pos = pos ∧ events[pos]? = some e then replay loans events mid (pos+1) counts cs
      else none
    else none

/-- The two kinds of grant have identical effects on a drained cut. With a
    live request, the detached grant is rejected before consuming its ticket. -/
theorem take_drained (loans : Loans) (events : List Event) (s : State) (pos : Nat)
    (counts : Counts) (cs : List Command) :
    replay loans events s pos counts (.takeDrained :: cs) =
      if s.endpoint.lifetime.live.isEmpty then replay loans events s pos counts (.take :: cs)
      else none := by
  cases h : s.endpoint.lifetime.live.isEmpty <;> simp [replay, Command.permitted, Command.resolve, h]

def decodePackets (events : List Event) : List Command → Option (List Packet)
  | [] => some []
  | c::cs => do
    let (p,_) ← c.resolve events
    let ps ← decodePackets events cs
    return p::ps

private theorem replay_run (ok : replay loans events s pos counts cs = some (last,stop,totals)) :
    ∃ ps es, decodePackets events cs = some ps ∧ Run loans s ps es last ∧
      events.drop pos = es ++ events.drop stop ∧ pos ≤ stop := by
  induction cs generalizing s pos counts with
  | nil =>
    cases ok
    exact ⟨[],[],rfl,.nil,rfl,Nat.le_refl _⟩
  | cons c cs ih =>
    have allowed : c.permitted s = true := by
      cases h : c.permitted s <;> simp_all [replay]
    cases cmd : c.resolve events with
    | none => simp [replay,allowed,cmd] at ok
    | some pair =>
      rcases pair with ⟨packet,i⟩
      cases step : deliver loans s packet with
      | none => simp [replay,allowed,cmd,step] at ok
      | some value =>
        rcases value with ⟨mid,out⟩
        cases out with
        | none =>
          obtain ⟨ps,es,dec,run,eq,bound⟩ := ih (by simpa [replay,allowed,cmd,step] using ok)
          exact ⟨packet::ps,es,by simp [decodePackets,cmd,dec],.cons (out:=none) step run,eq,bound⟩
        | some e =>
          by_cases h : i.getD pos = pos ∧ events[pos]? = some e
          · have tail : replay loans events mid (pos+1) counts cs = some (last,stop,totals) := by
              simpa [replay,allowed,cmd,step,h] using ok
            obtain ⟨ps,es,dec,run,eq,bound⟩ := ih tail
            obtain ⟨idx,val⟩ := List.getElem?_eq_some_iff.mp h.2
            refine ⟨packet::ps,e::es,by simp [decodePackets,cmd,dec],.cons (out:=some e) step run,?_,by omega⟩
            rw [List.drop_eq_getElem_cons idx,val,eq,List.cons_append]
          · simp [replay,allowed,cmd,step,h] at ok

private theorem command_step (one : deliver loans s pkt = some (mid,out))
    (recorded : ∀ e, out = some e → events[pos]? = some e) :
    ∃ (c : Command) (i : Option Nat), c.permitted s = true ∧
      c.resolve events = some (pkt,i) ∧ i.getD pos = pos := by
  cases pkt with
  | take => exact ⟨.take,none,rfl,rfl,rfl⟩
  | poll t a r => exact ⟨.offer t a r,none,rfl,rfl,rfl⟩
  | host h =>
    obtain ⟨next,_,eq⟩ := Option.map_eq_some_iff.mp one
    cases eq
    exact ⟨.host pos,some pos,rfl,by simp [Command.resolve,recorded _ rfl],rfl⟩

/-- Every finite packet run can be represented as a command trace, even if
    its final proposal is refused and its action never occurs in the log. -/
theorem represent (run : Run loans s packets events last) (before after : List Event) (counts : Counts) :
    ∃ commands totals, replay loans (before ++ events ++ after) s before.length counts commands =
      some (last,before.length+events.length,totals) ∧
      decodePackets (before ++ events ++ after) commands = some packets := by
  induction run generalizing before counts with
  | nil => exact ⟨[],counts,by simp [replay],rfl⟩
  | @cons s pkt mid out packets events last one _ ih =>
    cases out with
    | none =>
      let es := before ++ events ++ after
      obtain ⟨cmd,i,allowed,resolve,_⟩ := command_step (events:=es) (pos:=before.length)
        one (by simp)
      obtain ⟨cs,c,tail,decoded⟩ := ih before (unrecorded counts s.ticket pkt)
      change replay loans es mid _ _ cs = _ at tail
      change decodePackets es cs = _ at decoded
      refine ⟨cmd::cs,c,?_,?_⟩
      · change replay loans es s _ _ (cmd::cs) = _
        simpa [replay,allowed,resolve,one] using tail
      · change decodePackets es (cmd::cs) = _
        simp [decodePackets,resolve,decoded]
    | some e =>
      let es := before ++ (e::events) ++ after
      have head : es[before.length]? = some e := by simp [es,List.append_assoc]
      obtain ⟨cmd,i,allowed,resolve,idx⟩ := command_step (events:=es) (pos:=before.length)
        one (fun _ eq => by cases eq; exact head)
      obtain ⟨cs,c,tail,decoded⟩ := ih (before++[e]) counts
      have next : replay loans es mid (before.length+1) counts cs =
          some (last,before.length+1+events.length,c) := by
        simpa [es,List.append_assoc] using tail
      have dec : decodePackets es cs = some packets := by simpa [es,List.append_assoc] using decoded
      refine ⟨cmd::cs,c,?_,?_⟩
      · change replay loans es s before.length counts (cmd::cs) = _
        simpa [replay,allowed,resolve,one,head,idx,Nat.add_assoc,Nat.add_comm 1] using next
      · change decodePackets es (cmd::cs) = some _
        simp [decodePackets,resolve,dec]

theorem checked_packets (ok : replay loans es ⟨start,0⟩ 0 {} cs = some (last,es.length,totals)) :
    ∃ packets, decodePackets es cs = some packets ∧ Run loans ⟨start,0⟩ packets es last ∧
      BranchExecution.execute loans start es = some last.endpoint := by
  obtain ⟨ps,out,dec,run,same,_⟩ := replay_run ok
  simp only [List.drop_zero,List.drop_length,List.append_nil] at same
  subst out
  exact ⟨ps,dec,run,BranchExecution.execute_iff.mpr (projection run).1⟩

theorem checked (ok : replay loans es ⟨start,0⟩ 0 {} cs = some (last,es.length,totals)) :
    ∃ packets, Run loans ⟨start,0⟩ packets es last ∧
      BranchExecution.execute loans start es = some last.endpoint := by
  obtain ⟨ps,_,run,physical⟩ := checked_packets ok
  exact ⟨ps,run,physical⟩

/-- Two individually enabled operations can both commit in either order,
    with the same final state, precisely when the new loan excludes the
    released handle. Both serializations reject an overlapping pair. -/
theorem admission_release (loans : Loans) (l : Lifetime.State) (s : Sequence.State)
    (p : Branch.Program) (q : Key) (r : Sequence.Resource) (progress : Nat) (value : Bool)
    (owned : r ∈ s.owned) (unretired : r ∉ l.retired) (clear : Lifetime.Clear loans l r)
    (fresh : q ∉ l.issued) (backed : loans q ⊆ s.owned)
    (available : ∀ b ∈ loans q, b ∉ l.retired) :
    let st : BranchExecution.State := ⟨⟨.seq (.release r) p,s⟩,l⟩
    let admit : Event := .host (.admit q)
    let release : Event := .poll (.release r) ⟨⟨progress,.ok⟩,value⟩
    let a := BranchExecution.execute loans st [admit,release]
    let b := BranchExecution.execute loans st [release,admit]
    a = b ∧ (a.isSome = true ↔ r ∉ loans q) := by
  let add (x : Lifetime.State) := {x with issued:=q::x.issued, live:=q::x.live}
  let retire (x : Lifetime.State) := {x with retired:=r::x.retired}
  let rest := {s with owned:=s.owned.erase r}
  let offer : Branch.Program := .seq (.release r) p
  let a : Event := .host (.admit q)
  let b : Event := .poll (.release r) ⟨⟨progress,.ok⟩,value⟩
  have insert : BranchExecution.advance loans ⟨⟨offer,s⟩,l⟩ a = some ⟨⟨offer,s⟩,add l⟩ :=
    BranchExecution.advance_iff.mpr (.host backed (.admit fresh available))
  have remove : BranchExecution.advance loans ⟨⟨offer,s⟩,l⟩ b = some ⟨⟨p,rest⟩,retire l⟩ :=
    BranchExecution.advance_iff.mpr (.commit (.release owned) (.release clear unretired))
  change BranchExecution.execute loans ⟨⟨offer,s⟩,l⟩ [a,b] = BranchExecution.execute loans ⟨⟨offer,s⟩,l⟩ [b,a] ∧
    ((BranchExecution.execute loans ⟨⟨offer,s⟩,l⟩ [a,b]).isSome = true ↔ r ∉ loans q)
  by_cases hit : r ∈ loans q
  · have block : BranchExecution.advance loans ⟨⟨offer,s⟩,add l⟩ b = none := by
      cases yes : BranchExecution.advance loans ⟨⟨offer,s⟩,add l⟩ b with
      | none => rfl
      | some next => exact False.elim ((BranchExecution.source_release_clear (BranchExecution.advance_iff.mp yes)) q List.mem_cons_self hit)
    have busy : BranchExecution.advance loans ⟨⟨p,rest⟩,retire l⟩ a = none := by
      have bad : ¬(q ∉ (retire l).issued ∧ ∀ j ∈ loans q, j ∉ (retire l).retired) :=
        fun h => h.2 r hit List.mem_cons_self
      unfold a
      simp only [BranchExecution.advance,Lifetime.advance,ite_eq_right bad,Option.map_none]
      split <;> rfl
    simp only [BranchExecution.execute,insert,remove,Option.bind_some,block,busy,Option.bind_none]
    exact ⟨trivial,fun h => by contradiction,fun no => (no hit).elim⟩
  · have clean : Lifetime.Clear loans (add l) r := by
      intro k m
      rcases List.mem_cons.mp m with rfl|mem
      · exact hit
      · exact clear k mem
    have eraseThen : BranchExecution.advance loans ⟨⟨offer,s⟩,add l⟩ b = some ⟨⟨p,rest⟩,retire (add l)⟩ :=
      BranchExecution.advance_iff.mpr (.commit (.release owned) (.release clean unretired))
    have owned' : loans q ⊆ rest.owned := by
      intro j m
      have different : j ≠ r := fun eq => hit (eq ▸ m)
      exact (List.mem_erase_of_ne different).mpr (backed m)
    have free' : ∀ j ∈ loans q, j ∉ (retire l).retired := by
      intro j m h
      rcases List.mem_cons.mp h with rfl | old
      · exact hit m
      · exact available j m old
    have addThen : BranchExecution.advance loans ⟨⟨p,rest⟩,retire l⟩ a = some ⟨⟨p,rest⟩,add (retire l)⟩ :=
      BranchExecution.advance_iff.mpr (.host owned' (.admit fresh free'))
    simp only [BranchExecution.execute,insert,remove,Option.bind_some,eraseThen,addThen]
    exact ⟨rfl,fun _ => hit,fun _ => rfl⟩

/-- Even a reported wait with progress has no source or lifetime state change.
    A worker recovering just those states cannot tell whether it was counted. -/
theorem wait_ambiguity (loans : Loans) (l : Lifetime.State) (s : Sequence.State) (p : Branch.Program)
    (a : Sequence.Action) (progress : Nat) :
    let start : BranchExecution.State := ⟨⟨.seq a p,s⟩,l⟩
    let e : Event := .poll a ⟨⟨progress,.wouldBlock⟩,false⟩
    BranchExecution.execute loans start [] = some start ∧
    BranchExecution.execute loans start [e] = some start ∧
    deliver loans ⟨start,0⟩ (.poll 0 a ⟨⟨progress,.wouldBlock⟩,false⟩) =
      some (⟨start,1⟩,some e) := by
  simp [BranchExecution.execute,BranchExecution.advance,deliver]

def waits (a : Sequence.Action) (r : Branch.Reply) (t : Nat) : Nat → List Packet
  | 0 => []
  | n+1 => .poll t a r :: waits a r (t+1) n

theorem wait_prefix (st : BranchExecution.State)
    (ready : BranchExecution.advance loans st (.poll a r) = some st) (t n : Nat) :
    Run loans ⟨st,t⟩ (waits a r t n) (List.replicate n (.poll a r)) ⟨st,t+n⟩ := by
  induction n generalizing t with
  | zero => exact .nil
  | succ n ih =>
    rw [waits,List.replicate_succ]
    have tail := ih (t+1)
    rw [show t+1+n = t+(n+1) by omega] at tail
    exact .cons (out:=some (.poll a r)) (by simp [deliver,ready]) tail

def emitted (loans : Loans) (s : State) (pkt : Packet) :=
  ((deliver loans s pkt).bind (fun out => out.2)).isSome

/-- Arbitrarily old authentic retries force an unbounded family of
    distinguishable recovery states when repeated polls are observable.
    The probe only presents a ticket already issued in both histories. -/
theorem ticket_information (st : BranchExecution.State)
    (ready : BranchExecution.advance loans st (.poll a r) = some st)
    (code : Fin (n+1) → α)
    (answers : ∀ i j, code i = code j → ∀ t : Nat, t ≤ i.val → t ≤ j.val →
      emitted loans ⟨st,i.val⟩ (.poll t a r) = emitted loans ⟨st,j.val⟩ (.poll t a r)) :
    ∀ i j, code i = code j → i = j := by
  intro i j eq
  have apart (x y : Fin (n+1)) (same : code x = code y) (lt : x.val < y.val) : False := by
    have test := answers x y same x.val (Nat.le_refl _) (Nat.le_of_lt lt)
    simp [emitted,deliver,lt,ready] at test
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (apart j i eq.symm)) (Nat.le_of_not_gt (apart i j eq))

end Koto.Cutover
