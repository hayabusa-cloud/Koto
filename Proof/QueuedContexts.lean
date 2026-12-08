import Proof.ReportCollection
import Proof.BufferCapacity

/-! A failed open comparison can be witnessed by a finite room of
independently checked endpoint programs, starting at the comparison cut. -/
namespace Koto.Link.QueuedReplacement.Contexts
open Koto.Link.Buffered
open Sequence (Action State Value)

private def advertised : Action → List Nat → Option Offer
  | .release _, _ | .close, _ => some .localAction
  | .send v, i :: _ => some (.send i v)
  | .recv _, i :: _ => some (.recv i)
  | _, [] => none

private def payloadOK : Action → Port → Bool
  | .recv t, .recv _ v => decide (t = v.type)
  | _, _ => true

private def portAllows (offer : Option Offer) (a : Action) (p : Port) : Bool :=
  decide (offer = some p.offer) && payloadOK a p

private theorem port_matches (a : Action) (p : Port) (ps : List Nat) :
    (consume a p ps).isSome = portAllows (advertised a ps) a p := by
  cases a <;> cases p <;> cases ps <;> simp [consume,portAllows,advertised,payloadOK,Port.offer]
  all_goals split <;> simp_all

private theorem seq_enabled (a : Action) (tail : Branch.Program) (s : State) (ps : List Nat) (p : Port) :
    (tick ⟨.seq a tail,s,ps⟩ p).isSome = ((consume a p ps).isSome && (a.advance s).isSome) := by
  change ((consume a p ps).bind (fun rest => (a.advance s).bind
    (fun next => some (⟨tail,next,rest⟩ : Endpoint)))).isSome = _
  cases hc : consume a p ps <;> cases hs : a.advance s <;> rfl

/-- The action, peer, payload sort and source state together decide which ports commit. -/
def enabled (v : View) (p : Port) : Bool :=
  match v.frontier with
  | .returned _ => false
  | .offered a => portAllows v.offer a p && (a.advance v.state).isSome

theorem enabled_exact (c : Endpoint) (p : Port) :
    (tick c p).isSome = enabled (view c) p := by
  obtain ⟨pr,s,ps⟩ := c
  cases pr with
  | pure => rfl
  | seq a tail =>
    rw [seq_enabled,port_matches]
    cases a <;> cases ps <;> rfl
  | receive yes no =>
    change (tick ⟨.seq (.recv .bool) (if p.reply.value then yes else no),s,ps⟩ p).isSome = _
    rw [seq_enabled,port_matches]
    cases ps <;> rfl

/-- Both real endpoints commit the word and expose different source views. -/
def Separates (c d : Endpoint) (w : List Port) : Prop :=
  ∃ a b, replayPorts c w = some a ∧ replayPorts d w = some b ∧ view a ≠ view b

theorem common_prefix {w c d} (diff : (replayPorts c w).map view ≠ (replayPorts d w).map view) :
    ∃ u, u.IsPrefix w ∧ Separates c d u := by
  induction w generalizing c d with
  | nil =>
    exact ⟨[], List.prefix_rfl, c, d, rfl, rfl, fun eq => diff (congrArg some eq)⟩
  | cons p ps ih =>
    by_cases head : view c = view d
    · have offered : (tick c p).isSome = (tick d p).isSome := by
        simpa only [enabled_exact] using congrArg (fun v => enabled v p) head
      cases left : tick c p with
      | none =>
        have right : tick d p = none := by cases h : tick d p <;> simp_all
        simp [replayPorts,left,right] at diff
      | some a =>
        cases right : tick d p with
        | none => simp [left,right] at offered
        | some b =>
          have inner : (replayPorts a ps).map view ≠ (replayPorts b ps).map view := by
            simpa [replayPorts,left,right] using diff
          obtain ⟨u,⟨tail,pre⟩,a',b',oa,ob,ne⟩ := ih inner
          exact ⟨p::u, ⟨tail,congrArg (List.cons p) pre⟩, a', b',
            by simp [replayPorts,left,oa], by simp [replayPorts,right,ob], ne⟩
    · exact ⟨[], List.nil_prefix, c, d, rfl, rfl, head⟩

set_option autoImplicit false

/-- All pending values at this test cut are already on the focus role's incoming wires. -/
def initial (r : Nat) (k : Inbox) : Queues := fun edge => if edge.2 = r then k edge.1 else []

/-- Choose distinct legal names for the focus and each communicating partner. -/
def External (n r : Nat) : Port → Prop
  | .localAction => True
  | .send i _ | .recv i _ => i < n ∧ i ≠ r

private def exchange (a b : Nat) (v : Value) : List Turn := [.send a b v, .recv a b v]

/-- A peer receives an outgoing value immediately. It provides a fresh
incoming value only after all already queued values on its wire are used. -/
def chunk (r : Nat) (k : Inbox) : Port → List Turn
  | .localAction => [.localAction r]
  | .send i v => exchange r i v
  | .recv i v => if (k i).isEmpty then exchange i r v else [.recv i r v]

def schedule (r : Nat) (k : Inbox) : List Port → List Turn
  | [] => []
  | p :: ps => chunk r k p ++ schedule r (remaining k p) ps

private theorem drain_append (cap : Capacity) (q : Queues) (h z : List Turn) :
    drain cap q (h ++ z) = (drain cap q h).bind (fun t => drain cap t z) := by
  induction h generalizing q with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append,drain,Option.bind_assoc]
    cases eq : drive cap q e <;> simp [ih]

private def replace (q : Queues) (edge : Route) (xs : List Value) : Queues :=
  fun j => if j = edge then xs else q j

private theorem enqueue (cap : Capacity) (q : Queues) (a b : Nat) (v : Value)
    (space : (q (a,b)).length < cap (a,b)) :
    drive cap q (.send a b v) = some (replace q (a,b) (q (a,b) ++ [v])) := by
  simp [drive, Turn.request,serve, space] <;> rfl

private theorem dequeue (cap : Capacity) (q : Queues) (a b : Nat) (v : Value)
    (tail : List Value) (head : q (a,b) = v :: tail) :
    drive cap q (.recv a b v) = some (replace q (a,b) tail) := by
  simp [drive,Turn.request,serve,head] <;> rfl

private theorem immediate (cap : Capacity) (q : Queues) (a b : Nat) (v : Value)
    (empty : q (a,b) = []) (slot : 0 < cap (a,b)) :
    drain cap q (exchange a b v) = some q := by
  have put := enqueue cap q a b v (by simpa [empty] using slot)
  rw [empty,List.nil_append] at put
  have get := dequeue cap (replace q (a,b) [v]) a b v [] (by simp [replace])
  simp only [exchange,drain,put,get,Option.bind_some,Option.some.injEq]
  funext j
  by_cases h : j = (a,b) <;> simp [replace,h,empty]

private theorem cut_received (r i : Nat) (k : Inbox) (v : Value) :
    replace (initial r k) (i,r) (k i).tail = initial r (remaining k (.recv i v)) := by
  funext edge
  obtain ⟨a,b⟩ := edge
  by_cases x : a = i <;> by_cases y : b = r <;> simp [replace,initial,remaining,x,y]

private theorem chunk_wire (cap : Capacity) (n r : Nat) (k : Inbox) (p : Port)
    (ext : External n r p) (slot : ∀ edge, 0 < cap edge) (ok : permits k p = true) :
    drain cap (initial r k) (chunk r k p) = some (initial r (remaining k p)) := by
  cases p with
  | localAction => rfl
  | send i v =>
    exact immediate cap _ r i v (by simp [initial,ext.2]) (slot _)
  | recv i v =>
    cases h : k i with
    | nil =>
      rw [chunk,h]; simp only [List.isEmpty_nil,↓reduceIte]
      rw [immediate cap _ i r v (by simp [initial,h]) (slot _)]
      apply congrArg some
      funext edge
      obtain ⟨a,b⟩ := edge
      by_cases same : a = i <;> simp [initial,remaining,same,h]
    | cons u us =>
      have val : u = v := by simpa [permits,h] using ok
      subst u
      rw [chunk,h]; simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,drain]
      have get := dequeue cap (initial r k) i r v us (by simp [initial,h])
      rw [get]; apply congrArg some
      simpa only [h,List.tail_cons] using cut_received r i k v

private theorem chunk_view (n r : Nat) (k : Inbox) (p : Port) (ext : External n r p) :
    localWord r (chunk r k p) = [p] := by
  cases p with
  | localAction => simp [chunk,localWord,Turn.view,Turn.actor,Turn.port]
  | send i v => simp [chunk,exchange,localWord,Turn.view,Turn.actor,Turn.port,Ne.symm ext.2]
  | recv i v =>
    by_cases empty : (k i).isEmpty <;>
      simp [chunk,empty,exchange,localWord,Turn.view,Turn.actor,Turn.port,Ne.symm ext.2]

private theorem chunk_legal (n r : Nat) (here : r < n) (k : Inbox) (p : Port)
    (ext : External n r p) : (chunk r k p).all (Turn.legal n) = true := by
  cases p with
  | localAction => simp [chunk,Turn.legal,here]
  | send i v => simp [chunk,exchange,Turn.legal,here,ext.1,Ne.symm ext.2]
  | recv i v =>
    by_cases empty : (k i).isEmpty <;> simp [chunk,empty,exchange,Turn.legal,here,ext.1,ext.2]

private theorem chunk_local (r : Nat) (k : Inbox) (p : Port) (j : Nat) (other : j ≠ r) :
    Port.localAction ∉ localWord j (chunk r k p) := by
  cases p with
  | localAction => simp [chunk,localWord,Turn.view,Turn.actor,other]
  | send i v =>
    by_cases same : j = i <;> by_cases ir : i = r <;> simp_all [chunk,exchange,localWord,Turn.view,Turn.actor,Turn.port]
  | recv i v =>
    by_cases same : j = i <;> by_cases ir : i = r <;> by_cases empty : (k i).isEmpty <;>
      simp_all [chunk,exchange,localWord,Turn.view,Turn.actor,Turn.port]

theorem scheduled (n r : Nat) (here : r < n) (cap : Capacity) (slot : ∀ edge, 0 < cap edge)
    (k : Inbox) (w : List Port) (names : ∀ p ∈ w, External n r p) (ok : Admits k w) :
    let h := schedule r k w
    h.all (Turn.legal n) = true ∧ (drain cap (initial r k) h).isSome ∧
      localWord r h = w ∧ ∀ j, j ≠ r → Port.localAction ∉ localWord j h := by
  induction w generalizing k with
  | nil => simp [schedule,drain,localWord]
  | cons p ps ih =>
    have ext := names p (by simp)
    obtain ⟨legal,wire,proj,only⟩ := ih (remaining k p) (fun z mem => names z (by simp [mem])) ok.2
    have word (j : Nat) : localWord j (schedule r k (p::ps)) =
        localWord j (chunk r k p) ++ localWord j (schedule r (remaining k p) ps) := by
      simp [schedule,localWord,List.filterMap_append]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [schedule,List.all_append,chunk_legal n r here k p ext] using legal
    · simpa [schedule,drain_append,chunk_wire cap n r k p ext slot ok.1] using wire
    · rw [word,chunk_view n r k p ext,proj,List.singleton_append]
    · intro j other
      rw [word,List.mem_append]
      exact fun h => h.elim (chunk_local r k p j other) (only j other)

/-- A zero-capacity empty wire cannot feed even a single open receive. -/
example (a b : Nat) (v : Value) :
    drain (fun _ => 0) (fun _ => []) (exchange a b v) = none := by
  simp [exchange,drain,drive,Turn.request,serve]



/-- A test peer sends the specified constants, receives at their declared
payload types, then closes its session and returns Unit. -/
private def protocol : List Port → Sequence.Session
  | [] => .end
  | .localAction :: ps => protocol ps
  | .send _ v :: ps => .send v.type (protocol ps)
  | .recv _ v :: ps => .recv v.type (protocol ps)

private def actions : List Port → Branch.Program
  | [] => .seq .close (.pure .unit)
  | .localAction :: ps => actions ps
  | .send _ v :: ps => .seq (.send v) (actions ps)
  | .recv _ v :: ps => .seq (.recv v.type) (actions ps)

private def wiring : List Port → List Nat
  | [] => []
  | .localAction :: ps => wiring ps
  | .send i _ :: ps | .recv i _ :: ps => i :: wiring ps

def tester (w : List Port) : Endpoint := ⟨actions w,⟨[],some (protocol w)⟩,wiring w⟩

def closed : Sequence.Result := ⟨.unit,⟨[],none⟩⟩

theorem tester_checked (w : List Port) :
    Branch.check (tester w).program (tester w).state = some closed := by
  apply Branch.check_iff.mpr
  refine ⟨by simp [tester,Sequence.State.WF],?_⟩
  induction w with
  | nil => exact .seq .close .pure
  | cons p ps ih =>
    cases p with
    | localAction => exact ih
    | send i v => exact .seq .send ih
    | recv i v => exact .seq .recv ih

private theorem tester_tick (p : Port) (w : List Port) (wire : p ≠ .localAction) :
    tick (tester (p::w)) p = some (tester w) := by
  cases p with
  | localAction => contradiction
  | send i v =>
    change ((consume (.send v) (.send i v) (i :: wiring w)).bind fun peers =>
      ((Sequence.Action.send v).advance ⟨[],some (.send v.type (protocol w))⟩).bind fun state =>
        some (⟨actions w,state,peers⟩ : Endpoint)) = some (tester w)
    simp [consume,Sequence.Action.advance,tester]
  | recv i v =>
    change ((consume (.recv v.type) (.recv i v) (i :: wiring w)).bind fun peers =>
      ((Sequence.Action.recv v.type).advance ⟨[],some (.recv v.type (protocol w))⟩).bind fun state =>
        some (⟨actions w,state,peers⟩ : Endpoint)) = some (tester w)
    simp [consume,Sequence.Action.advance,tester]

theorem tester_replays (w : List Port) (wire : Port.localAction ∉ w) :
    replayPorts (tester w) w = some (tester []) := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    have ne : p ≠ .localAction := fun h => wire (h ▸ List.mem_cons.mpr (Or.inl rfl))
    have tail : Port.localAction ∉ ps := fun mem => wire (List.mem_cons_of_mem p mem)
    simpa only [replayPorts,tester_tick p ps ne,Option.bind_some] using ih tail

def plug {n : Nat} (r : Fin n) (context : Fin n → Endpoint) (c : Endpoint) (q : Queues) :
    Room n := ⟨fun i => if i = r then c else context i,q⟩

/-- At a fixed installation cut the same independently checked peer programs
realize the same experiment against either role. Their source sessions
can all close; the distinguishing observation is at the stated prefix. -/
theorem realizes {n : Nat} (r : Fin n) (cap : Capacity) (slot : ∀ edge, 0 < cap edge)
    (k : Inbox) (w : List Port) (names : ∀ p ∈ w, External n r p) (ok : Admits k w) :
    ∃ (h : List Turn) (ctx : Fin n → Endpoint) (after : Queues),
      localWord r h = w ∧
      (∀ i, Branch.check (ctx i).program (ctx i).state = some closed) ∧
      ∀ c d, replayPorts c w = some d →
        Buffered.Run cap (plug r ctx c (initial r k)) h (plug r (fun _ => tester []) d after) := by
  let h := schedule r k w
  obtain ⟨legal,wire,proj,locals⟩ := scheduled n r r.isLt cap slot k w names ok
  obtain ⟨after,queued⟩ := Option.isSome_iff_exists.mp wire
  refine ⟨h,fun i => tester (localWord i h),after,proj,fun i => tester_checked _,?_⟩
  intro c d ran
  apply (Buffered.run_iff ..).mpr
  refine ⟨legal,queued,?_⟩
  intro i
  by_cases focus : i = r
  · subst i; simpa [plug,h,proj] using ran
  · have other : i.val ≠ r.val := fun eq => focus (Fin.ext eq)
    simpa [plug,focus] using tester_replays (localWord i h) (locals i other)

private theorem allowed_prefix {k : Inbox} {u w : List Port} (pre : u.IsPrefix w)
    (allowed : Admits k w) : Admits k u := by
  obtain ⟨tail,rfl⟩ := pre
  induction u generalizing k with
  | nil => trivial
  | cons p ps ih => exact ⟨allowed.1,ih allowed.2⟩

/-- A failed open comparison has a common prefix observable in a single
pair of bounded rooms with exactly the same typed surrounding roles. -/
theorem separating_rooms {n : Nat} (r : Fin n) (cap : Capacity) (slot : ∀ edge, 0 < cap edge)
    (k : Inbox) (c d : Endpoint) (w : List Port) (bad : distinguish k c d = some w)
    (names : ∀ p ∈ w, External n r p) :
    ∃ (ctx : Fin n → Endpoint) (h : List Turn) (after : Queues) (a b : Endpoint),
      (localWord r h).IsPrefix w ∧
      (∀ i, Branch.check (ctx i).program (ctx i).state = some closed) ∧
      Buffered.Run cap (plug r ctx c (initial r k)) h (plug r (fun _ => tester []) a after) ∧
      Buffered.Run cap (plug r ctx d (initial r k)) h (plug r (fun _ => tester []) b after) ∧
      view a ≠ view b := by
  have allowed := witness_admitted bad
  have diff := distinguishes bad
  rw [observe_replay allowed,observe_replay allowed] at diff
  obtain ⟨u,pre,a,b,left,right,ne⟩ := common_prefix diff
  obtain ⟨h,ctx,q,atFocus,typed,runs⟩ := realizes r cap slot k u
    (fun p mem => names p (pre.subset mem)) (allowed_prefix pre allowed)
  exact ⟨ctx,h,q,a,b,atFocus ▸ pre,typed,runs c a left,runs d b right,ne⟩



/-- Named queues at a physical cut have a distinct sender and recipient in
the room. The room can have arbitrary other traffic and arbitrary capacities. -/
def Placed (n : Nat) (q : Queues) : Prop :=
  ∀ a b, q (a,b) ≠ [] → a < n ∧ b < n ∧ a ≠ b

/-- Compare the two installed roles after every common schedule, with any
independently source-checked surrounding roles and any queues extending
the published evidence. -/
def Contextual (k : Inbox) (c d : Endpoint) : Prop :=
  ∀ (n : Nat) (r : Fin n) (cap : Capacity) (q : Queues),
    Fits cap q → Placed n q → (∀ j, (k j).IsPrefix (q (j,r))) →
    ∀ ctx : Fin n → Endpoint,
      (∀ i, i ≠ r → ∃ result, Branch.check (ctx i).program (ctx i).state = some result) →
      ∀ (h : List Turn) (s t : Room n),
        Buffered.Run cap (plug r ctx c q) h s → Buffered.Run cap (plug r ctx d q) h t →
          view (s.roles r) = view (t.roles r)

private def freshName : List Port → Nat
  | [] => 0
  | .localAction :: ps => freshName ps
  | .send i _ :: ps | .recv i _ :: ps => max (i+1) (freshName ps)

private theorem external_fresh (w : List Port) (r : Nat) (bound : freshName w ≤ r) :
    ∀ p ∈ w, External (r+1) r p := by
  induction w with
  | nil => simp
  | cons p ps ih =>
    cases p with
    | localAction =>
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · subst z; trivial
      · exact ih bound z h
    | send i v | recv i v =>
      simp only [freshName,Nat.max_le] at bound
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · subst z; exact ⟨by omega,by omega⟩
      · exact ih bound.2 z h

private theorem outside (s : Collection.Snapshot) (i : Nat) (large : s.length ≤ i) :
    Collection.queue s i = [] := by
  induction s generalizing i with
  | nil => rfl
  | cons xs rest ih =>
    cases i with
    | zero => simp at large
    | succ i => exact ih i (by simpa using large)

/-- The open check is exact for all such finite rooms. The construction chooses a fresh
role name, retains the incoming queues and gives each empty route one
slot. The same test peers run against both candidates. -/
theorem contextual_iff (snapshot : Collection.Snapshot) (c d : Endpoint) :
    Equivalent (Collection.queue snapshot) c d ↔
      Contextual (Collection.queue snapshot) c d := by
  let k := Collection.queue snapshot
  constructor
  · intro agree n r cap q _ _ known ctx _ h s t left right
    obtain ⟨_,wire,roles⟩ := (Buffered.run_iff ..).mp left
    obtain ⟨_,_,others⟩ := (Buffered.run_iff ..).mp right
    have common := agree (localWord r h)
    change observe k c (localWord r h) = observe k d (localWord r h) at common
    have admissible := admits_run wire r k known
    have lc : replayPorts c (localWord r h) = some (s.roles r) := by simpa [plug] using roles r
    have rc : replayPorts d (localWord r h) = some (t.roles r) := by simpa [plug] using others r
    exact Option.some.inj (by simpa only [observe_replay admissible,lc,rc,Option.map_some] using common)
  · intro all
    apply indistinguishable_iff.mp
    cases found : distinguish k c d with
    | none => rfl
    | some w =>
      let focus := max (freshName w) snapshot.length
      let r : Fin (focus+1) := ⟨focus,by omega⟩
      let q := initial focus k
      let cap : Capacity := fun edge => max 1 (q edge).length
      have positive : ∀ edge, 0 < cap edge :=
        fun edge => Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)
      have fit : Fits cap q := fun _ => Nat.le_max_right _ _
      have placed : Placed (focus+1) q := by
        intro a b occupied
        by_cases target : b = focus
        · subst b
          have nonempty : k a ≠ [] := by simpa [q,initial] using occupied
          have small : a < snapshot.length := Nat.lt_of_not_ge
            (fun outsideRange => nonempty (outside snapshot a outsideRange))
          have bound : snapshot.length ≤ focus := Nat.le_max_right ..
          exact ⟨by omega,by omega,by omega⟩
        · exact False.elim (occupied (by simp [q,initial,target]))
      have known (j : Nat) : (k j).IsPrefix (q (j,r.val)) := by simp [q,initial,r,List.prefix_rfl]
      obtain ⟨ctx,h,t,a,b,_,typed,left,right,ne⟩ := separating_rooms r cap positive k c d w
        found (external_fresh w focus (Nat.le_max_left ..))
      have eq := all (focus+1) r cap q fit placed known ctx
        (fun i _ => ⟨closed,typed i⟩) h _ _ left right
      exact False.elim (ne (by simpa [plug] using eq))

end Koto.Link.QueuedReplacement.Contexts
