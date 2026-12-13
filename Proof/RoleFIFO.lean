import Proof.RoleNetwork
import Proof.BufferPlacement

/-! One role turn determines queue capacity even when future payloads and
    entry addresses never repeat together. One slot holds one wire bit. -/
namespace Koto.Role.FIFO
open Link Link.Buffered
open Sequence (Session Value)
open Branch (Code)
open EndpointTarget (actionTag Row)

abbrev Slot := Bool × Nat

def marker : Slot → Port
  | (true, peer) => .send peer .unit
  | (false, peer) => .recv peer .unit

private def program : List Slot → Branch.Program
  | [] => .pure .unit
  | (true, _) :: more => .seq (.send .unit) (program more)
  | (false, _) :: more => .seq (.recv .unit) (program more)

private def session : List Slot → Session
  | [] => .end
  | (true, _) :: more => .send .unit (session more)
  | (false, _) :: more => .recv .unit (session more)

/-- Reentry in a role is return from the finite capacity calculation. -/
def frame (xs : List Slot) : Endpoint :=
  ⟨program xs, ⟨[], some (session xs)⟩, xs.map Prod.snd⟩

private theorem seq_tick (a : Sequence.Action) (tail : Branch.Program)
    (s : Sequence.State) (peers : List Nat) (p : Port) :
    tick ⟨.seq a tail,s,peers⟩ p =
      (do
        let rest ← consume a p peers
        let t ← a.advance s
        return ⟨tail,t,rest⟩) := rfl

private theorem advance (s : Slot) (xs : List Slot) (p : Port) :
    tick (frame (s :: xs)) p = if p = marker s then some (frame xs) else none := by
  rcases s with ⟨d,i⟩
  cases d <;> cases p with
  | localAction => rfl
  | send j v | recv j v =>
    cases v <;> by_cases h : i = j <;>
      simp_all [frame,program,session,seq_tick,consume,Sequence.Action.advance,
        Value.type,marker,eq_comm]

private theorem full {xs : List Slot} {ps : List Port} {last : Endpoint}
    (h : replayPorts (frame xs) ps = some last) (done : last.returned = true) :
    ps = xs.map marker := by
  induction xs generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons => contradiction
  | cons s xs ih =>
    cases ps with
    | nil =>
      cases Option.some.inj h
      rcases s with ⟨d,i⟩
      cases d <;> contradiction
    | cons p ps =>
      rw [replayPorts, advance] at h
      split at h
      next eq => simp [eq, ih h]
      next => contradiction

variable {n : Nat} {c : Capacity} {xs : Fin n → List Slot} {w : List Turn}

def room (words : Fin n → List Slot) : Room n := ⟨fun i => frame (words i), empty⟩

def Schedule (cap : Capacity) (words : Fin n → List Slot) (history : List Turn) : Prop :=
  history.all (Turn.legal n) = true ∧ drain cap empty history = some empty ∧
  ∀ i : Fin n, localWord i history = (words i).map marker

theorem Schedule.path (plan : Schedule c xs w) :
    Buffered.Run c (room xs) w (room (fun _ => [])) := by
  refine (run_iff ..).mpr ⟨plan.1,plan.2.1,?_⟩
  intro i
  rw [plan.2.2 i]
  change replayPorts (frame (xs i)) _ = some (frame [])
  induction xs i with
  | nil => rfl
  | cons s tail ih => simp [replayPorts,advance,ih]

theorem of_path {f : Room n} (path : Buffered.Run c (room xs) w f)
    (done : ∀ i, (f.roles i).returned = true) (cleared : f.queues = empty) : Schedule c xs w := by
  obtain ⟨legal,wire,roles⟩ := (run_iff ..).mp path
  exact ⟨legal,wire.trans (congrArg some cleared),fun i => full (roles i) (done i)⟩

theorem schedule_iff : CanReturn c (room xs) ↔ ∃ h, Schedule c xs h := by
  constructor
  · rintro ⟨h,f,path,done,cleared⟩
    exact ⟨h,of_path path done cleared⟩
  · rintro ⟨h,plan⟩
    exact ⟨h,_,plan.path,fun _ => rfl,rfl⟩

def copies {α : Type} (items : List α) : Nat → List α
  | 0 => []
  | k+1 => items ++ copies items k

theorem drain_append (cap : Capacity) (q : Queues) (a b : List Turn) :
    drain cap q (a ++ b) = (drain cap q a).bind (fun t => drain cap t b) := by
  induction a generalizing q with
  | nil => rfl
  | cons e a ih => simp [drain,ih,Option.bind_assoc]

theorem repeat_schedule (h : Schedule c xs w) (k : Nat) :
    Schedule c (fun i => copies (xs i) k) (copies w k) := by
  induction k with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ k ih =>
    refine ⟨by simp [copies,h.1,ih.1],by simp [copies,drain_append,h.2.1,ih.2.1],?_⟩
    intro i
    simp only [copies,List.map_append]
    rw [show localWord i (w ++ copies w k) = localWord i w ++ localWord i (copies w k)
      from List.filterMap_append, h.2.2 i,ih.2.2 i]

structure Member where
  spec : Spec
  code : Code
  entries : Entries
  slots : List Slot

def noExit (g : Code) : Bool :=
  g.all fun ins => match ins with
    | .action .close _ => false
    | _ => true

def Checked (m : Member) : Prop :=
  check m.spec m.code m.entries = true ∧ noExit m.code = true ∧
    m.slots.map Prod.fst = m.spec.word

def Entry (m : Member) (pc : Nat) : Prop :=
  ∃ k, fits m.code m.entries pc (.again k) = true

/-- The sender fixes a bit. The receiver must be ready for either bit.
    The final address may be any checked entry. -/
def Ready (m : Member) (pc : Nat) : List Port → Prop
  | [] => Entry m pc
  | .send _ .unit :: rest => ∃ b dst,
      target m.code ⟨true,false⟩ pc = some (actionTag (.send (.bool b)),dst) ∧ Ready m dst rest
  | .recv _ .unit :: rest => ∀ b, ∃ dst,
      target m.code ⟨true,b⟩ pc = some (7,dst) ∧ Ready m dst rest
  | _ => False

private theorem prepare {m : Member} (ok : Checked m) {bs : Bits} {plan : Plan} {pc : Nat}
    {ss : List Slot} {rest : List Port} (again : ∀ dst, Entry m dst → Ready m dst rest)
    (word : Follows m.spec.owned bs plan) (dirs : ss.map Prod.fst = bs)
    (fit : fits m.code m.entries pc plan = true) : Ready m pc (ss.map marker ++ rest) := by
  induction word generalizing pc ss with
  | recur =>
    simp at dirs
    subst ss
    exact again pc ⟨_,fit⟩
  | finish =>
    simp only [fits] at fit
    split at fit <;> try contradiction
    rename_i op dst found
    simp only [Bool.and_eq_true,beq_iff_eq] at fit
    obtain ⟨rfl,_⟩ := fit
    have bad := List.all_eq_true.mp ok.2.1 _ (List.mem_of_getElem? found)
    contradiction
  | @send more tail bit _ ih =>
    obtain ⟨⟨d,i⟩,ss,rfl⟩ := List.exists_cons_of_ne_nil
      (show ss ≠ [] by intro h; simp [h] at dirs)
    simp at dirs
    obtain ⟨rfl,dirs⟩ := dirs
    obtain ⟨_,_,dst,sourceStep,op,next⟩ := step ok.1 ⟨true,false⟩ fit
    simp [source,Plan.poll] at sourceStep
    obtain ⟨rfl,rfl⟩ := sourceStep
    exact ⟨bit,dst,op,ih dirs next⟩
  | recv _ _ yes no =>
    obtain ⟨⟨d,i⟩,ss,rfl⟩ := List.exists_cons_of_ne_nil
      (show ss ≠ [] by intro h; simp [h] at dirs)
    simp at dirs
    obtain ⟨rfl,dirs⟩ := dirs
    intro b
    obtain ⟨_,_,dst,sourceStep,op,next⟩ := step ok.1 ⟨true,b⟩ fit
    simp [source,Plan.poll] at sourceStep
    obtain ⟨rfl,rfl⟩ := sourceStep
    exact ⟨dst,op,by cases b; exact no dirs next; exact yes dirs next⟩

theorem ready {m : Member} (ok : Checked m) (k : Nat) (pc : Nat) (atEntry : Entry m pc) :
    Ready m pc ((copies m.slots k).map marker) := by
  induction k generalizing pc with
  | zero => exact atEntry
  | succ k ih =>
    obtain ⟨key,h⟩ := atEntry
    obtain ⟨p,_,word,fit⟩ := turn_contract ok.1 h
    rw [copies,List.map_append]
    exact prepare ok ih word ok.2.2 fit

def erase : Turn → Turn
  | .send a b _ => .send a b .unit
  | .recv a b _ => .recv a b .unit
  | .localAction a => .localAction a

def isBit : Turn → Bool
  | .send _ _ (.bool _) | .recv _ _ (.bool _) => true
  | _ => false

def signal (p : Port) : Poll × Nat :=
  (⟨true,p.bit⟩,match p with
    | .send _ v => actionTag (.send v)
    | .recv _ _ => 7
    | .localAction => 8)

def project (i : Nat) (h : List Turn) := (localWord i h).map signal

abbrev Mail := Route → Bits
def values (f : Bool → Value) (q : Mail) : Queues := fun r => (q r).map f
private def units := values (fun _ => .unit)

def update (q : Mail) (r : Route) (bs : Bits) : Mail := fun i => if i = r then bs else q i

theorem send {a b : Nat} {q : Mail} (f : Bool → Value) (bit : Bool)
    (free : (q (a,b)).length < c (a,b)) :
    drive c (values f q) (.send a b (f bit)) =
      some (values f (update q (a,b) (q (a,b) ++ [bit]))) := by
  simp [drive,Turn.request,serve,values,free,update,funext_iff]
  intro i j
  split <;> simp

theorem recv {a b : Nat} {q : Mail} {bit : Bool} {bs : Bits} (f : Bool → Value)
    (head : q (a,b) = bit :: bs) :
    drive c (values f q) (.recv a b (f bit)) = some (values f (update q (a,b) bs)) := by
  simp [drive,Turn.request,serve,values,head,update,funext_iff]
  intro i j
  split <;> simp

private theorem supply {m : Member} {pc : Nat} {e : Turn} {ps : List Port} {q : Mail} {t : Queues}
    (can : Ready m pc (e.port :: ps)) (wire : drive c (units q) e = some t) :
    ∃ u dst next, erase u = e ∧ isBit u = true ∧ u.actor = e.actor ∧
      target m.code (signal u.port).1 pc = some ((signal u.port).2,dst) ∧
      Ready m dst ps ∧ drive c (values Value.bool q) u = some (values Value.bool next) ∧
      units next = t := by
  cases e with
  | localAction => contradiction
  | send a b v =>
    cases v with
    | bool => contradiction
    | unit =>
      obtain ⟨bit,dst,op,more⟩ := can
      have free : (q (a,b)).length < c (a,b) := by
        apply Classical.byContradiction
        intro bad
        simp [drive,Turn.request,serve,units,values,bad] at wire
      exact ⟨.send a b (.bool bit),dst,_,rfl,rfl,rfl,op,more,send _ bit free,
        Option.some.inj ((send (fun _ => .unit) bit free).symm.trans wire)⟩
  | recv a b v =>
    cases v with
    | bool => contradiction
    | unit =>
      cases head : q (a,b) with
      | nil => simp [drive,Turn.request,serve,units,values,head] at wire
      | cons bit bs =>
        obtain ⟨dst,op,more⟩ := can bit
        exact ⟨.recv a b (.bool bit),dst,_,rfl,rfl,rfl,op,more,recv _ head,
          Option.some.inj ((recv (c := c) (fun _ => .unit) head).symm.trans wire)⟩

variable {ms : Fin n → Member}

def Performed (m : Member) (start : Nat) (word : List (Poll × Nat)) : Prop :=
  ∃ dst, run (target m.code) start (word.map Prod.fst) = some (word.map Prod.snd,dst) ∧ Entry m dst

private theorem deliver (pc : Fin n → Nat) (q : Mail)
    (legal : w.all (Turn.legal n) = true) (wire : drain c (units q) w = some empty)
    (can : ∀ i, Ready (ms i) (pc i) (localWord i w)) :
    ∃ h, h.map erase = w ∧ h.all isBit = true ∧ drain c (values Value.bool q) h = some empty ∧
      ∀ i, Performed (ms i) (pc i) (project i h) := by
  induction w generalizing pc q with
  | nil =>
    have cleared : values Value.bool q = empty := by
      have eq : units q = empty := Option.some.inj wire
      funext r
      have h : q r = [] := by simpa [units,values,empty] using congrFun eq r
      simp [values,empty,h]
    exact ⟨[],rfl,rfl,congrArg some cleared,fun i => ⟨_,rfl,can i⟩⟩
  | cons e rest ih =>
    obtain ⟨valid,later⟩ := Bool.and_eq_true_iff.mp legal
    let actor : Fin n := ⟨e.actor,e.actor_lt valid⟩
    obtain ⟨t,first,tail⟩ := Option.bind_eq_some_iff.mp wire
    have active : Ready (ms actor) (pc actor) (e.port :: localWord actor rest) := by
      simpa [localWord,Turn.view,actor] using can actor
    obtain ⟨u,dst,next,shape,bit,who,op,more,take,rfl⟩ := supply active first
    let pos := fun i => if i = actor then dst else pc i
    have readyNext (i : Fin n) : Ready (ms i) (pos i) (localWord i rest) := by
      by_cases hi : i = actor
      · subst i; simpa [pos] using more
      · have other : i.val ≠ e.actor := fun eq => hi (Fin.ext eq)
        simpa [localWord,Turn.view,other,pos,hi] using can i
    obtain ⟨h,shadow,bits,payload,plays⟩ := ih pos next later tail readyNext
    refine ⟨u :: h,by simp [shape,shadow],by simp [bit,bits],by simp [drain,take,payload],?_⟩
    intro i
    obtain ⟨last,trace,atEntry⟩ := plays i
    refine ⟨last,?_,atEntry⟩
    by_cases hi : i = actor
    · subst i
      have focus : project actor (u :: h) = signal u.port :: project actor h := by
        simp [project,localWord,Turn.view,actor,who]
      simp only [pos,ite_eq_left rfl] at trace
      simp [focus,run,op,trace]
    · have other : i.val ≠ e.actor := fun eq => hi (Fin.ext eq)
      simpa [project,localWord,Turn.view,who,other,pos,hi] using trace

def forget (q : Queues) : Queues := fun r => (q r).map fun _ => .unit

theorem forget_drive {q t e} (h : drive c q e = some t) :
    drive c (forget q) (erase e) = some (forget t) := by
  cases e with
  | localAction => cases Option.some.inj h; rfl
  | send a b v =>
    by_cases ok : (q (a,b)).length < c (a,b)
    · simp [drive,Turn.request,serve,ok] at h
      subst t
      simp [erase,drive,Turn.request,serve,forget,ok,funext_iff]
      intro i j
      split <;> simp
    · simp [drive,Turn.request,serve,ok] at h
  | recv a b v =>
    cases head : q (a,b) with
    | nil => simp [drive,Turn.request,serve,head] at h
    | cons x xs =>
      by_cases ok : x = v
      · simp [drive,Turn.request,serve,head,ok] at h
        subst t
        simp [erase,drive,Turn.request,serve,forget,head,funext_iff]
        intro i j
        split <;> simp
      · simp [drive,Turn.request,serve,head,ok] at h

theorem forget_drain {q t} (h : drain c q w = some t) :
    drain c (forget q) (w.map erase) = some (forget t) := by
  induction w generalizing q with
  | nil => cases Option.some.inj h; rfl
  | cons e rest ih =>
    obtain ⟨mid,first,tail⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨_,forget_drive first,ih tail⟩

theorem legal_erase (h : List Turn) :
    (h.map erase).all (Turn.legal n) = h.all (Turn.legal n) := by
  induction h with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [erase,Turn.legal,ih]

/-- A concrete execution starts all members at zero and ends at valid entries.
    The wire checks the actual values. The projections prescribe only routes
    and the order of bit operations. -/
def Executes (cap : Capacity) (team : Fin n → Member) (k : Nat) (h : List Turn) : Prop :=
  h.all (Turn.legal n) = true ∧ h.all isBit = true ∧ drain cap empty h = some empty ∧
  ∀ i : Fin n, localWord i (h.map erase) = (copies (team i).slots k).map marker ∧
    Performed (team i) 0 (project i h)

def words (team : Fin n → Member) := fun i => (team i).slots

theorem realize (ok : ∀ i, Checked (ms i)) {k : Nat}
    (plan : Schedule c (fun i => copies (ms i).slots k) w) :
    ∃ h, h.map erase = w ∧ Executes c ms k h := by
  have can (i : Fin n) : Ready (ms i) 0 (localWord i w) := by
    rw [plan.2.2 i]
    have checked := (ok i).1
    simp only [check,Bool.and_eq_true] at checked
    exact ready (ok i) k 0 ⟨_,checked.1.2⟩
  obtain ⟨h,shadow,bits,wire,plays⟩ := deliver (ms := ms) (fun _ => 0) (fun _ => [])
    plan.1 plan.2.1 can
  exact ⟨h,shadow,by rw [← legal_erase,shadow]; exact plan.1,bits,wire,
    fun i => ⟨by rw [shadow]; exact plan.2.2 i,plays i⟩⟩

theorem repeat_run (ok : ∀ i, Checked (ms i)) (plan : Schedule c (words ms) w) (k : Nat) :
    ∃ h, h.map erase = copies w k ∧ Executes c ms k h :=
  realize ok (repeat_schedule plan k)

/-- Exact for all finite horizons, with independent payload choices.
    Feasibility needs no joint cycle of the members' private states. -/
theorem capacity_iff (ok : ∀ i, Checked (ms i)) :
    CanReturn c (room (words ms)) ↔ ∀ k, ∃ h, Executes c ms k h := by
  constructor
  · intro feasible k
    obtain ⟨w,plan⟩ := schedule_iff.mp feasible
    obtain ⟨h,_,run⟩ := repeat_run ok plan k
    exact ⟨h,run⟩
  · intro all
    obtain ⟨h,legal,_,wire,roles⟩ := all 1
    exact schedule_iff.mpr ⟨h.map erase, by rw [legal_erase]; exact legal,forget_drain wire,
      fun i => by simpa [copies,words] using (roles i).1⟩

theorem live {k : Nat} (h : Executes c ms k w) (i : Fin n) (ok : Checked (ms i))
    (script : List Live.Command)
    (input : (Live.polls script).filter (·.commit) = (project i w).map Prod.fst) :
    Role.Network.Plays (ms i).spec (ms i).code (project i w) script := by
  obtain ⟨dst,trace,_⟩ := (h.2.2.2 i).2
  exact Role.Network.live_of_run ok.1 trace script input

theorem outside (ok : w.all (Turn.legal n) = true) (i : Nat) (bad : ¬i < n) :
    localWord i w = [] := by
  induction w with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨valid,more⟩ := Bool.and_eq_true_iff.mp ok
    have ne : i ≠ e.actor := fun eq => bad (eq ▸ e.actor_lt valid)
    simpa [localWord,Turn.view,ne] using ih more

private theorem all_roles {k : Nat} (plan : Schedule c (fun i => copies (xs i) k) w)
    (a : Nat) : localWord a w = (copies (if ha : a < n then xs ⟨a,ha⟩ else []) k).map marker := by
  split
  next ha => exact plan.2.2 ⟨a,ha⟩
  next ha =>
    rw [outside plan.1 a ha]
    suffices copies ([] : List Slot) k = [] by simp [this]
    clear plan
    induction k <;> simp_all [copies]

private theorem count (f : Port → Option Value) (xs : List Slot) (k : Nat) :
    (((copies xs k).map marker).filterMap f).length =
      k * ((xs.map marker).filterMap f).length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp only [copies,List.map_append,List.filterMap_append,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

/-- A successful pipelined execution can be clipped at one local turn per
    participant, even if the players never simultaneously visit that cut. -/
theorem first_turn {k : Nat} (plan : Schedule c (fun i => copies (xs i) (k+1)) w) :
    ∃ h, Schedule c xs h := by
  let base (a : Nat) := if ha : a < n then xs ⟨a,ha⟩ else []
  let x (a : Nat) := (base a).length
  have localCut (a : Nat) : (localWord a w).take (x a) = (base a).map marker := by
    rw [all_roles plan a]
    change ((copies (base a) (k+1)).map marker).take (base a).length = _
    rw [copies,List.map_append]
    simp
  have equal (r : Route) : (sentAt w x r).length = (receivedAt w x r).length := by
    obtain ⟨a,b⟩ := r
    have total := congrArg List.length (balance plan.2.1 (a,b))
    simp only [empty,List.nil_append,List.append_nil,sent_local,received_local,
      all_roles plan,outgoing,incoming,count] at total
    simp only [sentAt,receivedAt,localCut,outgoing,incoming]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) total
  have fits : CutFits c empty w x := by
    intro r
    simp [equal r,empty]
  obtain ⟨u,path⟩ := run_slice plan.path x fits
  obtain ⟨legal,wire,_⟩ := (run_iff ..).mp path
  have cleared : u.queues = empty := by
    funext r
    have eq := congrArg List.length (balance wire r)
    obtain ⟨a,b⟩ := r
    have same := equal (a,b)
    simp only [room,empty,List.nil_append,sent_local,received_local,slice_local,List.length_append] at eq
    simp only [sentAt,receivedAt] at same
    apply List.eq_nil_of_length_eq_zero
    omega
  refine ⟨slice x w,legal,wire.trans (congrArg some cleared),?_⟩
  intro i
  rw [slice_local,localCut]
  simp [base]

theorem horizon_iff (ok : ∀ i, Checked (ms i)) (k : Nat) :
    (∃ h, Executes c ms (k+1) h) ↔ CanReturn c (room (words ms)) := by
  constructor
  · rintro ⟨h,legal,_,wire,roles⟩
    exact schedule_iff.mpr (first_turn (k := k) (w := h.map erase)
      ⟨by rw [legal_erase]; exact legal,forget_drain wire,fun i => (roles i).1⟩)
  · intro feasible
    exact (capacity_iff ok).mp feasible (k+1)

/-- The host can interleave turns without a global barrier. Any legal prefix
    of the projected words respecting queue availability can still finish. -/
theorem extend (ok : ∀ i, Checked (ms i)) (feasible : CanReturn c (room (words ms)))
    (k : Nat) (legal : w.all (Turn.legal n) = true)
    (wire : (drain c empty w).isSome = true)
    (localOrder : ∀ i : Fin n, (localWord i w).IsPrefix ((copies (ms i).slots k).map marker)) :
    ∃ h, w.IsPrefix (h.map erase) ∧ Executes c ms k h := by
  obtain ⟨ref,one⟩ := schedule_iff.mp feasible
  have plan := repeat_schedule one k
  have stop := Buffered.stopped_of_returns (cap := c)
    (s := room (n := n) (fun _ => [])) (fun _ => rfl)
  obtain ⟨u,pre⟩ := (Buffered.prefix_iff plan.path stop w).mpr
    ⟨legal,wire,fun i => by rw [plan.2.2 i]; exact localOrder i⟩
  obtain ⟨tail,finish,_,same⟩ := complete_prefix pre plan.path stop
  have final : Schedule c (fun i => copies (ms i).slots k) (w ++ tail) :=
    ⟨((run_iff ..).mp (pre.append finish)).1,((run_iff ..).mp (pre.append finish)).2.1,
      fun i => (same i).trans (plan.2.2 i)⟩
  obtain ⟨h,shadow,exec⟩ := realize ok final
  exact ⟨h,⟨tail,shadow.symm⟩,exec⟩

def Trace (cap : Capacity) (team : Fin n → Member) (q : Queues)
    (pc : Fin n → Nat) (h : List Turn) : Prop :=
  h.all (Turn.legal n) = true ∧ h.all isBit = true ∧ (drain cap q h).isSome = true ∧
  ∀ i : Fin n, ∃ dst, run (target (team i).code) (pc i) ((project i h).map Prod.fst) =
    some ((project i h).map Prod.snd,dst)

private def move (team : Fin n → Member) (pc : Fin n → Nat) (e : Turn) (i : Fin n) : Nat :=
  if i.val = e.actor then
    ((target (team i).code (signal e.port).1 (pc i)).getD (0,0)).2
  else pc i

private theorem project_cons (i : Nat) (e : Turn) (h : List Turn) :
    project i (e :: h) = if i = e.actor then signal e.port :: project i h else project i h := by
  by_cases eq : i = e.actor <;> simp [project,localWord,Turn.view,eq]

private theorem uncons {q pc e} (h : Trace c ms q pc (e :: w)) :
    ∃ t, drive c q e = some t ∧
      (∀ i : Fin n, i.val = e.actor → target (ms i).code (signal e.port).1 (pc i) =
        some ((signal e.port).2,move ms pc e i)) ∧ Trace c ms t (move ms pc e) w := by
  obtain ⟨legal,bits,wire,roles⟩ := h
  cases first : drive c q e with
  | none => simp [drain,first] at wire
  | some t =>
    have active (i : Fin n) (atHead : i.val = e.actor) :
        target (ms i).code (signal e.port).1 (pc i) = some ((signal e.port).2,move ms pc e i) ∧
        ∃ dst, run (target (ms i).code) (move ms pc e i) ((project i w).map Prod.fst) =
          some ((project i w).map Prod.snd,dst) := by
      obtain ⟨dst,trace⟩ := roles i
      rw [project_cons,ite_eq_left atHead,List.map_cons,List.map_cons] at trace
      obtain ⟨op,next,tail,step,rest,eq⟩ := Live.run_cons trace
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨by simp [move,atHead,step],dst,by simpa [move,atHead,step] using rest⟩
    refine ⟨t,rfl,fun i eq => (active i eq).1,(Bool.and_eq_true_iff.mp legal).2,
      (Bool.and_eq_true_iff.mp bits).2,by simpa [drain,first] using wire,?_⟩
    intro i
    by_cases eq : i.val = e.actor
    · exact (active i eq).2
    · simpa [project_cons,move,eq] using roles i

private theorem same_turn {a b : Turn} {q t u : Queues} {g : Code} {pc next other : Nat}
    (shape : erase a = erase b) (left : isBit a = true) (right : isBit b = true)
    (wa : drive c q a = some t) (wb : drive c q b = some u)
    (pa : target g (signal a.port).1 pc = some ((signal a.port).2,next))
    (pb : target g (signal b.port).1 pc = some ((signal b.port).2,other)) : a = b := by
  cases a <;> cases b <;> simp [erase] at shape <;> try contradiction
  · obtain ⟨rfl,rfl⟩ := shape
    rename_i i j x y
    cases x <;> cases y <;> try contradiction
    rename_i x y
    have eq := (Prod.mk.inj (Option.some.inj (pa.symm.trans pb))).1
    cases x <;> cases y <;> first | rfl | simp [signal,Turn.port,actionTag,EndpointTarget.valueTag] at eq
  · obtain ⟨rfl,rfl⟩ := shape
    rename_i i j x y
    cases head : q (i,j) with
    | nil => simp [drive,Turn.request,serve,head] at wa
    | cons bit tail =>
      simp [drive,Turn.request,serve,head] at wa wb
      split at wa <;> try contradiction
      split at wb <;> try contradiction
      simp_all

/-- Fixing an order fixes all of its committed payloads, even at a pending
    cut. In particular a completion of the order cannot revise a past bit. -/
theorem prefix_reflects {q pc v} (left : Trace c ms q pc w) (right : Trace c ms q pc v)
    (order : (w.map erase).IsPrefix (v.map erase)) : w.IsPrefix v := by
  induction w generalizing q pc v with
  | nil => simp
  | cons e rest ih =>
    cases v with
    | nil => simp at order
    | cons f tail =>
      simp at order
      obtain ⟨same,later⟩ := order
      obtain ⟨t,wa,pa,a⟩ := uncons left
      obtain ⟨u,wb,pb,b⟩ := uncons right
      let i : Fin n := ⟨e.actor,e.actor_lt (Bool.and_eq_true_iff.mp left.1).1⟩
      have who (x : Turn) : (erase x).actor = x.actor := by cases x <;> rfl
      have eq : i.val = f.actor := (who e).symm.trans ((congrArg Turn.actor same).trans (who f))
      have identical := same_turn same (Bool.and_eq_true_iff.mp left.2.1).1
        (Bool.and_eq_true_iff.mp right.2.1).1 wa wb (pa i rfl) (pb i eq)
      subst f
      cases Option.some.inj (wa.symm.trans wb)
      simpa using ih a b later

theorem Executes.trace {k} (h : Executes c ms k w) : Trace c ms empty (fun _ => 0) w := by
  refine ⟨h.1,h.2.1,by simp [h.2.2.1],?_⟩
  intro i
  obtain ⟨dst,run,_⟩ := (h.2.2.2 i).2
  exact ⟨dst,run⟩

/-- No rollback is needed to complete an actual finite prefix. -/
theorem complete (ok : ∀ i, Checked (ms i)) (feasible : CanReturn c (room (words ms)))
    (k : Nat) (h : Trace c ms empty (fun _ => 0) w)
    (localOrder : ∀ i : Fin n,
      (localWord i (w.map erase)).IsPrefix ((copies (ms i).slots k).map marker)) :
    ∃ tail, Executes c ms k (w ++ tail) := by
  obtain ⟨q,wire⟩ := Option.isSome_iff_exists.mp h.2.2.1
  have shadow : drain c empty (w.map erase) = some (forget q) := forget_drain wire
  obtain ⟨v,includes,done⟩ := extend ok feasible k (by rw [legal_erase]; exact h.1)
    (by rw [shadow]; rfl) localOrder
  obtain ⟨tail,rfl⟩ := prefix_reflects h done.trace includes
  exact ⟨tail,done⟩

private theorem erase_length (i : Nat) (h : List Turn) :
    (localWord i (h.map erase)).length = (localWord i h).length := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have same : (erase e).actor = e.actor := by cases e <;> rfl
    by_cases actor : i = e.actor <;> simp_all [localWord,Turn.view]

/-- The repeated protocol inserts no control polls at a back edge, between
    fields, or on a change. The host can still make pending attempts. -/
theorem committed_polls {k : Nat} (exec : Executes c ms k w) (i : Fin n)
    (script : List Live.Command)
    (input : (Live.polls script).filter (·.commit) = (project i w).map Prod.fst) :
    ((Live.polls script).filter (·.commit)).length = k * (ms i).slots.length := by
  rw [input,List.length_map,project,List.length_map,← erase_length,(exec.2.2.2 i).1,List.length_map]
  clear exec input
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies,ih,Nat.succ_mul,Nat.add_comm]

end Koto.Role.FIFO
