import Proof.Pool
import Proof.RoleFIFO

/-! Realize a pooled schedule with the checked recurring machines. A host
    keeps all queue contents and program counters across a policy change. -/
namespace Koto.Role.Pool
open Link Link.Buffered
open Sequence (Value)
open FIFO (Member Checked Mail Ready marker signal project Slot)

variable {n : Nat} {ms : Fin n → Member} {budget : Nat} {paused : List (Fin n)}

abbrev Depths := List (Route × Nat)

def load : Depths → Route → Nat
  | [], _ => 0
  | (r,d) :: xs, k => if k = r then d else load xs k

def put : Depths → Route → Nat → Depths
  | [], r, d => [(r,d)]
  | (k,x) :: xs, r, d => if r = k then (r,d) :: xs else (k,x) :: put xs r d

theorem load_put (xs : Depths) (r k : Route) (d : Nat) :
    load (put xs r d) k = if k = r then d else load xs k := by
  induction xs with
  | nil => simp [put,load]
  | cons item xs ih =>
    obtain ⟨j,v⟩ := item
    by_cases h : r = j
    · by_cases same : k = j <;> simp [h,put,load,same]
    · by_cases eq : k = j
      · simp [eq,put,h,load,Ne.symm h]
      · simp [eq,put,h,load,ih]

def charge (xs : Depths) := (xs.map fun x => max 1 x.2).sum

def start (n : Nat) (routes : List Route) : Cut :=
  ⟨List.replicate n 0, routes.map (·,0)⟩

def lane (i : Nat) (slot : Slot) : Route :=
  if slot.1 then (i,slot.2) else (slot.2,i)

def queued (team : Fin n → Member) : View n := fun s i =>
  match (team i).slots[phase s i]? with
  | some op => load s.depth (lane i op)
  | none => 0

abbrev Layout (team : Fin n → Member) (routes : List Route) :=
  routes.Nodup ∧ ∀ i, ∀ op ∈ (team i).slots, lane i op ∈ routes

def next (s : Cut) (i : Fin n) (width : Nat) (op : Slot) : Cut :=
  let k := phase s i + 1
  let r := lane i op
  let d := load s.depth r
  ⟨s.phase.set i.val (if k = width then 0 else k),
    put s.depth r (if op.1 then d+1 else d-1)⟩

def roomFor (send : Bool) (d slots : Nat) : Bool :=
  if send then decide (d < slots) else decide (0 < d)

/-- The physical check is shared by the full graph and the local program. -/
def commitBit (s : Cut) (i : Fin n) (slots width : Nat) (op : Slot) : Option Cut :=
  let u := next s i width op
  let d := load s.depth (lane i op)
  if s.phase.length = n ∧ op.2 < n ∧ i.val ≠ op.2 ∧
      roomFor op.1 d slots ∧ charge u.depth ≤ slots
  then some u else none

def step (team : Fin n → Member) (slots : Nat) (pause : List (Fin n)) : Delta n :=
  fun s i => do
    if i ∈ pause then none else
    let op ← (team i).slots[phase s i]?
    commitBit s i slots (team i).slots.length op

def Matches (team : Fin n → Member) (s : Cut) (pc : Fin n → Nat) (q : Mail) :=
  (∀ i, Ready (team i) (pc i) (((team i).slots.drop (phase s i)).map marker)) ∧
  ∀ r, (q r).length = load s.depth r

private theorem reset {m : Member} (ok : Checked m) {pc : Nat} (e : FIFO.Entry m pc) :
    Ready m pc (m.slots.map marker) := by
  simpa [FIFO.copies] using FIFO.ready ok 1 pc e

theorem begin_run (ok : ∀ i, Checked (ms i)) (routes : List Route) :
    Matches ms (start n routes) (fun _ => 0) (fun _ => []) := by
  constructor
  · intro i
    have checked := (ok i).1
    simp only [Role.check,Bool.and_eq_true] at checked
    simpa [phase,start,List.getElem?_replicate,i.isLt] using reset (ok i) ⟨_,checked.1.2⟩
  · intro r
    change 0 = load (routes.map (·,0)) r
    induction routes with
    | nil => rfl
    | cons j routes ih => simp [load,← ih]

variable {s u : Cut} {i : Fin n} {pc : Fin n → Nat} {q : Mail}

private theorem advance (ok : Checked (ms i)) (rep : Matches ms s pc q)
    (len : s.phase.length = n) {op : Slot}
    {dst : Nat} (more : Ready (ms i) dst (((ms i).slots.drop (phase s i + 1)).map marker))
    {bits : Bits} (size : bits.length =
      if op.1 then load s.depth (lane i op) + 1 else load s.depth (lane i op) - 1) :
    Matches ms (next s i (ms i).slots.length op) (fun j => if j = i then dst else pc j)
      (FIFO.update q (lane i op) bits) := by
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      have lt : i.val < s.phase.length := len.symm ▸ i.isLt
      have index : phase (next s i (ms i).slots.length op) i =
          if phase s i + 1 = (ms i).slots.length then 0 else phase s i + 1 := by
        simp only [phase,next,List.getElem?_set_self lt,Option.getD_some]
      simp [index]
      split
      next eq =>
        rw [eq,List.drop_length,List.map_nil] at more
        exact reset ok more
      next => simpa using more
    · have neq : i.val ≠ j.val := fun eq => h (Fin.ext eq.symm)
      simpa [next,h,phase,List.getElem?_set_ne neq] using rep.1 j
  · intro r
    simp only [next,FIFO.update,load_put]
    split
    next eq => exact size
    next => exact rep.2 r

/-- A permitted bit step has a concrete FIFO action, even after a partial
    record or a wrap to a different private entry. -/
theorem commit (ok : ∀ j, Checked (ms j)) (rep : Matches ms s pc q)
    (e : step ms budget paused s i = some u) :
    ∃ a dst out, a.actor = i.val ∧ a.legal n = true ∧ FIFO.isBit a = true ∧
      target (ms i).code (signal a.port).1 (pc i) = some ((signal a.port).2,dst) ∧
      drive (fun _ => budget) (FIFO.values Value.bool q) a = some (FIFO.values Value.bool out) ∧
      charge u.depth ≤ budget ∧
      Matches ms u (fun j => if j = i then dst else pc j) out := by
  unfold step at e
  split at e
  next => contradiction
  obtain ⟨⟨dir,peer⟩,op,take⟩ := Option.bind_eq_some_iff.mp e
  dsimp only [commitBit] at take
  split at take
  next legal =>
    obtain ⟨len,lt,neq,room,fits⟩ := legal
    cases Option.some.inj take
    obtain ⟨bound,found⟩ := List.getElem?_eq_some_iff.mp op
    have active := rep.1 i
    rw [List.drop_eq_getElem_cons bound,found,List.map_cons] at active
    cases dir with
    | true =>
      obtain ⟨bit,dst,go,more⟩ := active
      have space : (q (i.val,peer)).length < budget := by rw [rep.2]; exact of_decide_eq_true room
      refine ⟨.send i.val peer (.bool bit),dst,_,rfl,?_,rfl,go,FIFO.send _ bit space,fits,
        advance (ok i) rep len more ?_⟩
      · simp [Turn.legal,lt,neq,i.isLt]
      · simp [lane,rep.2]
    | false =>
      have positive : 0 < (q (peer,i.val)).length := by rw [rep.2]; exact of_decide_eq_true room
      cases head : q (peer,i.val) with
      | nil => simp [head] at positive
      | cons bit bits =>
        obtain ⟨dst,go,more⟩ := active bit
        refine ⟨.recv peer i.val (.bool bit),dst,_,rfl,?_,rfl,go,FIFO.recv _ head,fits,
          advance (ok i) rep len more ?_⟩
        · simp [Turn.legal,lt,Ne.symm neq,i.isLt]
        · simp [lane,← rep.2,head]
  next => contradiction

/-- One history fixes only committed actors. Every such path has actual
    payloads in FIFO order and the exact projected poll trace of each role. -/
def Executes (team : Fin n → Member) (slots : Nat) (s u : Cut)
    (pc : Fin n → Nat) (q : Mail) (actors : List (Fin n)) : Prop :=
  Matches team s pc q ∧ ∃ (events : List Turn) (dst : Fin n → Nat) (out : Mail),
    events.map Turn.actor = actors.map Fin.val ∧
    events.all (Turn.legal n) = true ∧ events.all FIFO.isBit = true ∧
    drain (fun _ => slots) (FIFO.values Value.bool q) events = some (FIFO.values Value.bool out) ∧
    (∀ j, run (target (team j).code) (pc j) ((project j events).map Prod.fst) =
      some ((project j events).map Prod.snd,dst j)) ∧
    charge u.depth ≤ slots ∧ Matches team u dst out

theorem realize (ok : ∀ j, Checked (ms j)) (rep : Matches ms s pc q)
    (fits : charge s.depth ≤ budget) {actors : List (Fin n)}
    (path : walk (step ms budget paused) s actors = some u) :
    Executes ms budget s u pc q actors := by
  induction actors generalizing s pc q with
  | nil =>
    cases Option.some.inj path
    exact ⟨rep,[],pc,q,rfl,rfl,rfl,rfl,fun _ => rfl,fits,rep⟩
  | cons i xs ih =>
    obtain ⟨v,e,tail⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨a,dst,out,who,legal,bit,op,wire,size,ready⟩ := commit ok rep e
    obtain ⟨_,events,last,final,actors,valid,bits,drained,plays,bound,done⟩ := ih ready size tail
    refine ⟨rep,a :: events,last,final,by simp [who,actors],by simp [legal,valid],
      by simp [bits,bit],by simp [drain,wire,drained],?_,bound,done⟩
    intro j
    have h := plays j
    by_cases same : j = i
    · subst j
      have focus : project i (a :: events) = signal a.port :: project i events := by
        simp [project,localWord,Turn.view,who]
      simp at h
      simp [focus,run,op,h]
    · have other : j.val ≠ i.val := fun eq => same (Fin.ext eq)
      simpa [project,localWord,Turn.view,who,other,same] using h

/-- Replacing admission at the cut uses the same counters and mail. All
    legal futures, including additional changes of pause set, can continue. -/
theorem handoff (ok : ∀ j, Checked (ms j)) (rep : Matches ms s pc q)
    (fits : charge s.depth ≤ budget) {actors : List (Fin n)}
    (path : walk (step ms budget paused) s actors = some u) :
    ∃ (events : List Turn) (dst : Fin n → Nat) (out : Mail),
      events.map Turn.actor = actors.map Fin.val ∧
      drain (fun _ => budget) (FIFO.values Value.bool q) events = some (FIFO.values Value.bool out) ∧
      (∀ j, run (target (ms j).code) (pc j) ((project j events).map Prod.fst) =
        some ((project j events).map Prod.snd,dst j)) ∧
      ∀ pause xs v, walk (step ms budget pause) u xs = some v →
        Executes ms budget u v dst out xs := by
  obtain ⟨_,events,dst,out,who,_,_,wire,plays,size,ready⟩ := realize ok rep fits path
  exact ⟨events,dst,out,who,wire,plays,fun _ _ _ h => realize ok ready size h⟩

private theorem project_length (j : Nat) (events : List Turn) :
    (project j events).length = (events.map Turn.actor).count j := by
  induction events with
  | nil => rfl
  | cons a rest ih =>
    simp only [project,localWord,List.length_map] at *
    by_cases eq : j = a.actor
    · simp [Turn.view,eq,eq ▸ ih,Nat.add_comm]
    · simp [Turn.view,eq,Ne.symm eq,ih]

/-- The history is realized once. Future admissions can change in the
    middle of any turn. Every local script may also insert pending polls
    and checked replacements. Count successful polls only. -/
def Continues (team : Fin n → Member) (slots : Nat) (history : List (Fin n)) (root : Cut) :=
  ∃ past : List Turn, past.map Turn.actor = history.map Fin.val ∧
    ∀ pause xs v, walk (step team slots pause) root xs = some v →
      ∃ future : List Turn, future.map Turn.actor = xs.map Fin.val ∧
        (drain (fun _ => slots) empty (past ++ future)).isSome = true ∧
        ∀ (i : Fin n) (script : List Live.Command),
          (Live.polls script).filter (·.commit) = (project i (past ++ future)).map Prod.fst →
          Role.Network.Plays (team i).spec (team i).code (project i (past ++ future)) script ∧
          ((Live.polls script).filter (·.commit)).length =
            ((history ++ xs).map Fin.val).count i.val

theorem live (ok : ∀ j, Checked (ms j)) {routes : List Route} {history : List (Fin n)}
    (fits : charge (start n routes).depth ≤ budget)
    (path : walk (step ms budget []) (start n routes) history = some u) :
    Continues ms budget history u := by
  obtain ⟨past,pc,q,who,wire,first,resume⟩ := handoff ok (begin_run ok routes) fits path
  refine ⟨past,who,?_⟩
  intro pause xs v e
  obtain ⟨_,future,dst,out,actors,_,_,drained,plays,_,_⟩ := resume pause xs v e
  refine ⟨future,actors,?_,?_⟩
  · change drain (fun _ => budget) empty past = some (FIFO.values Value.bool q) at wire
    rw [FIFO.drain_append,wire,Option.bind_some,drained]
    rfl
  intro i script input
  constructor
  · have both := Role.Network.run_append (first i) (plays i)
    apply Role.Network.live_of_run (dst := dst i) (ok i).1 _ script input
    simpa [project,localWord] using both
  · rw [input,List.length_map,project_length,List.map_append,who,actors,List.map_append]

end Koto.Role.Pool
