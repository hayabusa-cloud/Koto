import Proof.PortNative

/-! A surviving owner serializes control from successive worker connections.
A worker has one unresolved poll. Its ordinal counts attempts, including a
refusal by the provider. A transport retry has no new provider observation. -/
namespace Koto.Port.Native.Drive

structure Report where
  progress : Nat
  result : Option Nat
  blocked : Bool
  failed : Bool
  deriving DecidableEq, Repr

def stopped (r : Report) : Bool := r.failed || r.result.isSome

inductive Window where
  | empty
  | saved (prior : Nat) (report : Report)
  deriving DecidableEq, Repr

def number : Window → Nat
  | .empty => 0
  | .saved k _ => k+1

inductive Decision where
  | reject
  | replay (r : Report)
  | issue
  deriving DecidableEq, Repr

def decidePoll (s : Window) (n : Nat) : Decision :=
  match s with
  | .empty => if n = 1 then .issue else .reject
  | .saved k r =>
    if n = k+1 then .replay r
    else if n = k+2 ∧ stopped r = false then .issue else .reject

theorem fresh {s n} (h : decidePoll s n = .issue) : n = number s + 1 := by
  cases s with
  | empty => simpa [decidePoll,number] using h
  | saved k r =>
    simp only [decidePoll] at h
    split at h
    · contradiction
    · split at h
      · rename_i ok
        exact ok.1
      · contradiction

theorem replay_iff (s n r) :
    decidePoll s n = .replay r ↔ ∃ k, s = .saved k r ∧ n = k+1 := by
  cases s with
  | empty => simp [decidePoll]; split <;> simp
  | saved k a =>
    by_cases eq : n = k + 1
    · simp [decidePoll,eq]
    · simp [decidePoll,eq]; split <;> simp [eq]

/-- With a lost response, retrying the one unresolved number issues the
    original poll or recovers the very same report, even a terminal one.
    The next fresh poll requires a larger number. -/
theorem recover {s n} (h : decidePoll s n = .issue) (r : Report) :
    decidePoll s n = .issue ∧ decidePoll (.saved (number s) r) n = .replay r ∧
    ∀ m, decidePoll (.saved (number s) r) m = .issue → n < m := by
  refine ⟨h,(replay_iff ..).mpr ⟨_,rfl,fresh h⟩,?_⟩
  intro m x
  rw [fresh h, fresh x, number]
  omega

/-- At a fixed endpoint, this is precisely the information visible to
    all one-outstanding-poll clients. No earlier reply needs to migrate. -/
theorem exact (s t : Window) :
    s = t ↔ ∀ n, decidePoll s n = decidePoll t n := by
  constructor
  · rintro rfl n; rfl
  · intro same
    cases s with
    | empty =>
      cases t with
      | empty => rfl
      | saved k r =>
        have h := (replay_iff .empty (k+1) r).mp (by rw [same]; simp [decidePoll])
        simp at h
    | saved k r =>
      obtain ⟨i,e,d⟩ := (replay_iff t (k+1) r).mp (by rw [← same]; simp [decidePoll])
      rw [show i = k by omega] at e
      exact e.symm

/-- The worker name is supplied by the owner from the connection binding.
    The owner sees the outcome at a fresh poll. A duplicate cannot supply
    another outcome. A disconnected handoff has no event. -/
inductive Packet where
  | host (e : Lifetime.Event)
  | take (worker owner : Nat) (connected : Bool)
  | ask (worker n : Nat) (r : Report) (rank : Option Nat)

structure State where
  worker : Nat
  saved : Window

def step (s : State) : Packet → State × List Event
  | .host e => (s,[.host e])
  | .take w owner up =>
    if w = s.worker ∧ owner = 0 ∧ up then
      (⟨w+1,s.saved⟩,[.move w owner])
    else (s,[])
  | .ask w n r v =>
    if w = s.worker ∧ decidePoll s.saved n = .issue then
      (⟨w,.saved (number s.saved) r⟩,[.poll w (!r.blocked && !r.failed) v])
    else (s,[])

def decode (s : State) : List Packet → State × List Event
  | [] => (s,[])
  | p :: ps =>
    let next := step s p
    let tail := decode next.1 ps
    (tail.1, next.2 ++ tail.2)

theorem transfer (s : State) (w owner : Nat) (up : Bool) :
    step s (.take w owner up) =
      if w = s.worker ∧ owner = 0 ∧ up then
        (⟨s.worker + 1,s.saved⟩,[.move s.worker 0])
      else (s,[]) := by
  simp only [step]
  split <;> simp_all

theorem stale (s : State) (w n : Nat) (r v) (h : w ≠ s.worker) :
    step s (.ask w n r v) = (s,[]) := by simp [step,h]

theorem noRepeat (s : State) (w n : Nat) (r v)
    (spent : n ≤ number s.saved) : step s (.ask w n r v) = (s,[]) := by
  have no : decidePoll s.saved n ≠ .issue := fun h => by have := fresh h; omega
  simp [step,no]

private theorem single (s : State) (p : Packet) :
    number (step s p).1.saved = number s.saved + (attempts (step s p).2).length ∧
    s.worker ≤ (step s p).1.worker := by
  cases p <;> simp only [step] <;> try split
  all_goals simp_all [attempts,number]

theorem charge (s : State) (packets : List Packet) :
    number (decode s packets).1.saved = number s.saved + (attempts (decode s packets).2).length ∧
    s.worker ≤ (decode s packets).1.worker := by
  induction packets generalizing s with
  | nil => simp [decode,attempts]
  | cons p ps ih =>
    have h := single s p
    have tail := ih (step s p).1
    simp only [decode,attempts,List.filterMap_append,List.length_append] at h tail ⊢
    omega

/-- Check the decoded physical events against the existing loan ledger,
    including the host events that arrive between requests. This premise
    excludes forged ranks and early releases. -/
theorem projection {l c d} (s : State) (packets : List Packet)
    (valid : run l c (decode s packets).2 = some d) :
    execute (erase c) (attempts (decode s packets).2) = some (erase d) ∧
    number (decode s packets).1.saved =
      number s.saved + (attempts (decode s packets).2).length :=
  ⟨direct valid, (charge s packets).1⟩

/-- A retired worker can never regain the right to issue a poll, even
    if the old request arrives after further changes of authority. -/
theorem retired (s : State) (ps : List Packet) (n : Nat) (r v) :
    let t := (decode ⟨s.worker+1,s.saved⟩ ps).1
    step t (.ask s.worker n r v) = (t,[]) := by
  apply stale
  have h := (charge ⟨s.worker+1,s.saved⟩ ps).2
  exact Nat.ne_of_lt (Nat.lt_of_succ_le h)

/-- One local call for every poll. A blocked poll stays at its address.
    The lookup is either the source operation with its resolved bindings
    or the direct instruction recovered from the generated method. -/
def walk (lookup : Nat → Option Call) : Nat → List Reply → Option (List Call)
  | _, [] => some []
  | pc, r :: rs => do
    let c ← lookup pc
    let tail ← walk lookup (if r.1 then pc+1 else pc) rs
    return c :: tail

def resolve (rs : List Row) (frames : Target.Layout) (pc : Nat) : Option Call :=
  rs[pc]?.bind (select rs frames pc)

theorem eraseLookup {rs frames} {cs : List Call} (checked : code rs frames = cs.map some) :
    resolve rs frames = fun pc => cs[pc]? := by
  funext pc
  have h := atPC rs frames pc
  rw [checked,List.getElem?_map] at h
  unfold resolve
  cases r : rs[pc]? <;> cases c : cs[pc]? <;> simp [r,c] at h ⊢ <;> exact h.symm

private theorem advanceLength {m r n} (h : invoke m r = some n) :
    m.rest.length = n.rest.length + (if r.1 then 1 else 0) := by
  obtain ⟨ok,v⟩ := r
  cases rest : m.rest with
  | nil => simp [invoke,rest] at h
  | cons a xs =>
    cases ok <;> cases a <;> cases v <;>
      simp [invoke,rest,calls,bind,Option.bind_eq_some_iff] at h
    all_goals first | subst n | obtain ⟨_,rfl⟩ := h | obtain ⟨_,_,rfl⟩ := h
    all_goals simp [rest]

theorem cost {cs : List Call} {pc} {m : Direct} {rs n} (aligned : pc + m.rest.length = cs.length)
    (h : execute m rs = some n) :
    ∃ trace, walk (fun j => cs[j]?) pc rs = some trace ∧ trace.length = rs.length := by
  induction rs generalizing pc m with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons r rs ih =>
    simp only [execute,Option.bind_eq_some_iff] at h
    obtain ⟨d,one,more⟩ := h
    have len := advanceLength one
    have pos : 0 < m.rest.length := by
      cases e : m.rest with
      | nil => simp [invoke,e] at one
      | cons => simp
    have inside : pc < cs.length := by omega
    have atNext : (if r.1 then pc+1 else pc) + d.rest.length = cs.length := by
      split <;> split at len <;> first | contradiction | omega
    obtain ⟨tail,t,eq⟩ := ih atNext more
    exact ⟨cs[pc] :: tail, by simp [walk,List.getElem?_eq_getElem inside,t], by simp [eq]⟩

/-- Exact cost for a linked straight-line endpoint. Even across moves,
    the same call sequence runs with the minimum fixed bank and no peer
    cursor. Admission, transport work and scheduling are outside this cost. -/
theorem lowered {p : Interface} {i : Nat} {plan : List Beat} {cs : List Call}
    {frames : Target.Layout}
    (proj : project i plan = p.code) (checked : code (rows i plan) frames = cs.map some)
    {l : Target.Layout} (ok : l.valid p.code) {loans d} (packets : List Packet)
    (valid : run loans (start p) (decode ⟨0,.empty⟩ packets).2 = some d) :
    let out := decode ⟨0,.empty⟩ packets
    let rs := attempts out.2
    ∃ trace m, walk (resolve (rows i plan) frames) 0 rs = some trace ∧
      walk (fun j => cs[j]?) 0 rs = some trace ∧
      trace.length = number out.1.saved ∧
      l.play (l.initial p) rs = some m ∧ l.Represents (erase d) m ∧
      ∀ w, Target.Layout.room w 0 p.code → m.bank.length ≤ w := by
  have eq := congrArg List.length checked
  have len := congrArg List.length (localCode i plan)
  simp only [code,List.length_map,List.length_zipIdx] at eq len
  rw [proj] at len
  have aligned : 0 + (erase (start p)).rest.length = cs.length := by
    change 0 + p.code.length = cs.length
    omega
  obtain ⟨trace,steps,size⟩ := cost aligned (direct valid)
  obtain ⟨m,played,rep⟩ := Target.Layout.replay ok valid
  refine ⟨trace,m,by rw [eraseLookup checked]; exact steps,steps,?_,played,rep,?_⟩
  · rw [size,(charge _ _).1,number,Nat.zero_add]
  · intro w fits
    rw [rep.size]
    exact Target.Layout.optimal ok fits

end Koto.Port.Native.Drive
