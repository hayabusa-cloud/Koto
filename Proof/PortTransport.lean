import Proof.PortCustody

/-! An optional record service below a linked protocol. A launch borrows
a provider-owned copy. The endpoint's own loans remain in its local ledger. -/
namespace Koto.Port.Transport
open Lifetime.Causal

structure Packet where
  edge : Nat
  value : Nat
  deriving DecidableEq, Repr

inductive Call where
  | localStep
  | send (p : Packet)
  | receive (p : Packet)
  deriving DecidableEq, Repr

/-- The tag identifies a directed occurrence in this session. Two identical
ranks at different positions must still be delivered independently. -/
def projectCall (g : Cut.Graph) (r i : Nat) (e : Cut.Entry) : Option Call := do
  let (m,v) := e
  let some peer := m.peer | return .localStep
  let send := m.op == "send" || m.op == "delegate"
  let some (_,k) := g.edges.zipIdx.find? (fun (d,_) =>
    if send then d.requires == ⟨r,i⟩ && d.event.lane == peer
    else d.event == ⟨r,i⟩ && d.requires.lane == peer) | none
  let p := Packet.mk k (v.getD m.ticket)
  return if send then .send p else .receive p

abbrev Program := List (List Call)

structure Schedule where
  steps : List Beat
  messages : List (Option Nat)
  tickets : List (Nat × Nat)

/-- Use the complete linked words. Positions stop the replay at the
observed prefix. The remaining calls stay available for continuation. -/
def program (plan : Schedule) (rows : List Cut.Row) : Option Program :=
  (List.range rows.length).mapM fun r =>
    (Cut.expected plan.steps plan.messages plan.tickets r).zipIdx.mapM fun (e,i) =>
      projectCall (Cut.graph plan.steps) r i e

inductive Event where
  | call (role : Nat)
  | retry (copy : Nat)
  | arrive (copy : Nat) (packet : Packet)
  | drop (copy : Nat)
  | settle (copy : Nat)
  | switch (owners : List Nat)
  deriving DecidableEq, Repr

structure State where
  pc : List Nat
  route : Nat := 0
  copies : List Packet := []
  loans : List (Nat × Nat) := []
  pending : List Nat := []
  arrivals : List Nat := []
  seen : List Packet := []
  consumed : List Nat := []
  peak : Nat := 0
  deriving DecidableEq, Repr

def start (p : Program) : State := {pc := List.replicate p.length 0}

def issue (s : State) (p : Packet) : State :=
  { s with copies := s.copies ++ [p]
           loans := (s.copies.length,s.route) :: s.loans
           pending := s.copies.length :: s.pending, peak := max s.peak (s.loans.length + 1) }

/-- Keep the first arrival for each logical exchange. Repeated arrivals
never authorize a second consumption. -/
def record (s : State) (a : Nat) (p : Packet) : State :=
  { s with pending := s.pending.filter (· != a), arrivals := s.arrivals.insert a, seen := s.seen.insert p }

def owners (s : State) := (s.loans.map Prod.snd).eraseDups

def preserves (s : State) (keep : List Nat) : Bool :=
  s.loans.all (fun debt => keep.contains debt.2)

def invoke (p : Program) (s : State) (r : Nat) : Option State := do
  let i ← s.pc[r]?
  let op ← (← p[r]?)[i]?
  let next := {s with pc := s.pc.set r (i+1)}
  match op with
  | .localStep => return next
  | .send pkt => return issue next pkt
  | .receive pkt =>
    guard (pkt ∈ s.seen ∧ pkt.edge ∉ s.consumed)
    return {next with consumed := pkt.edge :: s.consumed}

def step (p : Program) (s : State) : Event → Option State
  | .call r => invoke p s r
  | .retry a => do return issue s (← s.copies[a]?)
  | .arrive a pkt =>
    if (a ∈ s.pending ∨ a ∈ s.arrivals) ∧ s.copies[a]? = some pkt then some (record s a pkt) else none
  | .drop a =>
    if a ∈ s.pending then some {s with pending := s.pending.filter (· != a)} else none
  | .settle a =>
    if a ∈ s.loans.map Prod.fst then some {s with loans := s.loans.filter (·.1 != a)}
    else none
  | .switch keep =>
    if preserves s keep then some {s with route := s.route + 1} else none

def run (p : Program) (s : State) : List Event → Option State
  | [] => some s
  | e :: es => (step p s e).bind fun t => run p t es

def replay (plan : Schedule) (rows : List Cut.Row) (es : List Event) : Option State := do
  let p ← program plan rows
  let t ← run p (start p) es
  guard (t.pc = Cut.positions rows)
  return t

theorem append (p : Program) (s : State) (xs ys : List Event) :
    run p s (xs ++ ys) = (run p s xs).bind fun t => run p t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => simp [run,Option.bind_assoc,ih]

theorem keep_iff (s : State) (ks : List Nat) :
    preserves s ks ↔ ∀ o ∈ owners s, o ∈ ks := by
  simp [preserves,owners,List.all_eq_true,List.mem_eraseDups]
  exact ⟨fun h _ _ e => h _ _ e,fun h _ _ e => h _ _ e⟩

theorem switch_iff (p : Program) (s : State) (ks : List Nat) :
    step p s (.switch ks) = some {s with route := s.route+1} ↔
      ∀ o ∈ owners s, o ∈ ks := by
  rw [← keep_iff]
  simp [step]

theorem least (p : Program) (s : State) :
    step p s (.switch (owners s)) = some {s with route := s.route+1} :=
  (switch_iff ..).mpr fun _ h => h

/-- Arrival and physical return of a particular copy are independent
in either order, even when one of the events must be rejected. -/
theorem independent (p : Program) (s : State) (a b : Nat) (v : Packet) :
    run p s [.settle a,.arrive b v] = run p s [.arrive b v,.settle a] := by
  by_cases h : a ∈ s.loans.map Prod.fst <;>
    by_cases k : (b ∈ s.pending ∨ b ∈ s.arrivals) ∧ s.copies[b]? = some v <;>
      simp [run,step,record,h,k]

theorem arrival {p : Program} {s t : State} {a : Nat} {v : Packet}
    (h : step p s (.arrive a v) = some t) :
    s.copies[a]? = some v ∧ t.loans = s.loans := by
  simp [step] at h
  obtain ⟨⟨_,eq⟩,rfl⟩ := h
  exact ⟨eq,rfl⟩

theorem once (p : Program) (s : State) (a : Nat) :
    run p s [.settle a,.settle a] = none := by
  simp [run,step]

theorem duplicate {p : Program} {s t : State} {a : Nat} {v : Packet}
    (h : step p s (.arrive a v) = some t) :
    step p t (.arrive a v) = some t := by
  simp [step] at h
  obtain ⟨⟨_,eq⟩,rfl⟩ := h
  simp [step,record,eq,List.filter_filter]

/-- A lost reply can be delivered on a fresh route while every earlier
owner remains responsible for its own copies. This is an existence result
under a successful retry, without a fairness assumption. -/
theorem recover (p : Program) (s : State) {a : Nat} {v : Packet}
    (h : s.copies[a]? = some v) :
    ∃ t, run p s [.switch (owners s), .retry a, .arrive s.copies.length v] = some t ∧
      v ∈ t.seen ∧ t.pc = s.pc ∧ t.loans = (s.copies.length,s.route+1) :: s.loans := by
  simp only [run,least,Option.bind_some]
  simp [step,issue,record,h]

end Koto.Port.Transport
