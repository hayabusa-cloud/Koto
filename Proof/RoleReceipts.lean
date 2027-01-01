import Proof.RoleRecording

/-! Reconstruct the ledger of a serialized, single-record output slot.
    Each successful send borrows the same positive number of blocks. Only
    releases of these sends contribute to the dedicated provider counter. -/
namespace Koto.Role.Receipts
open BranchExecution (Event)
open Installed (Host replay observe)

structure Cursor where
  returned : Nat
  busy : Bool
  deriving DecidableEq, Repr

def Cursor.accepted (c : Cursor) := c.returned + c.busy.toNat
def Cursor.next (c : Cursor) (t : Nat) : Lifetime.Key := ⟨t,c.returned + 1⟩
def Cursor.live (c : Cursor) (t : Nat) := if c.busy then [c.next t] else []

abbrev Call := Sequence.Action × Branch.Reply

/-- Discard all claims of admission and completion. -/
def calls (es : List Event) : List Call :=
  es.filterMap fun e => match e with
    | .host _ => none
    | .poll a r => some (a,r)

def commits : Call → Bool
  | (.send _,r) => r.observation.control == .ok
  | _ => false

def collect (t cost : Nat) (c : Cursor) (blocks : Nat) : Option (Cursor × List Event) :=
  if blocks = c.returned * cost then some (c,[])
  else if c.busy ∧ blocks = (c.returned + 1) * cost then
    some (⟨c.returned + 1,false⟩,[.host (.cqe (c.next t) false)])
  else none

def issue (t : Nat) (c : Cursor) (p : Call) : Option (Cursor × List Event) :=
  if commits p then
    if c.busy then none
    else some (⟨c.returned,true⟩,[.host (.admit (c.next t)),.poll p.1 p.2])
  else some (c,[.poll p.1 p.2])

/-- One cumulative observation before each call, plus a final observation.
    No request identifier or completion from the host log is an input. -/
def recover (t cost : Nat) (c : Cursor) :
    List Call → List Nat → Option (Cursor × List Event)
  | [], [n] => collect t cost c n
  | p :: ps, n :: ns => do
    let (u,a) ← collect t cost c n
    let (v,b) ← issue t u p
    let (last,rest) ← recover t cost v ps ns
    return (last,a ++ b ++ rest)
  | _, _ => none

variable {t cost : Nat} {c d : Cursor} {a b : List Event} {h k : Host}
  {loans : Lifetime.Loans}

private theorem split (run : replay loans h (a ++ b) = some k) :
    ∃ u, replay loans h a = some u ∧ replay loans u b = some k := by
  induction a generalizing h with
  | nil => exact ⟨h,rfl,run⟩
  | cons e es ih =>
    rw [List.cons_append,replay] at run
    obtain ⟨u,one,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨v,left,right⟩ := ih tail
    exact ⟨v,by rw [replay,one]; exact left,right⟩

private theorem poll {p : Call} (run : replay loans h [.poll p.1 p.2] = some k) :
    k.ledger.live = h.ledger.live := by
  rcases p with ⟨action,r⟩
  simp only [replay,observe] at run
  split at run
  · cases action <;> simp [Koto.Execution.retire,Lifetime.advance] at run
    · cases run.2; rfl
    all_goals cases run; rfl
  · cases run; rfl

private theorem collected {n : Nat} (step : collect t cost c n = some (d,a))
    (live : h.ledger.live = c.live t) (run : replay loans h a = some k) :
    k.ledger.live = d.live t ∧ d.accepted = c.accepted ∧ n = d.returned * cost := by
  unfold collect at step
  split at step
  · cases step; cases run; exact ⟨live,rfl,by assumption⟩
  split at step
  · rename_i ok
    cases step
    simp [Cursor.live,ok.1] at live
    simp [replay,observe,Koto.Execution.HostAllowed,Lifetime.advance,live] at run
    cases run
    simp [Lifetime.State.complete,live,Cursor.live,Cursor.accepted,ok.1,ok.2]
  contradiction

private theorem issued {p : Call} (step : issue t c p = some (d,a))
    (live : h.ledger.live = c.live t) (run : replay loans h a = some k) :
    k.ledger.live = d.live t ∧ d.accepted = c.accepted + (commits p).toNat := by
  unfold issue at step
  split at step
  · rename_i sent
    split at step
    · contradiction
    rename_i free
    cases step
    rw [replay] at run
    obtain ⟨u,admit,tail⟩ := Option.bind_eq_some_iff.mp run
    rw [poll (p := p) tail]
    simp only [observe,Lifetime.advance] at admit
    split at admit <;> try contradiction
    split at admit <;> try contradiction
    simp only [Option.map_some,Option.some.injEq] at admit
    cases admit
    simp [live,Cursor.live,Cursor.next,Cursor.accepted,sent,free]
  · rename_i wait
    cases step
    exact ⟨(poll (p := p) run).trans live,by simp [wait]⟩

/-- For any observation boundary, the replayed owner has exactly the
    computed borrowers. Count sends from calls, independently of admissions. -/
theorem balance {ps : List Call} {ns : List Nat}
    (read : recover t cost c ps ns = some (d,a))
    (live : h.ledger.live = c.live t) (run : replay loans h a = some k) :
    k.ledger.live = d.live t ∧ d.accepted = c.accepted + (ps.filter commits).length ∧
    ns.getLast? = some (d.returned * cost) := by
  induction ps generalizing h c a ns with
  | nil =>
    match ns with
    | [] => contradiction
    | [n] =>
      obtain ⟨x,y,z⟩ := collected read live run
      exact ⟨x,y,congrArg some z⟩
    | _ :: _ :: _ => contradiction
  | cons p ps ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      rw [recover] at read
      obtain ⟨⟨u,first⟩,one,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨v,second⟩,two,read⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨w,tail⟩,three,eq⟩ := Option.bind_eq_some_iff.mp read
      cases eq
      obtain ⟨next,start,rest⟩ := split run
      obtain ⟨mid,r,s⟩ := split start
      obtain ⟨m,i,_⟩ := collected one live r
      obtain ⟨z,j⟩ := issued two m s
      obtain ⟨l,wc,last⟩ := ih three z rest
      refine ⟨l,?_,?_⟩
      · rw [wc,j,i,List.filter_cons]
        cases commits p <;> simp <;> omega
      · cases ns with
        | nil => contradiction
        | cons => exact last

/-- Two recordings with the same calls and provider samples cannot differ
    on a single admission, its generation or the position of a terminal. -/
theorem unique {ns : List Nat} {x y : Cursor} (eq : calls a = calls b)
    (left : recover t cost ⟨0,false⟩ (calls a) ns = some (x,a))
    (right : recover t cost ⟨0,false⟩ (calls b) ns = some (y,b)) :
    x = y ∧ a = b := by
  rw [eq,right] at left
  cases left
  exact ⟨rfl,rfl⟩

def accepted (events : List Event) := ((calls events).filter commits).length

variable {s : Spec} {m : Recording.FrameSlot} {events : List Event}

theorem measured
    (read : recover m.token m.cost ⟨0,false⟩ (calls events) m.blocks = some (d,events))
    (run : replay loans (Execution.initial s) events = some h) :
    h.ledger.live = d.live m.token ∧ d.accepted = accepted events ∧
    m.blocks.getLast? = some (d.returned * m.cost) := by
  obtain ⟨l,num,last⟩ := balance read rfl run
  exact ⟨l,(num.trans (Nat.zero_add _)),last⟩

/-- At a release of the output slot, the measured block count decides
    exactly when a successful reply preserves both host and endpoint. -/
theorem release {g es slots pc}
    (positive : 0 < m.cost)
    (read : recover m.token m.cost ⟨0,false⟩ (calls events) m.blocks = some (d,events))
    (run : replay loans (Execution.initial s) events = some h)
    (safe : Execution.Result s g es slots loans events pc h)
    (loansMatch : ∀ q ∈ h.ledger.issued, m.resource ∈ loans q)
    (name : slots m.resource.name = m.resource.kind)
    (offer : (EndpointTarget.table g)[pc]?.map (·.offer) = some (9+m.resource.name))
    (r : Branch.Reply) (ok : r.observation.control = .ok) :
    let e := Event.poll (.release m.resource) r
    ((Installed.next (EndpointTarget.table g) slots pc e).isSome ∧
      (Installed.observe loans h e).isSome) ↔
      m.blocks.getLast? = some (accepted events * m.cost) := by
  obtain ⟨live,n,last⟩ := measured (m := m) read run
  have slot : m.resource = ⟨slots m.resource.name,m.resource.name⟩ := by rw [name]
  dsimp only
  rw [slot]
  obtain ⟨_,_,_,⟨_,_,issuedLive,_⟩,_,canStep⟩ := safe
  refine (Execution.release_iff canStep offer r).trans ?_
  rw [ok,imp_iff_right rfl]
  refine (Execution.clear_iff name).trans ?_
  rw [last,← n,Option.some.injEq,Nat.mul_right_cancel_iff positive]
  unfold Lifetime.Clear
  rw [live]
  cases busy : d.busy with
  | false => simp [Cursor.live,Cursor.accepted,busy]
  | true =>
    have member : d.next m.token ∈ h.ledger.live := by simp [live,Cursor.live,busy]
    have loan := loansMatch _ (issuedLive _ member)
    simp [Cursor.live,Cursor.accepted,busy,loan]

/-- A dedicated provider starts without outstanding blocks. A send
    borrows a disjoint set. A return can be partial and out of order.
    Neither a logical reply nor a cancellation returns any block. -/
inductive Blocks {α : Type} (cost : Nat) : Nat → Nat → List α → Prop where
  | start : Blocks cost 0 0 []
  | take : Blocks cost n r xs → ys.length = cost → (ys ++ xs).Nodup →
      Blocks cost (n+1) r (ys ++ xs)
  | give : Blocks cost n r xs → xs.Perm (ys ++ zs) → Blocks cost n (r + ys.length) zs

variable {α : Type} {pending : List α}

theorem Blocks.conserve (flow : Blocks cost n r pending) :
    pending.Nodup ∧ r + pending.length = n * cost := by
  induction flow with
  | start => simp
  | take _ size fresh ih =>
    exact ⟨fresh,by rw [List.length_append,size,Nat.add_mul,Nat.one_mul]; omega⟩
  | give _ perm ih =>
    have split := List.nodup_append.mp (perm.nodup_iff.mp ih.1)
    exact ⟨split.2.1,by rw [Nat.add_assoc,← List.length_append,← perm.length_eq,ih.2]⟩

/-- The sampled counter and the sends in the poll history determine
    physical emptiness even though the monitor never sees block names. -/
theorem Blocks.empty_iff (flow : Blocks m.cost (accepted events) r pending)
    (sample : m.blocks.getLast? = some r) :
    pending = [] ↔ m.blocks.getLast? = some (accepted events * m.cost) := by
  rw [sample,Option.some.injEq,← flow.conserve.2]
  simp

theorem Blocks.settled (flow : Blocks m.cost (accepted events) r pending)
    (sample : m.blocks.getLast? = some r) (positive : 0 < m.cost)
    (read : recover m.token m.cost ⟨0,false⟩ (calls events) m.blocks = some (d,events))
    (run : replay loans (Execution.initial s) events = some h) :
    h.ledger.live = [] ↔ pending = [] := by
  obtain ⟨live,n,last⟩ := measured (m := m) read run
  rw [live,flow.empty_iff sample,last,← n,Option.some.injEq,Nat.mul_right_cancel_iff positive]
  cases busy : d.busy <;> simp [Cursor.live,Cursor.accepted,busy]

end Koto.Role.Receipts
