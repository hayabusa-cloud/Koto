import Proof.EndpointBehavior

/-! Shortest distinguishing histories for finite endpoints. Count both polls and
    host events. Settle a key only at the first common release it blocks. -/
namespace Koto.EditWitness

open Sequence (Action State Result)
open Lifetime (Key Loans)
open Branch (Program Reply Typed)
open BranchExecution (Event execute advance)
open EndpointBehavior (next Fresh)
open HandlerCut (Frontier frontier)

structure Witness where
  events : List Event
  original : Frontier
  proposed : Frontier

private def shorter : Option Witness → Option Witness → Option Witness
  | none, r => r
  | l, none => l
  | some u, some v => if u.events.length ≤ v.events.length then some u else some v

private def fork : Program → Bool
  | .receive .. => true
  | _ => false

private def alternatives (p q : Program) (f : Bool → Option Witness) :=
  if fork p || fork q then shorter (f false) (f true) else f false

private def blocks (loans : Loans) : Action → Key → Bool
  | .release r, k => decide (r ∈ loans k)
  | _, _ => false

private def due (loans : Loans) (a : Action) (keys : List Key) :=
  keys.filter (blocks loans a)

private def rest (loans : Loans) (a : Action) (keys : List Key) :=
  keys.filter (fun k => !blocks loans a k)

private def terminals (keys : List Key) : List Event :=
  keys.map fun k => .host (.cqe k false)

private def push (keys : List Key) (a : Action) (bit : Bool) (w : Witness) : Witness :=
  {w with events := terminals keys ++ .poll a ⟨⟨0,.ok⟩,bit⟩ :: w.events}

private def search (loans : Loans) (n : Nat) (keys : List Key) (p q : Program) : Option Witness :=
  if frontier p = frontier q then
    match n, frontier p with
    | m+1, .offered a =>
      alternatives p q fun b =>
        (search loans m (rest loans a keys) (next p b) (next q b)).map
          (push (due loans a keys) a b)
    | _, _ => none
  else some ⟨[],frontier p,frontier q⟩
termination_by structural n

/-- Minimize total event count. Prefer false on ties. Only a Boolean
    receive with two successors requires comparing both possible replies. -/
def shortest (loans : Loans) (life : Lifetime.State) (p q : Program) : Option Witness :=
  search loans p.depth life.live p q

variable {loans : Loans} {s : State} {l k : Lifetime.State} {p q : Program}
  {xs : List Key} {es : List Event} {a : Action} {w : Witness}

private theorem chosen {f : Bool → Option Witness} (h : alternatives p q f = some w) :
    ∃ b, f b = some w := by
  unfold alternatives at h
  split at h
  · cases a : f false <;> cases b : f true <;> simp [a,b,shorter] at h
    · exact ⟨true,by rw [b,h]⟩
    · exact ⟨false,by rw [a,h]⟩
    · split at h
      · exact ⟨false,by rw [a,h]⟩
      · exact ⟨true,by rw [b,h]⟩
  · exact ⟨false,h⟩

private theorem minimal {f : Bool → Option Witness}
    (fixed : fork p = false → fork q = false → (f true).map (·.events.length) = (f false).map (·.events.length))
    (found : f bit = some w) :
    ∃ v, alternatives p q f = some v ∧ v.events.length ≤ w.events.length := by
  unfold alternatives
  split
  · cases bit
    · rw [found]
      cases f true <;> simp [shorter]
      split <;> simp_all <;> omega
    · rw [found]
      cases f false <;> simp [shorter]
      split <;> simp_all <;> omega
  next h =>
    simp at h
    cases bit
    · exact ⟨_,found,Nat.le_refl _⟩
    · have eq := (fixed h.1 h.2).symm
      rw [found,Option.map_some] at eq
      obtain ⟨_,a,b⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨_,a,Nat.le_of_eq b⟩

/-- Include the session, resources and ledger in the experiment's observation. -/
def view (loans : Loans) (p : Program) (s : State) (l : Lifetime.State) (es : List Event) :=
  (execute loans ⟨⟨p,s⟩,l⟩ es).map fun u => (frontier u.source.program,u.source.state,u.lifetime)

theorem view_iff : view loans p s l es = some (f,after,ledger) ↔
    HandlerCut.Observes loans ⟨⟨p,s⟩,l⟩ es f after ledger := by
  rw [view,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨q,t⟩,k⟩,exec,h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨q,BranchExecution.execute_iff.mp exec,rfl⟩
  · rintro ⟨q,run,rfl⟩
    exact ⟨_,BranchExecution.execute_iff.mpr run,rfl⟩

private theorem host (allowed : Execution.HostAllowed loans s e)
    (change : Lifetime.Step loans l e k) :
    view loans p s l (.host e :: es) = view loans p s k es := by
  simp [view,execute,advance,allowed,Lifetime.advance_iff.mpr change]

private theorem poll (offer : frontier p = .offered a) (act : Action) (r : Reply) :
    view loans p s l (.poll act r :: es) =
      if act = a then
        if r.observation.control = .ok then do
          let t ← a.advance s
          let after ← Execution.retire loans a l
          view loans (next p r.value) t after es
        else view loans p s l es
      else none := by
  cases p with
  | pure => cases offer
  | seq =>
    cases offer
    cases h : a.advance s <;> cases k : Execution.retire loans a l <;>
      simp [view,execute,advance,next,h,k] <;> split <;> first | rfl | split <;> rfl
  | receive =>
    cases offer
    cases h : (Action.recv .bool).advance s <;>
      simp [view,execute,advance,next,h,Execution.retire] <;> split <;> first | rfl | split <;> rfl

-- Keys still budgeted by the search but already settled by a competing history.
private def paid (xs live : List Key) : Nat :=
  (xs.filter fun k => decide (k ∉ live)).length

private theorem paid_mono {l r : List Key} (more : l ⊆ r) :
    paid xs r ≤ paid xs l := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    by_cases h : x ∈ l
    · simpa [paid,h,more h] using ih
    · by_cases e : x ∈ r <;> simp [paid,h,e] at * <;> omega

private theorem paid_one (nd : xs.Nodup) (key : Key) (live : List Key) :
    paid xs (live.filter (· != key)) ≤ paid xs live + 1 := by
  induction xs with
  | nil => simp [paid]
  | cons x xs ih =>
    obtain ⟨free,tail⟩ := List.nodup_cons.mp nd
    by_cases h : x = key
    · subst x
      have eq : paid xs (live.filter (· != key)) = paid xs live := by
        unfold paid
        apply congrArg List.length
        apply List.filter_congr
        intro y mem
        have ne : y ≠ key := by intro e; exact free (e ▸ mem)
        simp [ne]
      by_cases mem : key ∈ live <;> simp [paid,mem] at eq ⊢ <;> omega
    · specialize ih tail
      by_cases mem : x ∈ live <;> simp [paid,h,mem] at ih ⊢ <;> omega

private theorem paid_host (nd : xs.Nodup) (change : Lifetime.Step loans l e k) :
    paid xs k.live ≤ paid xs l.live + 1 := by
  cases change with
  | admit => exact Nat.le_trans (paid_mono (List.subset_cons_of_subset _ (List.Subset.refl _))) (Nat.le_succ _)
  | @cqe _ _ more pending =>
    cases more
    · exact paid_one nd _ _
    · exact Nat.le_succ _
  | _ => exact Nat.le_succ _

private theorem paid_commit (flow : Execution.Flow loans a l k) :
    (due loans a xs).length + paid (rest loans a xs) k.live = paid xs l.live := by
  have cleared : k.live = l.live ∧ ∀ x ∈ l.live, blocks loans a x = false := by
    cases a with
    | release r =>
      cases flow with
      | release clear _ => exact ⟨rfl,fun x h => by simp [blocks,clear x h]⟩
    | _ => cases flow; exact ⟨rfl,fun _ _ => rfl⟩
  rw [cleared.1]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ l.live
    · simpa [due,rest,paid,cleared.2 x h,h] using ih
    · cases b : blocks loans a x <;> simp [due,rest,paid,b,h] at ih ⊢ <;> omega

private theorem decrease (offer : frontier p = .offered a) (bit : Bool) :
    (next p bit).depth < p.depth := by
  cases p with
  | pure => cases offer
  | seq => exact Nat.lt_succ_self _
  | receive => cases bit <;> simp [next,Branch.Program.depth] <;> omega

private theorem no_fork (h : fork p = false) : next p true = next p false := by
  cases p <;> simp_all [fork,next]

-- The lower bound counts arbitrary attempts and host events. Only a
-- committed poll can advance the syntax, and only one key can finish at once.
private theorem lower (nd : xs.Nodup) (depth : p.depth ≤ n)
    (diff : view loans p s l es ≠ view loans q s l es) :
    ∃ u, search loans n xs p q = some u ∧
      u.events.length ≤ es.length + paid xs l.live := by
  induction es generalizing n p q s l xs with
  | nil =>
    simp [view,execute] at diff
    rw [search.eq_def,ite_eq_right diff]
    exact ⟨_,rfl,Nat.zero_le _⟩
  | cons e es ih =>
    by_cases same : frontier p = frontier q
    case neg =>
      rw [search.eq_def,ite_eq_right same]
      exact ⟨_,rfl,Nat.zero_le _⟩
    cases e with
    | host e =>
      by_cases allowed : Execution.HostAllowed loans s e
      case neg => simp [view,execute,advance,allowed] at diff
      cases h : Lifetime.advance loans l e with
      | none => simp [view,execute,advance,allowed,h] at diff
      | some after =>
        have change := Lifetime.advance_iff.mp h
        rw [host allowed change,host allowed change] at diff
        obtain ⟨u,found,le⟩ := ih nd depth diff
        have := paid_host nd change
        exact ⟨_,found,by simp only [List.length_cons]; omega⟩
    | poll act r =>
      cases h : frontier p with
      | returned v =>
        have right := same.symm.trans h
        cases p <;> cases h
        cases q <;> cases right
        exact False.elim (diff rfl)
      | offered a =>
        rw [poll h,poll (same.symm.trans h)] at diff
        by_cases agree : act = a
        case neg => simp [agree] at diff
        subst act
        by_cases ok : r.observation.control = .ok
        case neg =>
          simp only [ite_eq_right ok] at diff
          obtain ⟨_,found,le⟩ := ih nd depth diff
          exact ⟨_,found,by simp only [List.length_cons]; omega⟩
        simp only [ite_eq_left ok] at diff
        cases valid : a.advance s with
        | none => simp [valid] at diff
        | some mid =>
          cases flow : Execution.retire loans a l with
          | none => simp [valid,flow] at diff
          | some after =>
            simp only [valid,flow] at diff
            have cost := paid_commit (xs := xs) (Execution.retire_iff.mp flow)
            have less := decrease h r.value
            cases n with
            | zero => omega
            | succ m =>
              have keep : (rest loans a xs).Nodup := List.filter_sublist.nodup nd
              obtain ⟨u,found,le⟩ := ih (n := m) keep (by omega) diff
              rw [search.eq_def,ite_eq_left same,h]
              let f := fun bit => (search loans m (rest loans a xs) (next p bit) (next q bit)).map
                (push (due loans a xs) a bit)
              have bounded : ∃ v, alternatives p q f = some v ∧
                  v.events.length ≤ (push (due loans a xs) a r.value u).events.length := by
                apply minimal (bit := r.value)
                · intro left right
                  unfold f
                  rw [no_fork left,no_fork right]
                  cases search loans m (rest loans a xs) (next p false) (next q false) <;> simp [push]
                · simp [f,found]
              obtain ⟨v,took,limit⟩ := bounded
              exact ⟨v,took,by simp only [push,terminals,List.length_append,List.length_map,
                List.length_cons] at limit ⊢; omega⟩

private theorem settle (nd : xs.Nodup) (live : xs ⊆ l.live) :
    ∃ clean : Lifetime.State, clean.retired = l.retired ∧
      (∀ y, y ∈ clean.live ↔ y ∈ l.live ∧ y ∉ xs) ∧
      ∀ p s es, view loans p s l (terminals xs ++ es) = view loans p s clean es := by
  induction xs generalizing l with
  | nil => exact ⟨l,rfl,by simp,fun _ _ _ => rfl⟩
  | cons key xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have pending := live (List.mem_cons_self (a := key) (l := xs))
    have sub : xs ⊆ (l.complete key false).live := by
      intro y mem
      have ne : y ≠ key := by intro h; exact fresh (h ▸ mem)
      simp [Lifetime.State.complete,ne,live (List.mem_cons_of_mem key mem)]
    obtain ⟨clean,same,remaining,read⟩ := ih tail sub
    refine ⟨clean,same,?_,?_⟩
    · intro y
      simp [remaining,Lifetime.State.complete,and_assoc]
    · intro p s es
      have step : Lifetime.Step loans l (.cqe key false) (l.complete key false) := .cqe pending
      exact (host (e := .cqe key false) (p := p) (s := s) (es := terminals xs ++ es) trivial step).trans (read p s es)

/-- Drain precisely the keys that prevent this action. Unrelated work
    can stay live. A key lending several resources finishes only once. -/
private theorem commit (valid : a.Valid s mid) (wf : s.WF) (fresh : Fresh s l)
    (nd : xs.Nodup) (live : ∀ x, x ∈ l.live ↔ x ∈ xs) (loans : Loans) :
    ∃ k : Lifetime.State, Fresh mid k ∧ (∀ x, x ∈ k.live ↔ x ∈ rest loans a xs) ∧
      ∀ p b w, frontier p = .offered a →
        view loans p s l (push (due loans a xs) a b w).events =
          view loans (next p b) mid k w.events := by
  obtain ⟨clean,same,mem,read⟩ := settle (loans := loans) (l := l)
    (xs := due loans a xs) (List.filter_sublist.nodup nd)
    (fun x h => (live x).mpr (List.mem_filter.mp h).1)
  have kept : ∀ x, x ∈ clean.live ↔ x ∈ rest loans a xs := by
    intro x
    simp [mem,live,due,rest]
    by_cases h : x ∈ xs <;> simp [h]
  have step : ∃ k, Execution.Flow loans a clean k ∧ k.live = clean.live ∧ Fresh mid k := by
    have safe : Fresh s clean := fun x h => same ▸ fresh x h
    cases valid with
    | @release _ slot _ owns =>
      have clear : Lifetime.Clear loans clean slot := by
        intro key present
        have h := (List.mem_filter.mp ((kept key).mp present)).2
        simpa [blocks] using h
      refine ⟨_,Lifetime.Step.release clear (safe _ owns),rfl,?_⟩
      intro r inside gone
      rcases List.mem_cons.mp gone with eq | old
      · subst r
        exact (Sequence.Action.Valid.release_consumed (.release owns) wf) inside
      · exact safe r (List.mem_of_mem_erase inside) old
    | send | recv | close => exact ⟨clean,rfl,rfl,safe⟩
  obtain ⟨k,flow,saved,after⟩ := step
  refine ⟨k,after,by rw [saved]; exact kept,?_⟩
  intro p b w here
  rw [push,read,poll here]
  simp [Sequence.Action.advance_iff.mpr valid,Execution.retire_iff.mpr flow]

def Shows (loans : Loans) (p q : Program) (s : State) (l : Lifetime.State) (w : Witness) : Prop :=
  w.original ≠ w.proposed ∧ ∃ t k,
    view loans p s l w.events = some (w.original,t,k) ∧
    view loans q s l w.events = some (w.proposed,t,k)

private theorem sound (found : search loans n xs p q = some w) (typed : Typed p s out)
    (wf : s.WF) (fresh : Fresh s l) (nd : xs.Nodup) (live : ∀ x, x ∈ l.live ↔ x ∈ xs) :
    Shows loans p q s l w := by
  induction n generalizing xs p q s l w <;> rw [search.eq_def] at found <;> split at found
  case zero.isTrue => contradiction
  case zero.isFalse ne =>
    cases Option.some.inj found
    exact ⟨ne,s,l,rfl,rfl⟩
  case succ.isFalse ne =>
    cases Option.some.inj found
    exact ⟨ne,s,l,rfl,rfl⟩
  case succ.isTrue n ih same =>
    cases h : frontier p with
    | returned => simp [h] at found
    | offered a =>
      rw [h] at found
      obtain ⟨bit,answer⟩ := chosen found
      obtain ⟨v,ok,eq⟩ := Option.map_eq_some_iff.mp answer
      subst w
      obtain ⟨mid,valid,tails⟩ := EndpointBehavior.typed_offer typed h
      obtain ⟨k,safe,kept,read⟩ := commit valid wf fresh nd live loans
      obtain ⟨ne,t,last,left,right⟩ :=
        ih ok (tails bit) (valid.preserves_wf wf) safe (List.filter_sublist.nodup nd) kept
      exact ⟨ne,t,last,(read p bit v h).trans left,(read q bit v (same.symm.trans h)).trans right⟩

theorem Shows.differs (h : Shows loans p q s l w) :
    view loans p s l w.events ≠ view loans q s l w.events := by
  obtain ⟨ne,_,_,a,b⟩ := h
  simp [a,b,ne]

theorem shortest_sound (typed : Typed p s out) (wf : s.WF)
    (fresh : Fresh s l) (nd : l.live.Nodup) (found : shortest loans l p q = some w) :
    Shows loans p q s l w :=
  sound found typed wf fresh nd fun _ => Iff.rfl

theorem shortest_minimal (nd : l.live.Nodup) (diff : view loans p s l es ≠ view loans q s l es) :
    ∃ t, shortest loans l p q = some t ∧ t.events.length ≤ es.length := by
  have zero : paid l.live l.live = 0 := by
    simp [paid,List.filter_eq_nil_iff]
  simpa only [shortest,zero,Nat.add_zero] using lower nd (Nat.le_refl _) diff

theorem shortest_none_iff (typed : Typed p s out) (wf : s.WF)
    (fresh : Fresh s l) (nd : l.live.Nodup) :
    shortest loans l p q = none ↔ EndpointBehavior.normal p = EndpointBehavior.normal q := by
  rw [← EndpointBehavior.physical_iff (loans := loans) typed wf fresh]
  constructor
  · intro absent es f after k
    rw [← view_iff,← view_iff]
    by_cases same : view loans p s l es = view loans q s l es
    · rw [same]
    obtain ⟨_,found,_⟩ := shortest_minimal nd same
    cases absent.symm.trans found
  · intro equiv
    cases h : shortest loans l p q with
    | none => rfl
    | some t =>
      obtain ⟨ne,after,k,left,right⟩ := shortest_sound typed wf fresh nd h
      have other := view_iff.mpr ((equiv _ _ _ _).mp (view_iff.mp left))
      simp [right,Ne.symm ne] at other

end Koto.EditWitness
