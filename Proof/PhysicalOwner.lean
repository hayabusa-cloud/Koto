import Proof.EndpointExecution
import Proof.PhysicalCut

/-! Derive the installed owner's events from physical inventory changes.
    The record pool, the last use of the data and the endpoint's own
    resources have three different retirement operations. -/
namespace Koto.PhysicalOwner
open Sequence (Action Resource)
open Lifetime (Key Loans)
open Independent (actions reports run)
open Kernel.Sites (Uses)
open BranchExecution (Event)

structure Record where
  key : Key
  connection : Nat
  epoch : Nat
  slot : Nat
  generation : Nat
  blocks : List Nat
  deriving DecidableEq

structure Stock where
  held : List Resource
  issued : List Key := []
  pending : List Record := []
  kept : List Record := []
  retired : List Resource := []

def Stock.host (s : Stock) : Installed.Host :=
  ⟨s.held,{ issued := s.issued, live := s.pending.map Record.key, retired := s.retired }⟩

def Stock.book (s : Stock) (x : Record) : Stock :=
  {s with issued := x.key :: s.issued, pending := x :: s.pending, kept := x :: s.kept}

def Stock.finish (s : Stock) (x : Record) : Stock :=
  {s with pending := s.pending.filter (·.key != x.key)}

def Stock.debit (s : Stock) (x : Record) : Stock :=
  {s with kept := s.kept.erase x}

def Stock.retire (s : Stock) (r : Resource) : Stock :=
  {s with held := s.held.erase r, retired := r :: s.retired}

structure Inventory (rs : List Resource) (s : Stock) : Prop where
  partition : Installed.Partition rs s.host
  owned : s.held.Nodup
  history : s.issued.Nodup
  reserved : ∀ x ∈ s.kept, x.key ∈ s.issued
  retained : ∀ x ∈ s.pending, x ∈ s.kept
  unique : (s.pending.map Record.key).Nodup
  slots : (s.kept.map Record.slot).Nodup

theorem start {rs : List Resource} (wf : rs.Nodup) : Inventory rs {held := rs} :=
  ⟨.start rs,wf,.nil,by simp,by simp,.nil,.nil⟩

abbrev Call := Action × Branch.Reply × Option Key
abbrev Input := Call ⊕ Key

def signal (c : Call) : Option (Key ⊕ Resource) :=
  match c.2.2 with
  | some q => some (.inl q)
  | none => (Kernel.Sites.release c.1 c.2.1).map Sum.inr

def expand : Input → List Event
  | .inr q => [.host (.cqe q false)]
  | .inl (a,r,some q) => [.host (.admit q),.poll a r]
  | .inl (a,r,none) => [.poll a r]

/-- One atomic owner call, including any synchronous callback. A successful
    send publishes the admission before its poll. An unsuccessful attempt
    cannot book a record. Only the provider's final block return is terminal. -/
inductive Step (loans : Loans) : Stock → List Input → Stock → Prop where
  | book (x : Record) (fresh : x.key ∉ s.issued) (free : x.slot ∉ s.kept.map Record.slot)
      (held : ∀ r ∈ loans x.key, r ∈ s.held) (ok : reply.observation.control = .ok) :
      Step loans s [.inl (.send v,reply,some x.key)] (s.book x)
  | finish (x : Record) (live : x ∈ s.pending) :
      Step loans s [.inr x.key] (s.finish x)
  | debit (x : Record) (kept : x ∈ s.kept) (released : x ∉ s.pending) :
      Step loans s [] (s.debit x)
  | retire (r : Resource) (held : r ∈ s.held)
      (clear : ¬Uses s.pending (fun x => loans x.key) r) (ok : reply.observation.control = .ok) :
      Step loans s [.inl (.release r,reply,none)] (s.retire r)
  | poll (a : Action) (reply : Branch.Reply)
      (privateCall : reply.observation.control = .ok → a = .close ∨ ∃ ty, a = .recv ty) :
      Step loans s [.inl (a,reply,none)] s
  | idle : Step loans s [] s

variable {rs : List Resource} {s t : Stock} {loans : Loans} {es : List Input}

theorem Step.preserve (op : Step loans s es t) (inv : Inventory rs s) :
    Inventory rs t := by
  cases op with
  | idle | poll => exact inv
  | book x fresh free =>
    have newKey : x.key ∉ s.pending.map Record.key := by
      intro h
      obtain ⟨y,m,e⟩ := List.mem_map.mp h
      exact fresh (e ▸ inv.reserved y (inv.retained y m))
    refine ⟨inv.partition,inv.owned,List.nodup_cons.mpr ⟨fresh,inv.history⟩,?_,?_,?_,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact .head _
      · exact .tail _ (inv.reserved y m)
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact .head _
      · exact .tail _ (inv.retained y m)
    · exact List.nodup_cons.mpr ⟨newKey,inv.unique⟩
    · exact List.nodup_cons.mpr ⟨free,inv.slots⟩
  | finish x live =>
    exact ⟨inv.partition,inv.owned,inv.history,inv.reserved,
      fun y m => inv.retained y (List.mem_filter.mp m).1,
      inv.unique.sublist ((List.filter_sublist).map _),inv.slots⟩
  | debit x kept released =>
    refine ⟨inv.partition,inv.owned,inv.history,
      fun y m => inv.reserved y (List.mem_of_mem_erase m),?_,inv.unique,
      inv.slots.sublist (List.erase_sublist.map _)⟩
    intro y m
    have ne : y ≠ x := fun e => released (e ▸ m)
    exact (List.mem_erase_of_ne ne).mpr (inv.retained y m)
  | retire r held =>
    refine ⟨⟨?_,?_⟩,inv.owned.erase r,inv.history,inv.reserved,inv.retained,inv.unique,inv.slots⟩
    · intro x
      rw [inv.partition.1]
      by_cases eq : x = r
      · subst x
        simp [Stock.host,Stock.retire,held]
      · simp [Stock.host,Stock.retire,eq,List.mem_erase_of_ne]
    · intro x m
      have ne : x ≠ r := by
        rintro rfl
        exact inv.owned.not_mem_erase m
      exact fun h => (List.mem_cons.mp h).elim ne
        (inv.partition.2 x (List.mem_of_mem_erase m))

theorem clearance (inv : Inventory rs s) (loans : Loans) :
    ∀ r ∈ s.held, (Kernel.Sites.settle loans s.host (.inr r)).isSome ↔
      ¬Uses s.pending (fun x => loans x.key) r := by
  apply (Kernel.Sites.exact_clearance inv.partition loans s.pending _).mpr
  intro r _
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨x.key,List.mem_map_of_mem m,h⟩
  · rintro ⟨q,m,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨x,hx,h⟩

theorem Step.project (op : Step loans s es t) (inv : Inventory rs s) :
    Installed.replay loans s.host (es.flatMap expand) = some t.host := by
  cases op with
  | idle | debit => rfl
  | book x fresh _ held ok =>
    have safe : ∀ r ∈ loans x.key, r ∉ s.retired :=
      fun r m => inv.partition.2 r (held r m)
    simp [expand,Installed.replay,Installed.observe,Stock.host,Stock.book,Execution.HostAllowed,
      Lifetime.advance,Execution.retire,fresh,ok]
    rw [ite_eq_left held,ite_eq_left safe]
    rfl
  | finish x live =>
    have present : x.key ∈ s.pending.map Record.key := List.mem_map_of_mem live
    simp [expand,Installed.replay,Installed.observe,Stock.host,Stock.finish,Execution.HostAllowed,
      Lifetime.advance,Lifetime.State.complete,present,List.filter_map,Function.comp_def]
  | retire r held clear ok =>
    have ready := (Kernel.Sites.release_iff inv.partition held).mp ((clearance inv loans r held).mpr clear)
    have fresh := inv.partition.2 r held
    simp [expand,Installed.replay,Installed.observe,Execution.retire,Lifetime.advance,ok,ready,fresh]
    rfl
  | poll a reply privateCall =>
    by_cases h : reply.observation.control = .ok
    · rcases privateCall h with rfl | ⟨_,rfl⟩ <;>
        simp [expand,Installed.replay,Installed.observe,Execution.retire,h]
    · simp [expand,Installed.replay,Installed.observe,h]

inductive Prefix (loans : Loans) : Stock → List Input → Stock → Prop where
  | nil {a} : Prefix loans a [] a
  | cons {a b c xs ys} : Step loans a xs b → Prefix loans b ys c → Prefix loans a (xs ++ ys) c

def admissions (es : List Input) : List Key :=
  (actions es).filterMap (·.2.2)

private theorem append_replay {h k : Installed.Host} {xs : List Event}
    (first : Installed.replay loans h xs = some k) (ys : List Event) :
    Installed.replay loans h (xs ++ ys) = Installed.replay loans k ys := by
  induction xs generalizing h with
  | nil => cases first; rfl
  | cons x xs ih =>
    simp only [Installed.replay,Option.bind_eq_some_iff] at first
    obtain ⟨m,next,rest⟩ := first
    simp [Installed.replay,next,ih rest]

theorem Prefix.cut (p : Prefix loans s es t) (inv : Inventory rs s) :
    Inventory rs t ∧ Installed.replay loans s.host (es.flatMap expand) = some t.host ∧
    t.issued = (admissions es).reverse ++ s.issued := by
  induction p with
  | nil => exact ⟨inv,rfl,rfl⟩
  | @cons a b c xs ys first _ ih =>
    obtain ⟨valid,replayed,history⟩ := ih (first.preserve inv)
    rw [List.flatMap_append,append_replay (first.project inv)]
    refine ⟨valid,replayed,?_⟩
    rw [history]
    cases first <;> simp [admissions,actions,Sum.getLeft?,Stock.book,Stock.debit,Stock.finish,Stock.retire] <;> rfl

theorem once (p : Prefix loans s es t) (inv : Inventory rs s) :
    (admissions es).Nodup ∧ ∀ q ∈ admissions es, q ∉ s.issued := by
  obtain ⟨v,_,eq⟩ := p.cut inv
  have unique := v.history
  rw [eq,List.nodup_append] at unique
  exact ⟨(List.reverse_perm _).nodup_iff.mp unique.1,
    fun q h m => unique.2.2 q (List.mem_reverse.mpr h) q m rfl⟩

/-- Checking identity coverage is stronger than checking busy resources.
    Another borrower of precisely the same resources cannot hide an omission. -/
theorem missing {x : Record} (present : x ∈ s.pending) (lost : x.key ∉ seen) :
    ¬List.Perm seen s.host.ledger.live :=
  fun same => lost (same.mem_iff.mpr (List.mem_map_of_mem present))

def invoke (g : Branch.Code) (slots : Installed.Slots) (pc : Nat) (c : Call) :=
  Installed.next (EndpointTarget.table g) slots pc (.poll c.1 c.2.1)

theorem worker (g : Branch.Code) (slots : Installed.Slots) (i : Nat) (es : List Input) :
    Installed.drive (EndpointTarget.table g) slots i (es.flatMap expand) =
      run (invoke g slots) i (actions es) := by
  induction es generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a,r,_|q⟩ | q
    · simp [actions,expand,Installed.drive,run,invoke,ih]
    · simp [actions,expand,Installed.drive,Installed.next,run,invoke,ih]
    · exact ih i

open EndpointExecution

theorem initial (checked : Checked bytes g e) :
    e.start.host = (Stock.mk e.start.host.held [] [] [] []).host ∧ e.start.host.held.Nodup := by
  cases checked with
  | finite h _ => exact ⟨rfl,(FiniteText.typed h).2.1⟩
  | recurring h =>
    have ok := (Role.Text.checked h).2.1
    simp only [Role.check,Bool.and_eq_true] at ok
    exact ⟨rfl,List.Pairwise.of_map Resource.name (fun _ _ ne eq => ne (congrArg _ eq))
      (of_decide_eq_true ok.1.1.1.2)⟩

/-- No ledger replay or coverage hypothesis. The worker only checks the
    instructions and replies it can see. The owner generates the rest. -/
theorem reconstruct (checked : Checked bytes g e)
    (p : Prefix loans {held := e.start.host.held} es t)
    (calls : (run (invoke g e.slots) 0 (actions es)).isSome) :
    Kernel.Future e.program Role.Recursive.gate loans e.start (es.flatMap expand) t.host ∧
    Independent.Merge signal (actions es) (reports signal es) es ∧
    Inventory e.start.host.held t ∧ (admissions es).Nodup ∧
    ∀ r ∈ t.held, (Kernel.Sites.settle loans t.host (.inr r)).isSome ↔
      ¬Uses t.pending (fun x => loans x.key) r := by
  obtain ⟨eq,wf⟩ := initial checked
  obtain ⟨inv,replayed,_⟩ := p.cut (start wf)
  refine ⟨(execution checked _ _ _).mpr ⟨?_,?_⟩,Independent.projections _ _,inv,
    (once p (start wf)).1,clearance inv loans⟩
  · rw [worker]
    exact calls
  · exact eq.symm ▸ replayed

end Koto.PhysicalOwner
