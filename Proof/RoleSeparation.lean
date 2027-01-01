import Proof.RoleKernel
import Proof.Decomposition

/-! One installed layout. Control sees a proposed action, commitment
    and bit. Custody sees physical events and committed releases. Only
    the latter are shared. Both sides must agree before a step occurs. -/
namespace Koto.Role.Recursive
open BranchExecution (Event)
open Installed (Host Slots)
open EndpointTarget (table)
open Observation (Machine Views Family Optional together Ranked Deterministic)
open Koto.Role.Execution (initial input)

inductive Site where
  | control
  | owner

def Signal : Site → Type
  | .control => Sequence.Action × Poll
  | .owner => Lifetime.Event ⊕ Sequence.Resource

def Storage (g : Branch.Code) : Site → Type
  | .control => Fin g.length
  | .owner => Host

def projection : Views Event Signal
  | .control, .host _ => none
  | .control, .poll a r => some (a,input r)
  | .owner, .host e => some (.inl e)
  | .owner, .poll (.release r) reply =>
    if reply.observation.control = .ok then some (.inr r) else none
  | .owner, .poll _ _ => none

def report : Lifetime.Event ⊕ Sequence.Resource → Event
  | .inl e => .host e
  | .inr r => .poll (.release r) ⟨⟨0,.ok⟩,false⟩

def parts (g : Branch.Code) (slots : Slots) (loans : Lifetime.Loans) :
    Family (Storage g) Signal
  | .control => fun i obs j => Installed.named slots obs.1 = true ∧
    target g obs.2 i.val = some (EndpointTarget.actionTag obs.1,j.val)
  | .owner => fun h obs u => Installed.observe loans h (report obs) = some u

abbrev StorageState (g : Branch.Code) := ∀ site, Storage g site

def pack (g : Branch.Code) (i : Fin g.length) (h : Host) : StorageState g
  | .control => i
  | .owner => h

def unpack {g : Branch.Code} (y : StorageState g) : Worker :=
  ((g,(y .control : Fin g.length).val),y .owner)

def fixed (s : Spec) (ks : List Key) (loans : Lifetime.Loans) : Machine Source Event where
  silent := (machine s ks loans).silent
  act x e y := Kernel.Move (program s ks) gate loans x (.io e) y

variable {s : Spec} {g : Branch.Code} {es : Entries} {slots : Slots}
  {loans : Lifetime.Loans} {i j : Nat} {h u : Host} {e : Event}
  {m : Source} {c : Live.Cursor} {n : Nat}

theorem deterministic (g : Branch.Code) (slots : Slots) (loans : Lifetime.Loans) (i : Site) :
    Deterministic (parts g slots loans i) := by
  intro x a y z f b
  cases i with
  | control => exact Fin.ext (Prod.mk.inj (Option.some.inj (f.2.symm.trans b.2))).2
  | owner => exact Option.some.inj (f.symm.trans b)

private theorem control (a b : Fin g.length) :
    Optional (parts g slots loans .control) a (projection .control e) b ↔
      Installed.next (table g) slots a.val e = some b.val := by
  cases e with
  | host =>
    simp only [projection,Optional,Installed.next,Option.some.injEq]
    exact ⟨fun eq => congrArg Fin.val eq,Fin.ext⟩
  | poll act r =>
    cases fetch : (table g)[a.val]? with
    | none => simp [projection,Optional,parts,target,Installed.next,fetch]
    | some row =>
      simp [projection,Optional,parts,target,Installed.next,fetch,input,guard,
        Option.bind_eq_some_iff,and_assoc]

private theorem owner (h u : Host) :
    Optional (parts g slots loans .owner) h (projection .owner e) u ↔
      Installed.observe loans h e = some u := by
  cases e with
  | host => exact Iff.rfl
  | poll a r =>
    cases a with
    | release =>
      by_cases ok : r.observation.control = .ok
      · simp only [projection,ok,ite_true,Optional,parts,report,Installed.observe]
        rfl
      · simp [projection,ok,Optional,Installed.observe]
        rfl
    | _ => simp [projection,Optional,Installed.observe,Koto.Execution.retire] <;> rfl

theorem split {a b : StorageState g} :
    together projection (parts g slots loans) a e b ↔
      Dispatch slots loans (unpack a) (.event e) (unpack b) := by
  constructor
  · intro step
    exact .event ((control _ _).mp (step .control)) ((owner _ _).mp (step .owner))
  · intro act site
    cases act with
    | event step obs =>
      cases site with
      | control => exact (control _ _).mpr step
      | owner => exact (owner _ _).mpr obs

theorem Related.in_range (ok : check s g es = true)
    (rel : Related s g es slots loans m (c,h) n) : c.2 < c.1.length := by
  cases rel with
  | mk fit same =>
    obtain ⟨_,_,_,_,move,_⟩ := step ok ⟨false,false⟩ fit
    obtain ⟨_,current,_⟩ := same.poll move
    obtain ⟨_,fetch,_⟩ := Option.map_eq_some_iff.mp current
    have bound := (List.getElem?_eq_some_iff.mp fetch).choose
    simpa [table] using bound

def Split (s : Spec) (g : Branch.Code) (es : Entries) (slots : Slots) (loans : Lifetime.Loans)
    (m : Source) (y : StorageState g) := Related s g es slots loans m (unpack y)

theorem separated_at (ok : check s g es = true) (slots : Slots) (loans : Lifetime.Loans)
    (limit : budget s ≤ k) :
    Ranked (fixed s (keys es) loans) (together projection (parts g slots loans))
      (Split s g es slots loans) k := by
  have law := ranked_budget ok slots loans
  refine ⟨fun rel => Nat.le_trans (law.bound rel) limit,fun rel one => law.decrease rel one,
    fun rel => law.progress rel,?_,?_⟩
  · intro x y n e u rel act
    obtain ⟨_,m,move,next⟩ := law.forward (e := .event e) (u := u) rel act
    cases move with
    | @event _ _ _ j _ after action obs =>
      exact ⟨pack g ⟨j,next.in_range ok⟩ after,m,split.mpr (.event action obs),next⟩
  · intro x y e v rel act
    exact law.backward rel (split.mp act)

theorem separated (ok : check s g es = true) (slots : Slots) (loans : Lifetime.Loans) :
    Ranked (fixed s (keys es) loans) (together projection (parts g slots loans))
      (Split s g es slots loans) 3 :=
  separated_at ok slots loans (peak_bounds (first s)).2

/-- A checked finite table and the separate owner realize exactly the
    source. The controller cannot read a request identity or completion. -/
theorem distributed (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) :
    Observation.Distributed (fixed s (keys es) loans) (entry s (keys es)) projection (Storage g) 3 := by
  have rel := start ok schema loans
  exact ⟨parts g slots loans,pack g ⟨0,rel.in_range ok⟩ (initial s),_,1,
    deterministic g slots loans,separated ok slots loans,rel⟩

end Koto.Role.Recursive
