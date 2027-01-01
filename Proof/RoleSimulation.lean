import Proof.RoleCursor
import Proof.Synchronization

/-! Worker changes are observable requests. Only kernel administration
    is silent. The original graph is a proof witness, never a component
    of a running replacement worker. -/
namespace Koto.Role.Recursive
open Sequence (Value)
open Kernel (Move Node Term)
open BranchExecution (Event)
open Installed (Host Slots)
open EndpointTarget (table)
open Koto.Role.Execution (initial)

inductive Notice where
  | event (e : Event)
  | change (u : Live.Update)

abbrev Source := Node Value Unit
abbrev Worker := Live.Cursor × Host

def gate : Kernel.Gate Value Unit := ⟨fun _ _ => false,fun _ _ _ _ => false⟩

theorem gate_valid : gate.Valid (signature s ks) (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ arg => arg.elim⟩

def machine (s : Spec) (ks : List Key) (loans : Lifetime.Loans) :
    Observation.Machine Source Notice where
  silent x y := ∃ l, l.events = [] ∧ Move (program s ks) gate loans x l y
  act x e y := match e with
    | .event a => Move (program s ks) gate loans x (.io a) y
    | .change _ => x = y

inductive Dispatch (slots : Slots) (loans : Lifetime.Loans) : Observation.Action Worker Notice where
  | change : Dispatch slots loans (c,h) (.change u) (Live.install u c,h)
  | event : Installed.next (table g) slots i e = some j → Installed.observe loans h e = some k →
      Dispatch slots loans ((g,i),h) (.event e) ((g,j),k)

/-- The same host appears on both sides, including at intermediate
    source states and during a change of address. -/
inductive Related (s : Spec) (g : Branch.Code) (es : Entries) (slots : Slots)
    (loans : Lifetime.Loans) : Source → Worker → Nat → Prop where
  | mk : fits g es i p = true → Matches g i c →
      Sound s es slots loans ⟨.active t,time,h⟩ →
      Pending s (keys es) p t n → (Within s (ready s p) ∧ n ≤ budget s) →
      Related s g es slots loans ⟨.active t,time,h⟩ (c,h) n

variable {s : Spec} {g : Branch.Code} {es : Entries} {slots : Slots}
  {loans : Lifetime.Loans} {m u : Source} {w : Worker} {n : Nat}

theorem Related.sound (rel : Related s g es slots loans m w n) :
    Sound s es slots loans m ∧ m.host = w.2 := by
  cases rel with | mk _ _ safe => exact ⟨safe,rfl⟩

theorem ranked_budget (ok : check s g es = true) (slots : Slots) (loans : Lifetime.Loans) :
    Observation.Ranked (machine s (keys es) loans) (Dispatch slots loans)
      (Related s g es slots loans) (budget s) where
  bound := by rintro _ _ _ ⟨_,_,_,_,bound⟩; exact bound.2
  decrease := by
    rintro _ _ _ _ ⟨fit,same,safe,delay,le⟩ ⟨l,no,move⟩
    have valid := move.preserves_guarded (checked ok) gate_valid safe
    cases move with
    | reduce step =>
      obtain ⟨m,lt,next⟩ := delay.decrease ok fit step
      exact ⟨m,lt,.mk fit same valid next ⟨le.1,Nat.le_trans (Nat.le_of_lt lt) le.2⟩⟩
    | save seen => exact (delay.hidden ok fit seen).elim
    | host | poll => contradiction
  progress := by
    rintro _ _ _ ⟨_,_,_,delay,_⟩
    cases delay with
    | later step _ => exact ⟨_,.silent,rfl,.reduce step⟩
  forward := by
    rintro _ _ _ e _ ⟨fit,same,safe,delay,le⟩ act
    cases e with
    | change u =>
      cases (show _ = _ from act)
      exact ⟨_,_,.change,.mk fit (same.install u) safe delay le⟩
    | event e =>
      change Move _ _ _ _ (.io e) _ at act
      have valid := act.preserves_guarded (checked ok) gate_valid safe
      cases act with
      | host obs =>
        exact ⟨_,_,.event rfl obs,.mk fit same valid delay le⟩
      | poll seen obs =>
        rename_i r _
        have eq := delay.offered seen
        subst_vars
        obtain ⟨_,_,_,_,_,offer,action,next,after,budget,_,pending⟩ :=
          correspond (r := r) ok fit same le.1 safe (.inl ⟨_,seen⟩)
        cases (seen.unique offer).2
        exact ⟨_,_,.event action obs,.mk next after valid pending budget⟩
  backward := by
    rintro _ _ _ _ ⟨fit,same,safe,delay,le⟩ act
    cases act with
    | @change _ _ update => exact ⟨_,_,rfl,.mk fit (same.install update) safe delay le⟩
    | @event _ _ e _ _ _ action obs =>
      cases e with
      | host =>
        cases Option.some.inj action
        have valid := Move.preserves_guarded (checked ok) gate_valid safe (.host obs)
        exact ⟨_,_,Move.host obs,.mk fit same valid delay le⟩
      | poll a r =>
        cases delay
        obtain ⟨fs,_,_,_,_,offer,move,next,after,budget,_,pending⟩ :=
          correspond (a := a) (r := r) ok fit same le.1 safe (.inr (by rw [action]; rfl))
        cases Option.some.inj (move.symm.trans action)
        have valid := Move.preserves_guarded (checked ok) gate_valid safe (.poll offer obs)
        exact ⟨_,_,Move.poll offer obs,.mk next after valid pending budget⟩

theorem ranked (ok : check s g es = true) (slots : Slots) (loans : Lifetime.Loans) :
    Observation.Ranked (machine s (keys es) loans) (Dispatch slots loans)
      (Related s g es slots loans) 3 :=
  let sim := ranked_budget ok slots loans
  { sim with bound := fun rel => Nat.le_trans (sim.bound rel) (peak_bounds (first s)).2 }

def entry (s : Spec) (ks : List Key) : Source :=
  ⟨.active (term ks (.again s.start)),⟨(),0,0⟩,initial s⟩

theorem start (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) :
    Related s g es slots loans (entry s (keys es)) ((g,0),initial s) 1 := by
  obtain ⟨fit,_,shape,phys⟩ := Execution.start (loans := loans) ok schema
  have mem := address fit
  refine .mk fit (.refl _ _) ?_ (.later (invoke mem) .now) ⟨⟨Nat.le_refl _,id⟩,(peak_bounds (first s)).1⟩
  have wf : (initial s).held.Nodup := by rw [phys.held]; exact phys.wf
  exact ⟨trivial,⟨s.owned,some .end⟩,Kernel.Physical.start (s := ⟨s.owned,some .end⟩) wf schema,call mem⟩

end Koto.Role.Recursive
