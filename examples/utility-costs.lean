import Proof.Audit

namespace Koto.Examples.UtilityCosts
open RecursiveFunctions RecursiveFunctions.Usage RecursiveFunctions.Usage.Identity
open RecursiveFunctions.Relation (Cost one)
open RecursiveFunctions.Usage.Roles (liftRun cancel)

def direct : Source := .tabs (.lam (.var 0) (.var 0))
def perUse : Source := .tabs (.recFun (.var 0) (.var 0) (.app (.lam (.var 0) (.var 0)) (.var 0)))
def atSetup : Source := .app (.lam scheme (.var 0)) direct

theorem direct_cost : Charges direct.raw ⟨0,1⟩ := checked_profile direct 3 (by decide)
theorem per_use_cost : Charges perUse.raw ⟨0,2⟩ := checked_profile perUse 3 (by decide)
theorem setup_cost : Charges atSetup.raw ⟨1,1⟩ := checked_profile atSetup 3 (by decide)

/-- The two example utilities tie on one direct call. Neither improves the
    other in all clients. The direct identity improves both. -/
theorem comparison :
    specialization perUse 3 = specialization atSetup 3 ∧
    ¬ TargetClients Cost.noMore Factory.interface (provider perUse.raw) (provider atSetup.raw) ∧
    ¬ TargetClients Cost.noMore Factory.interface (provider atSetup.raw) (provider perUse.raw) ∧
    TargetClients Cost.noMore Factory.interface (provider perUse.raw) (provider direct.raw) ∧
    TargetClients Cost.noMore Factory.interface (provider atSetup.raw) (provider direct.raw) := by
  rw [profile_improvement per_use_cost setup_cost,profile_improvement setup_cost per_use_cost,
      profile_improvement per_use_cost direct_cost,profile_improvement setup_cost direct_cost]
  decide

/-- A pure client instantiates the callback at its own polymorphic type,
    passes it to itself, then applies the returned callback at Unit. -/
def selfUse := Term.app (.inst (.app (.inst (.var 0)) (.var 0))) .unit

theorem self_application :
    Typed [scheme] selfUse .unit ∧
    evaluate 8 (useValue selfUse perUse.raw) = some (4,.unit) ∧
    evaluate 8 (useValue selfUse direct.raw) = some (2,.unit) := by
  refine ⟨.app (.inst (.app (.inst (.var (a := scheme) rfl) scheme)
    (.var (a := scheme) rfl)) Ty.unit) .unit,by decide,by decide⟩

def spend : Nat → Term → Term
  | 0, e => e
  | s+1, e => .app (.lam (.var 0)) (spend s e)

private theorem spend_typed (s : Nat) (h : Typed [] e scheme) : Typed [] (spend s e) scheme := by
  induction s with
  | zero => exact h
  | succ _ ih => exact .app (.lam (.var rfl)) ih

private theorem spend_run (s : Nat) (v : Value e) : SourceRun s (spend s e) e := by
  induction s with
  | zero => exact .nil
  | succ _ ih =>
    exact (liftRun [.argument (.lam (.var 0)) .lam] ih).append (one (.beta (e := .var 0) v))

private theorem spent (s : Nat) : Charges (spend s direct.raw) ⟨s,1⟩ :=
  ⟨spend_typed s direct_cost.1, direct.raw, spend_run s (.tabs .lam), .tabs .lam,
   (evaluate_sound (show evaluate 2 (unitCall direct.raw) = some (1,.unit) by decide)).1⟩

/-- For every fixed number of uses a typed pair can hide the first regression
    until the next use. The two extra calls acquire and bind the callback. -/
theorem break_even (s t : Nat) :
    SourceRun (s+2+t) (Factory.experiment t (provider (spend s direct.raw))) .unit ∧
    SourceRun (2+2*t) (Factory.experiment t (provider perUse.raw)) .unit ∧
    (2+2*t ≤ s+2+t ↔ t ≤ s) := by
  have a := (spent s).repeated t
  have b := per_use_cost.repeated t
  refine ⟨?_,?_,by omega⟩
  · rwa [show s+2+t = (1+s)+(1+t*1) by omega]
  · rwa [show 2+2*t = (1+0)+(1+t*2) by omega]

def looping := Term.tabs loop

private theorem looping_typed : Typed [] looping scheme := .tabs .recFun (loop_type ..)

private theorem no_call {n : Nat} (run : SourceRun n (unitCall looping) .unit) : False := by
  have enter : SourceRun 0 (unitCall looping) (.app loop .unit) := one (.fn (.typeBeta .recFun))
  obtain ⟨k,body,total⟩ := cancel enter run .unit
  clear total
  have next : SourceRun 1 (.app loop .unit) (.app loop .unit) := one (.call .unit)
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨j,r,eq⟩ := cancel next body .unit
    exact ih j (by omega) r

theorem partial_calls :
    Clients Cost.termination scheme looping direct.raw ∧
    ¬ Clients Cost.termination scheme direct.raw looping := by
  rw [clients_iff_probe looping_typed (.tabs .recFun) direct_cost.1 (.tabs .lam),
      clients_iff_probe direct_cost.1 (.tabs .lam) looping_typed (.tabs .recFun)]
  refine ⟨fun run => False.elim (no_call run),?_⟩
  intro cmp
  obtain ⟨_,other,_⟩ := cmp (evaluate_sound (show evaluate 2 (unitCall direct.raw) = some (1,.unit) by decide)).1
  exact no_call other

#koto_audit comparison
#koto_audit self_application
#koto_audit break_even
#koto_audit partial_calls
end Koto.Examples.UtilityCosts
