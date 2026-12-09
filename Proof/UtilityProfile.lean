import Proof.CallbackFactory

/-! The ordinary pure utility certificate measures one complete use. Recover
    the two costs observable by a client that can cache the returned value. -/
namespace Koto.RecursiveFunctions.Usage.Identity

open Koto.RecursiveFunctions.Relation (Cost one)
open Roles (liftRun cancel uniqueReturn)

structure CallProfile where
  setup : Nat
  perCall : Nat
  deriving DecidableEq, Repr

def Charges (e : Term) (price : CallProfile) : Prop :=
  Typed [] e scheme ∧ ∃ f, SourceRun price.setup e f ∧ Value f ∧
    SourceRun price.perCall (unitCall f) .unit

private theorem bind_value (x : Option α) (f : α → β) :
    (x.bind (fun a => some (f a))).isSome = x.isSome := by cases x <;> rfl

private theorem initialized_probe (fuel : Nat) (e : Term) :
    (evaluate fuel (probe e)).isSome = true → (evaluate fuel e).isSome = true := by
  induction fuel generalizing e with
  | zero => simp [evaluate,probe,isValue]
  | succ fuel ih =>
    cases ready : isValue e with
    | true => simp [evaluate,ready]
    | false =>
      cases step : advance e with
      | none => simp [evaluate,probe,advance,isValue,ready,step]
      | some m =>
        simpa [evaluate,probe,advance,isValue,ready,step,bind_value] using ih m.next

/-- A successful specialization always has enough fuel to evaluate the
    producer on its own. No additional admission test is needed. -/
theorem initialized (ok : (specialization s fuel).isSome = true) :
    (evaluate fuel s.raw).isSome = true := by
  cases src : s.elaborate [] with
  | none => simp [specialization,src] at ok
  | some d =>
    cases prog : d.atType scheme with
    | none => simp [specialization,src,prog] at ok
    | some p =>
      rw [← p.property]
      apply initialized_probe
      cases run : evaluate fuel (probe p.val.term) with
      | none => cases chk : check emptyScope p.val <;> simp [specialization,src,prog,certify,chk,run] at ok
      | some x => rfl

def callProfile (s : Source) (fuel : Nat) (ok : (specialization s fuel).isSome = true) : CallProfile :=
  let setup := ((evaluate fuel s.raw).get (initialized ok)).1
  ⟨setup,(specialization s fuel).get ok - setup⟩

theorem checked_profile (s : Source) (fuel : Nat) (ok : (specialization s fuel).isSome = true) :
    Charges s.raw (callProfile s fuel ok) := by
  obtain ⟨⟨p,eq,valid⟩,behavior⟩ := checked_result s fuel ok
  have typed : Typed [] s.raw scheme := eq ▸ valid.typed
  have target := ((behavior (x := Term.unit) Value.unit).1 _ _).mpr ⟨rfl,rfl⟩
  have symbolic := ((target_uniform typed (a := Ty.unit) Typed.unit Value.unit).mp
    target).1
  have whole := ((uniform typed Value.unit).mpr ⟨symbolic,rfl⟩).1
  generalize pairEq : (evaluate fuel s.raw).get (initialized ok) = pair
  obtain ⟨setup,f⟩ := pair
  have run : evaluate fuel s.raw = some (setup,f) := by rw [← pairEq,Option.some_get]
  obtain ⟨take,vf⟩ := evaluate_sound run
  have head := liftRun [.function .unit,.typeArgument] take
  obtain ⟨k,call,total⟩ := cancel head whole Value.unit
  unfold callProfile
  rw [pairEq]
  exact ⟨typed,f,take,vf,by simpa [total,Roles.plug,Roles.Frame.plug,unitCall] using call⟩

/-- A source computation becomes a reusable provider under a Unit lambda. -/
def provider (e : Term) := Term.lam e

private theorem provider_typed (d : Typed [] e scheme) : Typed [] (provider e) Factory.interface := by
  apply Typed.lam
  rw [← sub_id e]
  exact d.values (fun _ => Value.var) (by simp)

private theorem provider_returns (d : Typed [] e scheme) (take : SourceRun a e f) :
    SourceRun (1+a) (Factory.acquire (provider e)) f := by
  have enter := one (Move.beta (e := e) Value.unit)
  rw [closed_sub d] at enter
  exact enter.append take

/-- The experiment calls the provider once and binds its result once. Both
    of these calls are outside the utility's own two measured costs. -/
theorem Charges.repeated (h : Charges e price) (t : Nat) :
    SourceRun ((1+price.setup)+(1+t*price.perCall)) (Factory.experiment t (provider e)) .unit := by
  obtain ⟨typed,f,take,vf,call⟩ := h
  exact Factory.experiment_run (provider_returns typed take) vf (Factory.repeat_run (take.typed typed) vf call t)

private theorem profile_matches (before : Charges p left) (after : Charges q right) (P : Cost) :
    Factory.Matches P (provider p) (provider q) ↔
      P.accepts (1+left.setup) (1+right.setup) ∧ P.accepts left.perCall right.perCall := by
  obtain ⟨hp,f,take,vf,invoke⟩ := before
  obtain ⟨hq,g,fetch,vg,call⟩ := after
  have fwd := provider_returns hp take
  have rev := provider_returns hq fetch
  constructor
  · intro allClients
    obtain ⟨_,_,actual,done,paid,probe⟩ := allClients fwd vf
    obtain ⟨rfl,rfl⟩ := uniqueReturn rev vg actual done
    obtain ⟨_,other,per⟩ := probe invoke
    obtain ⟨rfl,_⟩ := uniqueReturn call .unit other .unit
    exact ⟨paid,per⟩
  · rintro ⟨setup,per⟩ a f' ready vf'
    obtain ⟨rfl,rfl⟩ := uniqueReturn fwd vf ready vf'
    refine ⟨_,g,rev,vg,setup,?_⟩
    intro n use
    obtain ⟨rfl,_⟩ := uniqueReturn invoke .unit use .unit
    exact ⟨_,call,per⟩

/-- Comparing two certified profiles decides replacement in every typed
    erased client of the providers, including clients that cache or reacquire
    the callback. The wrapper contributes one common call per acquisition. -/
theorem profile_improvement (before : Charges p left) (after : Charges q right) :
    TargetClients Cost.noMore Factory.interface (provider p) (provider q) ↔
      right.setup ≤ left.setup ∧ right.perCall ≤ left.perCall := by
  rw [Factory.target_improvement (provider_typed before.1) .lam (provider_typed after.1) .lam,
      profile_matches before after]
  change (1+right.setup ≤ 1+left.setup ∧ right.perCall ≤ left.perCall) ↔ _
  omega

theorem profile_exact (before : Charges p left) (after : Charges q right) :
    TargetClients Cost.exact Factory.interface (provider p) (provider q) ↔ left = right := by
  rw [target_iff_clients (provider_typed before.1) .lam (provider_typed after.1) .lam,
      Factory.exact_cost (provider_typed before.1) .lam (provider_typed after.1) .lam,
      profile_matches before after]
  change (1+left.setup = 1+right.setup ∧ left.perCall = right.perCall) ↔ left = right
  cases left; cases right; simp

end Koto.RecursiveFunctions.Usage.Identity
