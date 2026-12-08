import Proof.Audit

/-! The part of a well-formed closing environment visible to future finite endpoints. -/
namespace Koto.Examples.Environment

open Sequence (Ty Value State Result)
open Surface (Context Env lookupType lookup EnvModels specialize)

def Agrees (ctx : Context) (l r : Env) : Prop :=
  ∀ name, lookupType name ctx = some .bool → lookup name l = lookup name r

private def Known (ctx : Context) (l r : Env) : Prop :=
  ∀ name ty, lookupType name ctx = some ty → lookup name l = lookup name r

private theorem unit_value {v : Value} (h : v.type = .unit) : v = .unit := by
  cases v <;> cases h <;> rfl

private theorem known (left : EnvModels l ctx) (right : EnvModels r ctx)
    (bits : Agrees ctx l r) : Known ctx l r := by
  intro x t found
  cases t with
  | bool => exact bits x found
  | unit =>
    obtain ⟨v,lv,vt⟩ := left x .unit found
    obtain ⟨u,ru,ut⟩ := right x .unit found
    rw [lv,ru,unit_value vt,unit_value ut]

private theorem extend (h : Known ctx l r) (x : String) (t : Ty) (v : Value) :
    Known ((x,t)::ctx) ((x,v)::l) ((x,v)::r) := by
  intro name ty found
  by_cases key : name = x
  · simp [lookup,key]
  · simpa [lookup,key] using h name ty (by simpa [lookupType,key] using found)

private theorem eval_eq (e : Surface.Expr) (typed : e.infer ctx = some ty)
    (h : Known ctx l r) : e.eval l = e.eval r := by
  induction e generalizing ty with
  | literal => rfl
  | var x => exact h x ty typed
  | choose b y n ib iy ino =>
    simp only [Surface.Expr.infer] at typed
    split at typed
    next valid =>
      simp only [Surface.Expr.eval,ib valid.1,iy valid.2.1,ino valid.2.2]
    next => contradiction

private theorem specialize_known (typed : Surface.Typed reserved ctx p s out)
    (h : Known ctx l r) : specialize p l = specialize p r := by
  induction typed generalizing l r with
  | pure expr => simp only [specialize,eval_eq _ expr h]
  | action _ _ ih => simp only [specialize,ih h]
  | send expr _ _ ih => simp only [specialize,eval_eq _ expr h,ih h]
  | @define ctx name ty _ _ _ _ _ ok _ ih =>
    simp only [specialize,eval_eq _ ok h]
    congr 1
    funext v
    exact ih (extend h name ty v)
  | @receive ctx name ty _ _ _ _ _ _ _ ih =>
    cases ty with
    | unit => simp only [specialize,ih (extend h name .unit .unit)]
    | bool => simp only [specialize,ih (extend h name .bool (.bool true)),ih (extend h name .bool (.bool false))]
  | branch expr _ _ iy ino => simp only [specialize,eval_eq _ expr h,iy h,ino h]

/-- Every admitted body specializes to the same code tree. The environments
    can have different layouts and different values outside their typing context. -/
theorem all_programs (typed : Surface.Typed reserved ctx p s out)
    (left : EnvModels l ctx) (right : EnvModels r ctx) (bits : Agrees ctx l r) :
    specialize p l = specialize p r :=
  specialize_known typed (known left right bits)

def wire : State := ⟨[],some (.send .bool .end)⟩
def done : Result := ⟨.unit,⟨[],none⟩⟩

def report (name : String) : Surface.Program :=
  let tail := Surface.Program.action .close (.pure (.literal .unit))
  .branch (.var name) (.send (.literal (.bool true)) tail) (.send (.literal (.bool false)) tail)

theorem report_typed (decl : lookupType name ctx = some .bool) :
    Surface.Typed [] ctx (report name) wire done :=
  .branch decl (.send rfl .send (.action .close (.pure rfl)))
    (.send rfl .send (.action .close (.pure rfl)))

/-- Both inputs send one message, close the same session and return Unit. -/
theorem report_image (entry : lookup name env = some (.bool b)) :
    specialize (report name) env = some (.seq (.send (.bool b)) (.seq .close (.pure .unit))) := by
  cases b <;> simp [report,specialize,Surface.Expr.eval,entry]

private theorem lookup_bit (models : EnvModels env ctx) (decl : lookupType name ctx = some .bool) :
    ∃ b, lookup name env = some (.bool b) := by
  obtain ⟨v,look,ty⟩ := models name .bool decl
  cases v with
  | unit => cases ty
  | bool b => exact ⟨b,look⟩

/-- One fixed session and result type suffice to distinguish every
    environment difference observable by any typed finite endpoint. -/
theorem wire_iff (left : EnvModels l ctx) (right : EnvModels r ctx) :
    (∀ p, Surface.Typed [] ctx p wire done →
      (specialize p l).map HandlerCut.frontier = (specialize p r).map HandlerCut.frontier) ↔
    Agrees ctx l r := by
  constructor
  · intro all name decl
    obtain ⟨a,ha⟩ := lookup_bit left decl
    obtain ⟨b,hb⟩ := lookup_bit right decl
    have eq := all (report name) (report_typed decl)
    rw [report_image ha,report_image hb] at eq
    change some (HandlerCut.Frontier.offered (.send (.bool a))) = some (.offered (.send (.bool b))) at eq
    have same : a = b := by simpa using eq
    rw [ha,hb,same]
  · intro bits p typed
    rw [all_programs typed left right bits]

theorem host (typed : Surface.Typed reserved ctx p s out)
    (left : EnvModels l ctx) (right : EnvModels r ctx) (bits : Agrees ctx l r)
    (lp : Surface.Specializes p l a) (rp : Surface.Specializes p r b) :
    HandlerCut.Equivalent loans s life a b := by
  have eq := all_programs typed left right bits
  rw [Surface.specialize_complete lp, Surface.specialize_complete rp] at eq
  cases Option.some.inj eq
  exact EndpointBehavior.physical_equivalent rfl

private def bindBit (b : Bool) : Env := [("b", .bool b)]
private def bitContext : Context := [("b", .bool)]
private theorem models (b) : EnvModels (bindBit b) bitContext := EnvModels.empty.extend "b" (.bool b)

/-- Reflexivity and compatibility with these typed roles force precisely
    the ordinary equality relation on concrete Booleans. -/
theorem concrete_bool (R : Bool → Bool → Prop) (refl : ∀ b, R b b) :
    (∀ a b, R a b → ∀ p, Surface.Typed [] bitContext p wire done →
      (specialize p (bindBit a)).map HandlerCut.frontier =
      (specialize p (bindBit b)).map HandlerCut.frontier) ↔
    ∀ a b, R a b ↔ a = b := by
  constructor
  · intro compatible a b
    constructor
    · intro h
      have same := ((wire_iff (models a) (models b)).mp (compatible a b h)) "b" rfl
      simpa [bindBit,lookup] using same
    · rintro rfl
      exact refl a
  · intro exactRel a b h
    cases (exactRel a b).mp h
    exact fun _ _ => rfl

#koto_audit all_programs
#koto_audit report_typed
#koto_audit report_image
#koto_audit wire_iff
#koto_audit host
#koto_audit concrete_bool

end Koto.Examples.Environment
