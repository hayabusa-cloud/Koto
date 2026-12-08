import Proof.SymbolicEvaluator

/-! Type annotations for replay of a pure utility. Source and type variables
    use separate de Bruijn indices. Elaboration witnesses the original term. -/
namespace Koto.RecursiveFunctions.Usage

inductive Source where
  | var (index : Nat)
  | unit
  | lam (arg : Ty) (body : Source)
  | recFun (arg result : Ty) (body : Source)
  | app (fn arg : Source)
  | tabs (body : Source)
  | inst (fn : Source) (arg : Ty)
  deriving DecidableEq, Repr

def Source.raw : Source → Term
  | .var i => .var i
  | .unit => .unit
  | .lam _ b => .lam b.raw
  | .recFun _ _ b => .recFun b.raw
  | .app f x => .app f.raw x.raw
  | .tabs b => .tabs b.raw
  | .inst f _ => .inst f.raw

structure Elaboration (ctx : Context) (e : Term) where
  type : Ty
  code : Code ctx type
  source : code.term = e

def Elaboration.atType (d : Elaboration ctx e) (t : Ty) :
    Option {c : Code ctx t // c.term = e} :=
  if eq : d.type = t then some (eq ▸ (⟨d.code,d.source⟩ : {c : Code ctx d.type // c.term = e}))
  else none

def Source.elaborate : (s : Source) → (ctx : Context) → Option (Elaboration ctx s.raw)
  | .var i, ctx => match look : ctx[i]? with
    | some t => some ⟨t,.var i look,rfl⟩
    | none => none
  | .unit, _ => some ⟨.unit,.unit,rfl⟩
  | .lam a b, ctx => do
    let d ← b.elaborate (a::ctx)
    return ⟨_,.lam d.code,congrArg Term.lam d.source⟩
  | .recFun a b e, ctx => do
    let d ← e.elaborate (a::.arr a b::ctx)
    let ⟨body,eq⟩ ← d.atType b
    return ⟨_,.recFun body,congrArg Term.recFun eq⟩
  | .app f x, ctx => do
    let ⟨.arr a b,fn,fe⟩ ← f.elaborate ctx | none
    let d ← x.elaborate ctx
    let ⟨arg,xe⟩ ← d.atType a
    return ⟨b,.app fn arg,by simp [Code.term,Source.raw,fe,xe]⟩
  | .tabs b, ctx => do
    let d ← b.elaborate (shift ctx)
    return ⟨_,.tabs d.code,congrArg Term.tabs d.source⟩
  | .inst f a, ctx => do
    let ⟨.all b,fn,eq⟩ ← f.elaborate ctx | none
    return ⟨Ty.inst b a,.inst fn a,congrArg Term.inst eq⟩

def Code.quote : Code ctx t → Source
  | .var i _ => .var i
  | .unit => .unit
  | @Code.lam a _ _ b => .lam a b.quote
  | @Code.recFun a b _ e => .recFun a b e.quote
  | .app f x => .app f.quote x.quote
  | .tabs b => .tabs b.quote
  | .inst f a => .inst f.quote a

theorem Code.quote_raw (d : Code ctx t) : d.quote.raw = d.term := by
  induction d <;> simp_all [Code.quote,Source.raw,Code.term]

/-- Every fixed elaboration has a replayable annotated source, including
    impredicative applications and recursive bodies. -/
theorem Code.elaborate_quote (d : Code ctx t) :
    d.quote.elaborate ctx = some ⟨t,d,d.quote_raw.symm⟩ := by
  induction d with
  | var i look =>
    simp only [Code.quote,Source.elaborate]
    split
    next hit => cases Option.some.inj (hit.symm.trans look); rfl
    next miss => simp [miss] at look
  | unit => rfl
  | lam _ ih | recFun _ ih | tabs _ ih | inst _ _ ih =>
    simp [Code.quote,Source.elaborate,ih,Elaboration.atType]
  | app _ _ hf hx => simp [Code.quote,Source.elaborate,hf,hx,Elaboration.atType]

namespace Identity

def specialization (s : Source) (fuel : Nat) : Option Nat := do
  let derivation ← s.elaborate []
  let p ← derivation.atType scheme
  certify fuel p.val

def Specialized (s : Source) (n : Nat) : Prop :=
    (∃ d : Code [] scheme, d.term = s.raw ∧ Valid emptyScope d) ∧
    ∀ {x}, Value x →
      (∀ k y, (TargetRun k (.app (erase s.raw) (erase x)) y ∧ Value y) ↔
        k = n ∧ y = erase x) ∧
      TargetRun 0 ((Term.var 0).sub (Term.push (erase x) Term.var)) (erase x)

/-- A certificate pins the original source term. The emitted expression is
    variable zero in an environment whose first entry is the supplied value. -/
theorem specialization_sound (ok : specialization s fuel = some n) : Specialized s n := by
  cases src : s.elaborate [] with
  | none => simp [specialization,src] at ok
  | some d =>
    cases prog : d.atType scheme with
    | none => simp [specialization,src,prog] at ok
    | some p =>
      have pass : certify fuel p.val = some n := by simpa [specialization,src,prog] using ok
      obtain ⟨valid,run⟩ := (certificate_exact _).mp ⟨fuel,pass⟩
      refine ⟨⟨p.val,p.property,valid⟩,?_⟩
      intro x val
      rw [← p.property]
      exact ⟨fun _ _ => certified_returns valid.typed run val,.nil⟩

theorem checked_result (s : Source) (fuel : Nat) (pass : (specialization s fuel).isSome = true) :
    Specialized s ((specialization s fuel).get pass) := specialization_sound (Option.some_get pass).symm

/-- For an admissible elaboration, a finite certificate exists exactly when
    an application to the given actual value returns at that call count. -/
theorem discovery (p : Code [] scheme) (ok : Valid emptyScope p) (v : Value x) :
    (∃ fuel, specialization p.quote fuel = some n) ↔
      SourceRun n (.app (.inst p.term) x) x := by
  have replay (fuel : Nat) : specialization p.quote fuel = certify fuel p := by
    unfold specialization
    rw [p.elaborate_quote]
    rfl
  simp only [replay]
  rw [certificate_exact]
  constructor
  · rintro ⟨_,run⟩
    exact ((uniform ok.typed v).mpr ⟨run,rfl⟩).1
  · intro run
    exact ⟨ok,((uniform ok.typed v).mp ⟨run,v⟩).1⟩

end Identity
end Koto.RecursiveFunctions.Usage
