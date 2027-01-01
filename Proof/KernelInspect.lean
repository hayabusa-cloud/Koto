import Proof.KernelReduction

/-! An executable decision at a closed term. The decision has no typing
    or resource arguments. Progress and the equations below exclude the
    invalid case, even in the presence of unrestricted recursion. -/
namespace Koto.Kernel
namespace Pure
open RecursiveFunctions

inductive Decision where
  | value
  | next (term : RecursiveFunctions.Term)
  | invalid

def tick : RecursiveFunctions.Term → Decision
  | .var _ | .unit | .lam _ | .recFun _ => .value
  | .tabs t => match tick t with
    | .value => .value
    | _ => .invalid
  | .inst t => match tick t with
    | .next u => .next (.inst u)
    | .value => match t with
      | .tabs v => .next v
      | _ => .invalid
    | .invalid => .invalid
  | .app f x => match tick f with
    | .next g => .next (.app g x)
    | .value => match tick x with
      | .next y => .next (.app f y)
      | .value => match f with
        | .lam e => .next (e.sub (RecursiveFunctions.Term.push x RecursiveFunctions.Term.var))
        | .recFun e => .next (e.sub (RecursiveFunctions.Term.push x (RecursiveFunctions.Term.push (.recFun e) RecursiveFunctions.Term.var)))
        | _ => .invalid
      | .invalid => .invalid
    | .invalid => .invalid

theorem value (h : Value e) : tick e = .value := by
  induction h <;> simp_all [tick]

theorem next (h : RecursiveFunctions.Step e f) : tick e = .next f := by
  induction h with
  | beta h | call h | typeBeta h | arg h _ _ => simp_all [tick,value h]
  | fn | typeFn => simp_all [tick]

end Pure

inductive Decision (V : Type) where
  | done (v : V)
  | next (q : Term V)
  | save (op : Op) (v : V) (ks : Stack V)
  | action (a : Sequence.Action) (ks : Stack V)
  | invalid

variable {V : Type} {I : Interface V} {P : Program V}

def inspect (P : Program V) : Term V → Decision V
  | .ret a => match a.read with
    | some v => .done v
    | none => .invalid
  | .call f a => match a.read with
    | some v => .next ((P.code (f v)).sub (single v))
    | none => .invalid
  | .runPure e xs => match xs.close e with
    | none => .invalid
    | some z => match Pure.tick z with
      | .value => .next (.ret (.lit (P.pureValue z)))
      | .next f => .next (.eval f)
      | .invalid => .invalid
  | .branch b a p q => match a.read with
    | some v => .next (if b v then p else q)
    | none => .invalid
  | .perform o a => match a.read with
    | some v => .save o v []
    | none => .invalid
  | .action a => .action a []
  | .bind p k => match inspect P p with
    | .done v => .next (k.sub (single v))
    | .next q => .next (.bind q k)
    | .save o v ks => .save o v (.bind k :: ks)
    | .action a ks => .action a (.bind k :: ks)
    | .invalid => .invalid
  | .handle h p => match inspect P p with
    | .done v => .next ((P.handler h).onReturn.sub (single v))
    | .next q => .next (.handle h q)
    | .save o v ks => match (P.handler h).lookup o with
      | some (m,c) => .next ((c.sub (single v)).fill (capture m h ks))
      | none => .save o v (.handler h :: ks)
    | .action a ks => .action a (.handler h :: ks)
    | .invalid => .invalid

theorem Exposed.inspect (h : Exposed P p o v ks) : Kernel.inspect P p = .save o v ks := by
  induction h <;> simp_all only [Kernel.inspect]

theorem Offer.inspect (h : Offer p a ks) : Kernel.inspect P p = .action a ks := by
  induction h <;> simp_all only [Kernel.inspect]

theorem Step.inspect (h : Step P p q) : Kernel.inspect P p = .next q := by
  induction h with
  | runPure r h => simp only [Kernel.inspect,r,Pure.next h]
  | pureValue r h => simp only [Kernel.inspect,r,Pure.value h]
  | capture seen hit => simp only [Kernel.inspect,seen.inspect,hit]
  | _ => simp_all only [Kernel.inspect]

inductive Describes (P : Program V) : Term V → Decision V → Prop where
  | done : a.read = some v → Describes P (.ret a) (.done v)
  | next : Step P p q → Describes P p (.next q)
  | save : Exposed P p o v ks → Describes P p (.save o v ks)
  | action : Offer p a ks → Describes P p (.action a ks)

theorem inspect_exact (ty : Typed I [] d s p A t) :
    inspect P p = decision ↔ Describes P p decision := by
  constructor
  · rintro rfl
    cases progress P ty with
    | done h => simp only [inspect,h]; exact .done h
    | step h => rw [h.inspect]; exact .next h
    | request h => rw [h.inspect]; exact .save h
    | action h => rw [h.inspect]; exact .action h
  · intro desc
    cases desc with
    | done h => simp only [inspect,h]
    | next h | save h | action h => exact h.inspect

theorem deterministic (x : Step P p q) (y : Step P p r) : q = r :=
  Decision.next.inj (x.inspect.symm.trans y.inspect)

end Koto.Kernel
