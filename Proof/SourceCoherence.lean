import Proof.SourceRelation

/-! Changing an unrestricted representation under a named ownership
    binder. The caller supplies data and primitive contracts. Entry,
    matching ownership and agreement on observations follow. -/
namespace Koto.SourceEntry
open Kernel
open Installed (Slots)
open Sequence (Resource)
open LexicalOwnership (Schema)
variable {C A V U W B : Type} {I : Interface V} {D : Definitions V} {E : Definitions U}
  {R : V → U → Prop} {g : Gate V W} {f : Gate U W} {ambient : W → Prop}
  {slots : Slots} {loans : Lifetime.Loans} {Γ : Context V} {s : Schema}
  {u : Inputs V W} {e : Source C A V k} {X : Port V}
  {left : V → B} {right : U → B}

theorem Judgment.unique (d : Judgment I Γ s session e t X)
    (h : Judgment I Ψ s session e t' Y) : t = t' ∧ X = Y := by
  cases d with
  | letOwner arg _ p _ =>
    cases h with
    | letOwner arg' _ q _ =>
      exact ⟨Option.some.inj ((check_iff.mp arg).2.symm.trans (check_iff.mp arg').2),
        p.unique q⟩

/-- Erasure is coherent even when the two derivations choose different
    intermediate value sorts. The whole node is equal before any test. -/
theorem coherence (d : Judgment I Γ s session e t X) (h : Judgment I Ψ s session e t' Y)
    (a : Enter s e u x) (b : Enter s e u y) :
    t = t' ∧ X = Y ∧ x = y := by
  obtain ⟨rfl,rfl⟩ := d.unique h
  cases d with
  | letOwner use read _ _ =>
    obtain ⟨_,_,plan,_⟩ := use.plan
    have canonical := begin_unique read plan u
    exact ⟨rfl,rfl,((canonical x).mp a).trans ((canonical y).mp b).symm⟩

def Inputs.change (u : Inputs V W) (τ : Nat → Atom U) : Inputs U W :=
  ⟨u.owners,u.frame,τ,u.clock⟩

def Source.change (e : Source C A V k) (encode : List A → U) (q : Body U)
    (js : List (Wrapper U)) : Source C A U k :=
  ⟨e.argument,e.policy,e.inspect,encode,q,js⟩

private theorem compare_active {t : Clock W} {h : Installed.Host}
    (wf : WellFormed I D) (env : RelatedDefinitions R D E)
    (gate : g.Valid I ambient) (admit : Relational.Gates R g f)
    (safe : Safe (I.frame initial) ambient slots loans initial X ⟨.active p,t,h⟩)
    (change : Relational.Terms R p q) (events : Relational.History R ls rs)
    (view : ∀ x y, R x y → left x = right y) :
    (execute D.lower g loans ⟨.active p,t,h⟩ ls).map (Relational.read D.lower left) =
    (execute E.lower f loans ⟨.active q,t,h⟩ rs).map (Relational.read E.lower right) := by
  obtain ⟨world,st,physical,typed⟩ := safe
  have defs := Joint.uniform_definitions ((wf.checked.frame initial).guarded) env.lower
  have gates := Joint.uniform_gates (I := I.frame initial)
    (ambient := ambient) ⟨gate.extend,gate.answer⟩ admit
  have cut : Joint.Cut (Joint.uniform R (I.frame initial)) ambient slots loans initial
      ((Joint.graph R).port X) ⟨.active p,t,h⟩ ⟨.active q,t,h⟩ :=
    .atCut world physical (.active (Joint.uniform_terms typed change))
  rcases Joint.soundness defs gates cut events with ⟨l,r⟩ | ⟨_,_,l,r,_,_,next,_⟩
  · rw [l,r]; rfl
  · rw [l,r]
    exact congrArg some (next.read_eq defs
      ⟨fun x y v => view x y v.2,fun _ _ x y _ a => view x y a.2⟩)

/-- One typing derivation suffices for both executions. The second
    implementation may choose new encodings for data, methods, clauses
    and gate tests. The named caller frame and the owner remain exact. -/
theorem owned_adequacy (loans : Lifetime.Loans)
    (typing : Judgment I Γ s session e t X)
    (wf : WellFormed I D) (env : RelatedDefinitions R D E)
    (gate : g.Valid I ambient) (admit : Relational.Gates R g f)
    (inputs : Supplies Γ s slots u) (world : ambient u.clock.world)
    (args : Relational.Env R u.values τ) (encode : ∀ xs, R (e.encode xs) (code xs))
    (body : Related R (surround e.frames e.body) (surround js q))
    (view : ∀ x y, R x y → left x = right y) :
    ∃ a b, (∀ x, Enter s e u x ↔ x = a) ∧
      (∀ y, Enter s (e.change code q js) (u.change τ) y ↔ y = b) ∧
      a.observations = b.observations ∧ a.owner = b.owner ∧ a.caller = b.caller ∧
      Continues I D.lower g ambient slots loans X a a.node ∧
      ∀ ls rs, Relational.History R ls rs →
        (execute D.lower g loans a.node ls).map (Relational.read D.lower left) =
        (execute E.lower f loans b.node rs).map (Relational.read E.lower right) := by
  obtain ⟨a,unique,_,_,ok⟩ := sound loans typing wf inputs gate world
  cases typing with
  | letOwner use read _ _ =>
    obtain ⟨_,_,plan,_⟩ := use.plan
    have canonical := begin_unique read plan u
    have equal := (canonical a).mp ((unique a).mpr rfl)
    subst a
    refine ⟨_,_,unique,begin_unique (e := e.change code q js) read plan (u.change τ),
      rfl,rfl,rfl,ok,?_⟩
    intro ls rs events
    have subst (xs : List A) :
        Relational.Env R (e.close u.values xs) ((e.change code q js).close τ xs) := by
      intro i
      cases i with
      | zero => exact .lit (encode xs)
      | succ i => exact args i
    exact compare_active wf env gate admit ok.live.safe
      (.bind (body.lower.sub (subst _)) .action) events view

end Koto.SourceEntry
