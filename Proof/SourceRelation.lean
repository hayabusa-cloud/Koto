import Proof.SourceEntry

/-! Pointwise changes of representation in source programs. The client
    observes the result, requests, action, clock and owner. A rejected
    history must be rejected on both sides. -/
namespace Koto.SourceEntry
open Kernel
open Installed (Slots)
open Sequence (Resource)
variable {V U W : Type}

inductive Related (R : V → U → Prop) : Body V → Body U → Prop where
  | pure : Relational.Atoms R a b → Related R (.pure a A) (.pure b B)
  | letIn : Relational.Atoms R a b → Related R p q →
      Related R (.letIn a A p) (.letIn b B q)
  | bind : Related R p q → Related R r s → Related R (.bind p r) (.bind q s)
  | map : Related R p q → (∀ x y, R x y → R (f x) (g y)) →
      Related R (.map p f A) (.map q g B)
  | thenDo : Related R p q → Related R r s → Related R (.thenDo p r) (.thenDo q s)
  | branch : (∀ x y, R x y → f x = g y) → Relational.Atoms R a b →
      Related R p q → Related R r s → Related R (.branch f a p r) (.branch g b q s)
  | perform : Relational.Atoms R a b → Related R (.perform o a) (.perform o b)
  | handle : Related R p q → Related R (.handle h p) (.handle h q)
  | call : Relational.Atoms R a b → Related R (.call i a) (.call i b)
  | eval : Relational.Operands R xs ys → Related R (.eval e xs τ) (.eval e ys τ)
  | action : Related R (.action a) (.action a)

inductive Clauses (R : V → U → Prop) : ClauseBody V → ClauseBody U → Prop where
  | stop : Related R p q → Clauses R (.stop p) (.stop q)
  | resume : Relational.Atoms R a b → Related R p q → Clauses R (.resume a p) (.resume b q)
  | bind : Related R p q → Clauses R r s → Clauses R (.bind p r) (.bind q s)
  | branch : (∀ x y, R x y → f x = g y) → Relational.Atoms R a b →
      Clauses R p q → Clauses R r s → Clauses R (.branch f a p r) (.branch g b q s)

inductive Waits (R : V → U → Prop) : Retry V → Retry U → Prop where
  | report : Waits R .report .report
  | yieldTo : Related R p q → Waits R (.yieldTo p) (.yieldTo q)
  | backoff : Related R p q → Waits R (.backoff p) (.backoff q)

structure Fronts (R : V → U → Prop) (f : Front V) (g : Front U) : Prop where
  done : ∀ x y, R x y → R (f.done x) (g.done y)
  blocked : ∀ x y, R x y → R (f.blocked x) (g.blocked y)
  more : ∀ x y, R x y → R (f.more x) (g.more y)
  unit : R f.unit g.unit

inductive Boundaries (R : V → U → Prop) : Boundary V → Boundary U → Prop where
  | handler : Related R p q → (∀ i, Relational.Match (Clauses R) (a i) (b i)) →
      Boundaries R (.handler m p a) (.handler m q b)
  | reset : (∀ i, Clauses R (a i) (b i)) → Boundaries R (.reset a) (.reset b)
  | policy : Waits R p q → Fronts R f g → Boundaries R (.policy p f) (.policy q g)

structure RelatedDefinitions (R : V → U → Prop) (D : Definitions V) (E : Definitions U) : Prop where
  method : ∀ i, Related R (D.method i) (E.method i)
  boundary : ∀ h, Boundaries R (D.boundary h) (E.boundary h)
  pureValue : ∀ z, R (D.pureValue z) (E.pureValue z)
  reply : ∀ a b, R (D.reply a b) (E.reply a b)

variable {R : V → U → Prop} {I : Interface V} {D : Definitions V} {E : Definitions U}

theorem Related.lower (h : Related R p q) : Relational.Terms R p.lower q.lower := by
  induction h with
  | pure r => exact .ret r
  | letIn r _ ih => exact .bind (.ret r) ih
  | bind _ _ ih jh => exact .bind ih jh
  | map _ r ih => exact .bind ih (.ret (.map r .var))
  | thenDo _ _ ih jh => exact .bind ih (jh.sub fun _ => .var)
  | branch f a _ _ ih jh => exact .branch f a ih jh
  | perform a => exact .perform a
  | handle _ ih => exact .handle ih
  | call a => exact .call (fun _ _ _ => rfl) a
  | eval xs => exact .runPure xs
  | action => exact .action

theorem Clauses.lower (h : Clauses R p q) : Relational.Arms R p.lower q.lower := by
  induction h with
  | stop a => exact .stop a.lower
  | resume a p => exact .resume a p.lower
  | bind p _ ih => exact .bind p.lower ih
  | branch f a _ _ ih jh => exact .branch f a ih jh

theorem Boundaries.lower (h : Boundaries R p q) :
    Relational.Terms R p.lower.onReturn q.lower.onReturn ∧
    ∀ o, Relational.Clauses R (p.lower.lookup o) (q.lower.lookup o) := by
  cases h with
  | @handler p q a b m r c =>
    refine ⟨r.lower,?_⟩
    have user (i : Question) : Relational.Clauses R
        (((a i).map ClauseBody.lower).map fun x => (m,x))
        (((b i).map ClauseBody.lower).map fun x => (m,x)) := by
      have h := c i
      generalize a i = x, b i = y at *
      cases h with
      | none => exact .none
      | both arm => exact .some arm.lower
    intro o
    cases o with
    | user i => exact user (.user i)
    | ask => exact user .ask
    | _ => exact .none
  | reset c =>
    refine ⟨.ret .var,?_⟩
    intro o
    cases o with
    | shift i => exact .some (c i).lower
    | _ => exact .none
  | policy waits f =>
    refine ⟨.ret (.map f.done .var),?_⟩
    intro o
    cases o with
    | blocked =>
      cases waits with
      | report => exact .some (.stop (.ret (.map f.blocked .var)))
      | yieldTo p | backoff p =>
        exact .some (.bind p.lower (.resume (.lit f.unit) (.ret .var)))
    | more => exact .some (.stop (.ret (.map f.more .var)))
    | _ => exact .none

theorem RelatedDefinitions.lower (h : RelatedDefinitions R D E) :
    Relational.Programs R D.lower E.lower :=
  ⟨fun i => (h.method i).lower,fun i => (h.boundary i).lower.1,
    fun i => (h.boundary i).lower.2,h.pureValue,h.reply⟩

variable {g : Gate V W} {f : Gate U W} {ambient : W → Prop}
  {slots : Slots} {loans : Lifetime.Loans} {initial : List Resource}
  {X : Port V} {Y : Port (V × U)} {Γ : Context V} {B : Type}
  {left : V → B} {right : U → B}

theorem assignment (a : Assign Γ [] σ) (b : Relational.Env R σ τ) :
    Joint.Assign (Γ.map (Joint.graph R).sort) [] σ τ := by
  intro i A eq
  rw [List.getElem?_map] at eq
  obtain ⟨_,mem,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact Joint.uniform_atoms (a _ _ mem) (b i)

/-- The typing and compatibility derivations are entirely on the source
    side. The contexts are arbitrary related clients of the resulting
    port. No successful input, observation, or run is postulated. -/
theorem fundamental {t : Clock W}
    (wf : WellFormed I D) (env : RelatedDefinitions R D E)
    (gate : g.Valid I ambient) (admit : Relational.Gates R g f)
    (d : Derive I Γ s p X) (pair : Related R p q)
    (a : Assign Γ [] σ) (b : Relational.Env R σ τ)
    (clients : Joint.Stacks (Joint.uniform R I) ((Joint.graph R).port X) ks js Y)
    (world : ambient t.world) (owner : Physical slots loans initial s h)
    (events : Relational.History R ls rs)
    (view : ∀ x y, R x y → left x = right y)
    (visible : Y.result = (Joint.graph R).sort A) :
    let m : Node V W := ⟨.active (plug ks (p.lower.sub σ)),t,h⟩
    let n : Node U W := ⟨.active (plug js (q.lower.sub τ)),t,h⟩
    (execute D.lower g loans m ls = none ∧ execute E.lower f loans n rs = none) ∨
    ∃ x y, execute D.lower g loans m ls = some x ∧ execute E.lower f loans n rs = some y ∧
      SourceStep.Steps D.lower g loans m ls x ∧ SourceStep.Steps E.lower f loans n rs y ∧
      Joint.Cut (Joint.uniform R I) ambient slots loans initial Y x y ∧
      Frontier D.lower g loans (Joint.fst.port Y) x ∧
      Frontier E.lower f loans (Joint.snd.port Y) y ∧
      Relational.read D.lower left x = Relational.read E.lower right y := by
  have observe : Joint.Observes (Joint.uniform R I) Y left right := by
    refine ⟨?_,fun _ _ x y _ arg => view x y arg.2⟩
    rw [visible]
    exact fun x y h => view x y h.2
  have law := Joint.fundamental (Joint.uniform_definitions wf.checked.guarded env.lower)
    (Joint.uniform_gates gate admit) (Joint.uniform_terms d.lower pair.lower)
    (assignment a b) clients world owner events observe
  simp only [SourceStep.steps_iff]
  exact law

/-- An observer can see both refusal and every accepted prefix, including
    the state after an unsuccessful poll. -/
theorem adequacy {t : Clock W}
    (wf : WellFormed I D) (env : RelatedDefinitions R D E)
    (gate : g.Valid I ambient) (admit : Relational.Gates R g f)
    (d : Derive I Γ s p X) (pair : Related R p q)
    (a : Assign Γ [] σ) (b : Relational.Env R σ τ)
    (world : ambient t.world) (owner : Physical slots loans initial s h)
    (events : Relational.History R ls rs) (view : ∀ x y, R x y → left x = right y) :
    (execute D.lower g loans ⟨.active (p.lower.sub σ),t,h⟩ ls).map (Relational.read D.lower left) =
    (execute E.lower f loans ⟨.active (q.lower.sub τ),t,h⟩ rs).map (Relational.read E.lower right) := by
  rcases fundamental (A := X.result) wf env gate admit d pair a b .nil world owner events view rfl
    with ⟨l,r⟩ | ⟨_,_,l,r,_,_,_,_,_,same⟩
  · simp only [plug] at l r
    rw [l,r]; rfl
  · simp only [plug] at l r
    rw [l,r]
    exact congrArg some same

end Koto.SourceEntry
