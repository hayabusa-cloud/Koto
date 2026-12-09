import Proof.PureRelation

/-! Which local experiment suffices for replacing a reusable pure callback?
    The clients are defined by source typing and actual execution, independently
    of the logical relation. They may discard, duplicate or return functions. -/
namespace Koto.RecursiveFunctions.Usage.Identity

open Koto.RecursiveFunctions.Relation (Cost Related Environment interp Computes fundamental afterRuns one ground)
open Roles (cancel uniqueReturn)

/-- Supply an already evaluated callback to the only free client variable. -/
def useValue (client callback : Term) := client.sub (Term.push callback Term.var)

def unitCall (p : Term) := Term.app (.inst p) .unit

/-- A single terminating application must be matched at the chosen cost. -/
def ProbeOrder (P : Cost) (p q : Term) : Prop :=
  ∀ {n}, SourceRun n (unitCall p) .unit →
    ∃ m, SourceRun m (unitCall q) .unit ∧ P.accepts n m

/-- Every finite Unit observation of every well-typed client must be matched. -/
def Clients (P : Cost) (interface : Ty) (p q : Term) : Prop :=
  ∀ {e}, Typed [interface] e .unit → ∀ {n}, SourceRun n (useValue e p) .unit →
    ∃ m, SourceRun m (useValue e q) .unit ∧ P.accepts n m

private theorem polyForm (d : Typed [] p scheme) (v : Value p) :
    ∃ f, p = .tabs f ∧ Value f := by
  cases v <;> cases d <;> simp_all [scheme]

/-- The same probe supplies the result at every interpretation of the abstract
    type, even when the two arguments differ or the client instantiates at a
    polymorphic type. -/
theorem probe_related (hp : Typed [] p scheme) (vp : Value p)
    (hq : Typed [] q scheme) (vq : Value q) (cmp : ProbeOrder P p q)
    (ρ : Nat → Relation.Candidate) (n : Nat) : Related (interp P scheme ρ) n p q := by
  obtain ⟨f,rfl,vf⟩ := polyForm hp vp
  obtain ⟨g,rfl,vg⟩ := polyForm hq vq
  refine ⟨vp,vq,?_⟩
  intro A
  refine afterRuns P _ (one (.typeBeta vf)) (one (.typeBeta vg)) (P.refl 0)
    (fun _ => Related.computes ?_ P)
  refine ⟨vf,vg,?_⟩
  intro j _ x y arg k z bound run done
  have enter : SourceRun 0 (.app (.inst (.tabs f)) x) (.app f x) := one (.fn (.typeBeta vf))
  obtain ⟨symbol,rfl⟩ := (uniform hp arg.left).mp ⟨by simpa using enter.append run,done⟩
  have actual := ((uniform hp Value.unit).mpr ⟨symbol,rfl⟩).1
  obtain ⟨m,other,paid⟩ := cmp actual
  have symbol' := ((uniform hq Value.unit).mp ⟨other,.unit⟩).1
  have actual' := ((uniform hq arg.right).mpr ⟨symbol',rfl⟩).1
  have enter' : SourceRun 0 (.app (.inst (.tabs g)) y) (.app g y) := one (.fn (.typeBeta vg))
  obtain ⟨b,finish,eq⟩ := cancel enter' actual' arg.right
  exact ⟨m,y,by simpa [eq] using finish,paid,arg.down (by omega)⟩

private theorem probeClient : Typed [scheme] (unitCall (.var 0)) .unit :=
  .app (.inst (.var (a := scheme) rfl) Ty.unit) .unit

theorem clients_of_related (rel : ∀ n, Related (interp P a (fun _ => ground)) n p q) :
    Clients P a p q := by
  intro client typed n run
  have empty : Environment P (fun _ => ground) [] n Term.var Term.var :=
    ⟨fun _ => .var, fun _ => .var, by simp⟩
  have env := empty.push (a := a) (rel n)
  obtain ⟨m,w,actual,paid,result⟩ := fundamental P typed env (Nat.le_refl n) run .unit
  obtain ⟨_,rfl⟩ := result.test
  exact ⟨m,actual,paid⟩

/-- A Unit call is necessary and sufficient across all typed Unit clients of
    closed callback values. A diverging direct call requires no decision oracle. -/
theorem clients_iff_probe (hp : Typed [] p scheme) (vp : Value p)
    (hq : Typed [] q scheme) (vq : Value q) : Clients P scheme p q ↔ ProbeOrder P p q := by
  constructor
  · intro clients n run
    exact clients probeClient run
  · intro cmp; exact clients_of_related (probe_related hp vp hq vq cmp _)

private theorem use_typed (d : Typed [a] e t) (hp : Typed [] p a) (vp : Value p) :
    Typed [] (useValue e p) t := by
  apply d.values (push_values vp (fun _ => Value.var))
  intro i a look
  cases i with
  | zero => cases Option.some.inj look; exact hp
  | succ i => simp at look

private theorem unit_return (d : Typed [] e .unit) :
    TargetRun n (erase e) .unit ↔ SourceRun n e .unit := by
  constructor
  · intro run
    obtain ⟨w,r,v,_⟩ := (returns_exact d).mp ⟨run,.unit⟩
    have ty := r.typed d
    have eq : w = .unit := by cases v <;> cases ty <;> simp_all
    exact eq ▸ r
  · intro r; exact r.erase_exact

/-- Measure the erased program using its own evaluator. -/
def TargetClients (P : Cost) (interface : Ty) (p q : Term) : Prop :=
  ∀ {e}, Typed [interface] e .unit → ∀ {n}, TargetRun n (erase (useValue e p)) .unit →
    ∃ m, TargetRun m (erase (useValue e q)) .unit ∧ P.accepts n m

theorem target_iff_clients (hp : Typed [] p a) (vp : Value p)
    (hq : Typed [] q a) (vq : Value q) : TargetClients P a p q ↔ Clients P a p q := by
  constructor
  · intro target e d n run
    obtain ⟨m,r,paid⟩ := target d run.erase_exact
    exact ⟨m,(unit_return (use_typed d hq vq)).mp r,paid⟩
  · intro source e d n run
    obtain ⟨m,r,paid⟩ := source d ((unit_return (use_typed d hp vp)).mp run)
    exact ⟨m,r.erase_exact,paid⟩

theorem target_clients_iff_probe (hp : Typed [] p scheme) (vp : Value p)
    (hq : Typed [] q scheme) (vq : Value q) : TargetClients P scheme p q ↔ ProbeOrder P p q :=
  (target_iff_clients hp vp hq vq).trans (clients_iff_probe hp vp hq vq)

end Koto.RecursiveFunctions.Usage.Identity
