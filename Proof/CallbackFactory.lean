import Proof.CallbackClients

/-! A factory may do work before it returns a reusable callback. A caller
    can observe acquisition alone or amortize it over arbitrarily many calls. -/
namespace Koto.RecursiveFunctions.Usage.Identity.Factory

open Koto.RecursiveFunctions.Relation (Cost Related interp ground one)
open Roles (liftRun splitRun uniqueReturn cancel)

def interface : Ty := .arr .unit scheme
def acquire (p : Term) := p.app .unit

/-- Whenever acquisition on the left returns, the right must match both
    the acquisition and every returning probe of that particular value. -/
def Matches (P : Cost) (p q : Term) : Prop :=
  ∀ {a f}, SourceRun a (acquire p) f → Value f →
    ∃ b g, SourceRun b (acquire q) g ∧ Value g ∧ P.accepts a b ∧ ProbeOrder P f g

private theorem acquireTyped (d : Typed [] p interface) : Typed [] (acquire p) scheme :=
  .app d .unit

theorem sound (hp : Typed [] p interface) (vp : Value p)
    (hq : Typed [] q interface) (vq : Value q) (compare : Matches P p q) :
    Clients P interface p q := by
  apply clients_of_related
  intro n
  refine ⟨vp,vq,?_⟩
  intro j _ x y arg a f limit run vf
  obtain ⟨rfl,rfl⟩ := arg.test
  obtain ⟨b,g,other,vg,paid,localTest⟩ := compare run vf
  exact ⟨b,g,other,paid,probe_related (run.typed (acquireTyped hp)) vf
    (other.typed (acquireTyped hq)) vg localTest _ (j-a)⟩

/-- Repeated calls on a single acquired identity, including zero uses. -/
def repeated : Nat → Term → Term
  | 0, _ => .unit
  | t+1, f => .app (.inst f) (repeated t f)

private theorem repeat_sub (t : Nat) (f : Term) (s : Nat → Term) :
    (repeated t f).sub s = repeated t (f.sub s) := by
  induction t <;> simp_all [repeated,Term.sub]

private theorem repeat_typed (t : Nat) (d : Typed ctx f scheme) :
    Typed ctx (repeated t f) .unit := by
  induction t with
  | zero => exact .unit
  | succ _ ih => exact .app (.inst d Ty.unit) ih

/-- Acquire once, then call the returned value exactly t times. -/
def experiment (t : Nat) (p : Term) :=
  Term.app (.lam (repeated t (.var 0))) (acquire p)

private theorem test_typed (t : Nat) : Typed [interface] (experiment t (.var 0)) .unit :=
  .app (.lam (repeat_typed t (.var rfl))) (.app (.var (a := interface) rfl) .unit)

private theorem use_test (t : Nat) (p : Term) :
    useValue (experiment t (.var 0)) p = experiment t p := by
  simp only [useValue,experiment,acquire,Term.sub,repeat_sub]; rfl

theorem repeat_run (d : Typed [] f scheme) (v : Value f)
    (paid : SourceRun n (unitCall f) .unit) (t : Nat) : SourceRun (t*n) (repeated t f) .unit := by
  obtain ⟨g,rfl,vg⟩ : ∃ g, f = .tabs g ∧ Value g := by cases v <;> cases d <;> simp_all [scheme]
  have openType : SourceRun 0 (.inst (.tabs g)) g := one (.typeBeta vg)
  obtain ⟨k,invoke,eq⟩ := cancel (liftRun [.function .unit] openType) paid .unit
  have invoke' : SourceRun n (.app g .unit) .unit := by simpa [eq,Roles.plug,Roles.Frame.plug] using invoke
  induction t with
  | zero => simpa [repeated] using (SourceRun.nil (e := .unit))
  | succ t ih =>
    have start := liftRun [.function (repeated t (.tabs g))] openType
    have next := liftRun [.argument g vg] ih
    simpa only [repeated,Nat.succ_mul,Nat.zero_add,Roles.plug,Roles.Frame.plug] using start.append (next.append invoke')

theorem experiment_run (take : SourceRun a (acquire p) f) (vf : Value f)
    (use : SourceRun k (repeated t f) .unit) : SourceRun (a+(1+k)) (experiment t p) .unit := by
  have bind := one (Move.beta (e := repeated t (.var 0)) vf)
  rw [repeat_sub] at bind
  exact (liftRun [.argument _ Value.lam] take).append (bind.append use)

theorem experiment_split (run : SourceRun n (experiment t p) .unit) :
    ∃ a f k, SourceRun a (acquire p) f ∧ Value f ∧ SourceRun k (repeated t f) .unit ∧ n=a+(1+k) := by
  obtain ⟨a,f,b,take,v,after,eq⟩ := splitRun [.argument _ Value.lam] run .unit
  have bind := one (Move.beta (e := repeated t (.var 0)) v)
  obtain ⟨k,rest,sum⟩ := cancel bind after .unit
  rw [repeat_sub] at rest
  exact ⟨a,f,k,take,v,rest,by omega⟩

private theorem tests (h : Clients P interface p q) (run : SourceRun n (experiment t p) .unit) :
    ∃ m, SourceRun m (experiment t q) .unit ∧ P.accepts n m := by
  rw [← use_test] at run
  obtain ⟨m,other,paid⟩ := h (test_typed t) run
  exact ⟨m,use_test .. ▸ other,paid⟩

private theorem setup_test (h : Clients P interface p q) (take : SourceRun a (acquire p) f)
    (vf : Value f) :
    ∃ b g, SourceRun b (acquire q) g ∧ Value g ∧ P.accepts (a+1) (b+1) := by
  obtain ⟨m,run,paid⟩ := tests h (experiment_run (t := 0) take vf .nil)
  obtain ⟨b,g,k,fetch,vg,zero,eq⟩ := experiment_split run
  obtain ⟨rfl,_⟩ := uniqueReturn (SourceRun.nil (e := .unit)) Value.unit zero .unit
  exact ⟨b,g,fetch,vg,by simpa [eq] using paid⟩

private theorem first_test (h : Clients P interface p q) (take : SourceRun a (acquire p) f)
    (vf : Value f) (fetch : SourceRun b (acquire q) g) (vg : Value g)
    (call : SourceRun n (unitCall f) .unit) :
    ∃ m, SourceRun m (unitCall g) .unit ∧ P.accepts (a+(1+n)) (b+(1+m)) := by
  obtain ⟨j,run,paid⟩ := tests h (experiment_run (t := 1) take vf call)
  obtain ⟨b',g',m,fetch',vg',call',eq⟩ := experiment_split run
  obtain ⟨rfl,rfl⟩ := uniqueReturn fetch vg fetch' vg'
  exact ⟨m,call',eq ▸ paid⟩

/-- If each invocation costs one extra call, the original acquisition
    advantage hides precisely as many uses as it saved calls. -/
theorem one_extra (a b n t : Nat) :
    b+(1+t*(n+1)) ≤ a+(1+t*n) ↔ b+t ≤ a := by rw [Nat.mul_succ]; omega

private theorem repeat_bound (ahead : b ≤ a)
    (budget : b+(1+(a-b+1)*m) ≤ a+(1+(a-b+1)*n)) : m ≤ n := by
  apply Nat.le_of_not_gt
  intro h
  have grow := Nat.mul_le_mul_left (a-b+1) (show n+1 ≤ m by omega)
  rw [Nat.mul_succ] at grow
  omega

/-- Arbitrary higher-order clients improve exactly when acquisition and
    subsequent calls both improve. This includes nonreturn at either stage. -/
theorem improvement (hp : Typed [] p interface) (vp : Value p)
    (hq : Typed [] q interface) (vq : Value q) :
    Clients Cost.noMore interface p q ↔ Matches Cost.noMore p q := by
  refine ⟨?_,sound hp vp hq vq⟩
  intro clients a f take vf
  obtain ⟨b,g,fetch,vg,setup⟩ := setup_test clients take vf
  change b+1 ≤ a+1 at setup
  have ahead : b ≤ a := by omega
  refine ⟨b,g,fetch,vg,ahead,?_⟩
  intro n call
  obtain ⟨m,call',_⟩ := first_test clients take vf fetch vg call
  refine ⟨m,call',?_⟩
  let t := a-b+1
  have left := experiment_run take vf (repeat_run (take.typed (acquireTyped hp)) vf call t)
  have right := experiment_run fetch vg (repeat_run (fetch.typed (acquireTyped hq)) vg call' t)
  obtain ⟨j,run,ok⟩ := tests clients left
  obtain ⟨rfl,_⟩ := uniqueReturn right .unit run .unit
  exact repeat_bound ahead ok

/-- When the client observes exact call counts, discarding the callback
    and using it once separately identify setup and invocation. -/
theorem exact_cost (hp : Typed [] p interface) (vp : Value p)
    (hq : Typed [] q interface) (vq : Value q) :
    Clients Cost.exact interface p q ↔ Matches Cost.exact p q := by
  refine ⟨?_,sound hp vp hq vq⟩
  intro clients a f take vf
  obtain ⟨b,g,fetch,vg,setup⟩ := setup_test clients take vf
  change a+1 = b+1 at setup
  have equal : a = b := by omega
  refine ⟨b,g,fetch,vg,equal,?_⟩
  intro n call
  obtain ⟨m,call',paid⟩ := first_test clients take vf fetch vg call
  change a+(1+n) = b+(1+m) at paid
  exact ⟨m,call',by change n = m; omega⟩

theorem target_improvement (hp : Typed [] p interface) (vp : Value p)
    (hq : Typed [] q interface) (vq : Value q) :
    TargetClients Cost.noMore interface p q ↔ Matches Cost.noMore p q :=
  (target_iff_clients hp vp hq vq).trans (improvement hp vp hq vq)

end Koto.RecursiveFunctions.Usage.Identity.Factory
