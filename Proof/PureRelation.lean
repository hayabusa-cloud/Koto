import Proof.RoleContext

/-! Relational substitution for the unrestricted recursive System F core.
    Each index budgets ordinary and recursive calls on the left. Type
    instantiation is free in both the source cost model and its erasure. -/
namespace Koto.RecursiveFunctions.Relation

open Usage (open_one open_two)
open Usage.Roles (cancel uniqueReturn liftRun splitRun)

/-- Independent call counts compose by addition. -/
structure Cost where
  accepts : Nat → Nat → Prop
  refl : ∀ n, accepts n n
  add : ∀ {a b c d}, accepts a b → accepts c d → accepts (a+c) (b+d)

def Cost.exact : Cost := ⟨Eq, Eq.refl, fun h k => by rw [h,k]⟩
def Cost.noMore : Cost := ⟨fun a b => b ≤ a, Nat.le_refl, Nat.add_le_add⟩
def Cost.termination : Cost := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- A type variable may stand for any downward-closed observation of two values. -/
structure Candidate where
  test : Nat → Term → Term → Prop
  down : ∀ {i j x y}, j ≤ i → test i x y → test j x y

structure Related (A : Candidate) (n : Nat) (x y : Term) : Prop where
  left : Value x
  right : Value y
  test : A.test n x y

theorem Related.down (h : Related A n x y) (le : j ≤ n) : Related A j x y :=
  ⟨h.left, h.right, A.down le h.test⟩

/-- Compare every finite return within the index. Unused left calls remain
    available to observe the returned values, even if the right ran faster. -/
def Computes (P : Cost) (A : Candidate) (n : Nat) (e f : Term) : Prop :=
  ∀ {k x}, k ≤ n → SourceRun k e x → Value x →
    ∃ j y, SourceRun j f y ∧ P.accepts k j ∧ Related A (n-k) x y

theorem Computes.down (h : Computes P A n e f) (le : j ≤ n) : Computes P A j e f := by
  intro k x limit run v
  obtain ⟨i,y,other,cost,rel⟩ := h (Nat.le_trans limit le) run v
  exact ⟨i,y,other,cost,rel.down (by omega)⟩

theorem Related.computes (h : Related A n x y) (P : Cost) : Computes P A n x y := by
  intro k z _ run v
  obtain ⟨rfl,rfl⟩ := uniqueReturn (.nil (e := x)) h.left run v
  exact ⟨0,y,.nil,P.refl 0,h⟩

def arrow (P : Cost) (A B : Candidate) : Candidate where
  test n f g := ∀ j ≤ n, ∀ {x y}, Related A j x y → Computes P B j (.app f x) (.app g y)
  down le h j bound := h j (Nat.le_trans bound le)

def universal (P : Cost) (body : Candidate → Candidate) : Candidate where
  test n f g := ∀ A, Computes P (body A) n (.inst f) (.inst g)
  down le h A := Computes.down (h A) le

def ground : Candidate := ⟨fun _ x y => x = .unit ∧ y = .unit, fun _ h => h⟩

def extend (A : Candidate) (ρ : Nat → Candidate) : Nat → Candidate
  | 0 => A
  | i+1 => ρ i

def interp (P : Cost) : Ty → (Nat → Candidate) → Candidate
  | .var i, ρ => ρ i
  | .unit, _ => ground
  | .arr a b, ρ => arrow P (interp P a ρ) (interp P b ρ)
  | .all b, ρ => universal P (fun A => interp P b (extend A ρ))

theorem interp_rename (P : Cost) (t : Ty) (r : Nat → Nat) (ρ : Nat → Candidate) :
    interp P (t.rename r) ρ = interp P t (ρ ∘ r) := by
  induction t generalizing r ρ with
  | var | unit => rfl
  | arr a b ha hb => simp only [Ty.rename, interp, ha, hb]
  | all t ih =>
    apply congrArg (universal P); funext A
    rw [ih]; congr 1; funext i; cases i <;> rfl

theorem interp_sub (P : Cost) (t : Ty) (s : Nat → Ty) (ρ : Nat → Candidate) :
    interp P (t.sub s) ρ = interp P t (fun i => interp P (s i) ρ) := by
  induction t generalizing s ρ with
  | var | unit => rfl
  | arr a b ha hb => simp only [Ty.sub, interp, ha, hb]
  | all t ih =>
    apply congrArg (universal P); funext A
    rw [ih]; congr 1; funext i; cases i with
    | zero => rfl
    | succ i => exact interp_rename P (s i) Nat.succ (extend A ρ)

theorem interp_inst (P : Cost) (b a : Ty) (ρ : Nat → Candidate) :
    interp P (Ty.inst b a) ρ = interp P b (extend (interp P a ρ) ρ) := by
  rw [Ty.inst, interp_sub]; congr 1; funext i; cases i <;> rfl

/-- Substitutions supply values at every index. Their relation is required
    exactly at the variables present in the typing context. -/
structure Environment (P : Cost) (ρ : Nat → Candidate) (ctx : Context)
    (n : Nat) (l r : Nat → Term) : Prop where
  left : ∀ i, Value (l i)
  right : ∀ i, Value (r i)
  lookup : ∀ {i a}, ctx[i]? = some a → Related (interp P a ρ) n (l i) (r i)

theorem Environment.down (h : Environment P ρ ctx n l r) (le : j ≤ n) :
    Environment P ρ ctx j l r :=
  ⟨h.left, h.right, fun look => (h.lookup look).down le⟩

theorem Environment.push (h : Environment P ρ ctx n l r) (arg : Related (interp P a ρ) n x y) :
    Environment P ρ (a::ctx) n (Term.push x l) (Term.push y r) := by
  refine ⟨Usage.push_values arg.left h.left, Usage.push_values arg.right h.right, ?_⟩
  intro i b look
  cases i with
  | zero => cases Option.some.inj look; exact arg
  | succ i => exact h.lookup look

theorem Environment.shift (h : Environment P ρ ctx n l r) (A : Candidate) :
    Environment P (extend A ρ) (RecursiveFunctions.shift ctx) n l r := by
  refine ⟨h.left,h.right,?_⟩
  intro i b look
  simp only [RecursiveFunctions.shift, List.getElem?_map, Option.map_eq_some_iff] at look
  obtain ⟨a,lookup,rfl⟩ := look
  rw [interp_rename]
  exact h.lookup lookup

theorem one (m : Move c e f) : SourceRun c e f := by simpa using SourceRun.cons m SourceRun.nil

/-- Cancel the source prefix on a returning run and pay the two prefixes
    separately. A zero-cost type step preserves the entire remaining index. -/
theorem afterRuns (P : Cost) (A : Candidate) (left : SourceRun c e m) (right : SourceRun d f w)
    (cost : P.accepts c d) (rest : c ≤ n → Computes P A (n-c) m w) :
    Computes P A n e f := by
  intro k z limit run v
  obtain ⟨b,tail,eq⟩ := cancel left run v
  obtain ⟨j,y,other,paid,rel⟩ := rest (by omega) (show b ≤ n-c by omega) tail v
  refine ⟨d+j,y,right.append other,eq ▸ P.add cost paid,?_⟩
  simpa only [eq, Nat.sub_add_eq] using rel

theorem application (fn : Computes P (arrow P A B) n f g) (arg : Computes P A n x y) :
    Computes P B n (.app f x) (.app g y) := by
  intro k z limit run v
  obtain ⟨a,u,b,fr,fu,after,eq⟩ := splitRun [.function x] run v
  obtain ⟨c,w,d,xr,xw,last,eq'⟩ := splitRun [.argument u fu] after v
  obtain ⟨a',u',fr',pf,hf⟩ := fn (show a ≤ n by omega) fr fu
  obtain ⟨c',w',xr',px,hx⟩ := arg (show c ≤ n by omega) xr xw
  have call : Computes P B (n-a-c) (.app u w) (.app u' w') :=
    hf.test (n-a-c) (show n-a-c ≤ n-a by omega) (hx.down (by omega))
  obtain ⟨d',z',last',pc,result⟩ := call (show d ≤ n-a-c by omega) last v
  refine ⟨a'+(c'+d'),z',(liftRun [.function y] fr').append
    ((liftRun [.argument u' hf.right] xr').append last'),?_,?_⟩
  · rw [eq,eq']; exact P.add pf (P.add px pc)
  · simpa only [eq,eq',Nat.sub_add_eq] using result

theorem instantiation (fn : Computes P (universal P body) n f g) (A : Candidate) :
    Computes P (body A) n (.inst f) (.inst g) := by
  intro k z limit run v
  obtain ⟨a,u,b,fr,fu,after,eq⟩ := splitRun [.typeArgument] run v
  obtain ⟨a',u',fr',pf,hf⟩ := fn (show a ≤ n by omega) fr fu
  obtain ⟨b',z',last,pc,result⟩ := hf.test A (show b ≤ n-a by omega) after v
  refine ⟨a'+b',z',(liftRun [.typeArgument] fr').append last, eq ▸ P.add pf pc, ?_⟩
  simpa only [eq,Nat.sub_add_eq] using result

private theorem lambda (P : Cost) (body : ∀ {j x y}, j < n → Related A j x y →
      Computes P B j (e.sub (Term.push x Term.var)) (f.sub (Term.push y Term.var))) :
    Related (arrow P A B) n (.lam e) (.lam f) := by
  refine ⟨.lam,.lam,?_⟩
  intro j bound x y arg
  exact afterRuns P B (one (.beta arg.left)) (one (.beta arg.right)) (P.refl 1)
    (fun enough => body (by omega) (arg.down (by omega)))

private theorem recursive (P : Cost) (body : ∀ {j x y}, j < n →
      Related (arrow P A B) j (.recFun e) (.recFun f) → Related A j x y →
      Computes P B j (e.sub (Term.push x (Term.push (.recFun e) Term.var)))
        (f.sub (Term.push y (Term.push (.recFun f) Term.var)))) :
    Related (arrow P A B) n (.recFun e) (.recFun f) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨.recFun,.recFun,?_⟩
    intro j bound x y arg
    refine afterRuns P B (one (.call arg.left)) (one (.call arg.right)) (P.refl 1) ?_
    intro enough
    have lt : j-1 < n := by omega
    intro k z boundRun run v
    exact body lt (ih (j-1) lt (fun k => body (by omega))) (arg.down (by omega)) boundRun run v

/-- Every typing derivation preserves related substitutions. The application
    and instantiation rules impose no restriction on the client's types. -/
theorem fundamental (P : Cost) (d : Typed ctx e t) (env : Environment P ρ ctx n l r) :
    Computes P (interp P t ρ) n (e.sub l) (e.sub r) := by
  induction d generalizing ρ n l r with
  | var h => exact (env.lookup h).computes P
  | unit => exact (Related.computes (A := ground) ⟨.unit,.unit,rfl,rfl⟩ P)
  | lam _ ih =>
    refine Related.computes ?_ P
    apply lambda P
    intro j x y lt arg
    rw [open_one,open_one]
    exact ih ((env.down (by omega)).push arg)
  | @recFun a b _ _ _ ih =>
    refine Related.computes ?_ P
    apply recursive P
    intro j x y lt self arg
    rw [open_two,open_two]
    exact ih (((env.down (by omega)).push (a := .arr a b) self).push arg)
  | app _ _ fn arg => exact application (fn env) (arg env)
  | tabs hv _ ih =>
    refine Related.computes ?_ P
    refine ⟨.tabs (hv.sub env.left),.tabs (hv.sub env.right),?_⟩
    intro A
    exact afterRuns P _ (one (.typeBeta (hv.sub env.left))) (one (.typeBeta (hv.sub env.right)))
      (P.refl 0) (fun _ => ih (env.shift A))
  | inst _ a ih =>
    rw [interp_inst]; exact instantiation (ih env) (interp P a ρ)

end Koto.RecursiveFunctions.Relation
