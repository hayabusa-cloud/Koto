import Proof.OpenEvaluation

/-! A decision procedure for a finite budget over every closed value
    substitution in the unrestricted pure language. A terminating test
    with the least defined functions transfers step for step. -/
namespace Koto.RecursiveFunctions.CallbackBudget

/-- Pure observations can force a function only by applying it. -/
private inductive Approx : Term → Term → Prop where
  | var : Approx (.var i) (.var i)
  | unit : Approx .unit .unit
  | lam : Approx e f → Approx (.lam e) (.lam f)
  | recFun : Approx e f → Approx (.recFun e) (.recFun f)
  | app : Approx e f → Approx x y → Approx (.app e x) (.app f y)
  | tabs : Approx e f → Approx (.tabs e) (.tabs f)
  | inst : Approx e f → Approx (.inst e) (.inst f)
  | unknown : Value v → Approx loop v

private theorem Approx.value (h : Approx e f) (v : Value e) : Value f := by
  induction h with
  | unknown w => exact w
  | tabs _ ih => cases v with | tabs x => exact .tabs (ih x)
  | _ => cases v <;> constructor

private theorem Approx.rename (h : Approx e f) (r : Nat → Nat) :
    Approx (e.rename r) (f.rename r) := by
  induction h generalizing r with
  | unknown v => exact .unknown (v.rename r)
  | _ => simp only [Term.rename]; constructor <;> apply_assumption

private theorem lift (h : ∀ i, Approx (σ i) (ρ i)) :
    ∀ i, Approx (Term.liftSub σ i) (Term.liftSub ρ i)
  | 0 => .var
  | i+1 => (h i).rename _

private theorem Approx.sub (h : Approx e f) (rel : ∀ i, Approx (σ i) (ρ i))
    (vs : ∀ i, Value (ρ i)) : Approx (e.sub σ) (f.sub ρ) := by
  have up {s : Nat → Term} (v : ∀ i, Value (s i)) : ∀ i, Value (Term.liftSub s i)
    | 0 => .var
    | i+1 => (v i).rename _
  induction h generalizing σ ρ with
  | var => exact rel _
  | unit => exact .unit
  | lam _ ih => exact .lam (ih (lift rel) (up vs))
  | recFun _ ih => exact .recFun (ih (lift (lift rel)) (up (up vs)))
  | app _ _ i j => exact .app (i rel vs) (j rel vs)
  | tabs _ ih => exact .tabs (ih rel vs)
  | inst _ ih => exact .inst (ih rel vs)
  | unknown v => exact .unknown (v.sub vs)

private theorem push (a : Approx x y) (rest : ∀ i, Approx (σ i) (ρ i)) :
    ∀ i, Approx (Term.push x σ i) (Term.push y ρ i)
  | 0 => a
  | i+1 => rest i

/-- The only unmatched step is unfolding the distinguished loop.
    That step leaves the entire evaluation context unchanged. -/
private theorem simulate (step : Step e z) (h : Approx e f) :
    z = e ∨ ∃ w, Step f w ∧ Approx z w := by
  induction step generalizing f with
  | beta v =>
    cases h with
    | app fn x =>
      cases fn with
      | lam body =>
        have arg := x.value v
        exact .inr ⟨_,.beta arg,
          body.sub (push x (fun _ => .var)) (Usage.push_values arg (fun _ => .var))⟩
  | call v =>
    cases h with
    | app fn x =>
      cases fn with
      | unknown => exact .inl rfl
      | recFun body =>
        have arg := x.value v
        exact .inr ⟨_,.call arg,body.sub (push x (push (.recFun body) (fun _ => .var)))
          (Usage.push_values arg (Usage.push_values .recFun (fun _ => .var)))⟩
  | typeBeta v =>
    cases h with
    | inst fn =>
      cases fn with
      | tabs b => exact .inr ⟨_,.typeBeta (b.value v),b⟩
  | fn _ ih =>
    cases h with
    | app a b =>
      rcases ih a with rfl | ⟨_,next,rel⟩
      · exact .inl rfl
      · exact .inr ⟨_,.fn next,.app rel b⟩
  | arg v _ ih =>
    cases h with
    | app a b =>
      rcases ih b with rfl | ⟨_,next,rel⟩
      · exact .inl rfl
      · exact .inr ⟨_,.arg (a.value v) next,.app a rel⟩
  | typeFn _ ih =>
    cases h with
    | inst a =>
      rcases ih a with rfl | ⟨_,next,rel⟩
      · exact .inl rfl
      · exact .inr ⟨_,.typeFn next,.inst rel⟩

private theorem cannot_return (path : TargetRun n e v) (done : Value v) (step : Step e e) :
    False := by
  induction path with
  | nil => exact done.no_step step
  | cons a _ ih => cases deterministic step a; exact ih done step

private theorem transfer (path : TargetRun n e v) (done : Value v) (h : Approx e f) :
    ∃ w, TargetRun n f w ∧ Value w := by
  induction path generalizing f with
  | nil => exact ⟨_,.nil,h.value done⟩
  | cons step tail ih =>
    rcases simulate step h with rfl | ⟨_,next,rel⟩
    · exact (cannot_return tail done step).elim
    obtain ⟨_,run,value⟩ := ih done rel
    exact ⟨_,.cons next run,value⟩

/-- There are no closed values at a bare type variable. An arrow
    always has a value, even when the result has none. -/
def possible : Ty → Bool
  | .var _ => false
  | .unit | .arr .. => true
  | .all t => possible t

def least : Ty → Term
  | .var _ | .unit => .unit
  | .arr .. => loop
  | .all t => .tabs (least t)

private theorem least_typed (ok : possible τ = true) :
    Value (least τ) ∧ Typed [] (least τ) τ := by
  induction τ with
  | var => contradiction
  | unit => exact ⟨.unit,.unit⟩
  | arr => exact ⟨.recFun,loop_type ..⟩
  | all _ ih =>
    obtain ⟨v,t⟩ := ih ok
    exact ⟨.tabs v,.tabs v t⟩

private theorem least_below (v : Value z) (t : Typed [] z τ) :
    possible τ = true ∧ Approx (least τ) z := by
  induction v generalizing τ with
  | var => cases t with | var h => simp at h
  | unit => cases t; exact ⟨rfl,.unit⟩
  | lam => cases t; exact ⟨rfl,.unknown .lam⟩
  | recFun => cases t; exact ⟨rfl,.unknown .recFun⟩
  | tabs _ ih =>
    cases t with
    | tabs _ body =>
      obtain ⟨ok,rel⟩ := ih body
      exact ⟨ok,.tabs rel⟩

def Supplies (Δ : Context) (σ : Nat → Term) :=
  (∀ i, Value (σ i)) ∧ (∀ {i τ}, Δ[i]? = some τ → Typed [] (σ i) τ)

def trial (Δ : Context) (i : Nat) : Term :=
  match Δ[i]? with
  | some τ => least τ
  | none => loop

theorem available : Δ.all possible = true ↔ Supplies Δ (trial Δ) := by
  rw [List.all_eq_true]
  constructor
  · intro ok
    constructor
    · intro i
      unfold trial
      cases h : Δ[i]? with
      | none => exact .recFun
      | some τ => exact (least_typed (ok _ (List.mem_of_getElem? h))).1
    · intro i τ atIndex
      simp only [trial,atIndex]
      exact (least_typed (ok _ (List.mem_of_getElem? atIndex))).2
  · intro h τ mem
    obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp mem
    exact (least_below (h.1 i) (h.2 eq)).1

theorem inhabited_iff : Δ.all possible = true ↔ ∃ σ, Supplies Δ σ := by
  refine ⟨fun ok => ⟨_,available.mp ok⟩,?_⟩
  rintro ⟨σ,h⟩
  apply List.all_eq_true.mpr
  intro τ mem
  obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp mem
  exact (least_below (h.1 i) (h.2 eq)).1

/-- If the trial returns, every supply takes exactly as many steps.
    Different suppliers can still produce different return values. -/
theorem exact_steps {e : Term} (ok : Supplies Δ σ) (run : TargetRun n (e.sub (trial Δ)) v)
    (done : Value v) : ∃ w, TargetRun n (e.sub σ) w ∧ Value w := by
  have rel : ∀ i, Approx (trial Δ i) (σ i) := by
    intro i
    unfold trial
    cases r : Δ[i]? with
    | none => exact .unknown (ok.1 i)
    | some τ => exact (least_below (ok.1 i) (ok.2 r)).2
  have refl : Approx e e := by clear run; induction e <;> constructor <;> assumption
  exact transfer run done (refl.sub rel ok.1)

/-- The last tick exposes the return value. -/
def ticks : Nat → Term → Option Nat
  | 0, _ => none
  | k+1, e => match Kernel.Pure.tick e with
    | .invalid => none
    | .value => some 1
    | .next f => (ticks k f).map Nat.succ

theorem ticks_iff (ty : Typed [] e τ) :
    ticks k e = some m ↔ ∃ n v, TargetRun n e v ∧ Value v ∧ n+1 = m ∧ m ≤ k := by
  induction k generalizing e m with
  | zero => simp [ticks]; omega
  | succ k ih =>
    obtain done | ⟨f,step⟩ := progress ty
    · simp only [ticks,Kernel.Pure.value done,Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨_,_,.nil,done,rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
      · rintro ⟨_,_,path,_,rfl,_⟩
        cases path with
        | nil => rfl
        | cons first => exact (done.no_step first).elim
    simp only [ticks,Kernel.Pure.next step,Option.map_eq_some_iff,ih (preservation step ty)]
    constructor
    · rintro ⟨_,⟨_,_,path,v,rfl,le⟩,rfl⟩
      exact ⟨_,_,.cons step path,v,rfl,Nat.succ_le_succ le⟩
    · rintro ⟨_,_,path,v,rfl,le⟩
      cases path with
      | nil => exact (v.no_step step).elim
      | cons a tail =>
        cases deterministic step a
        exact ⟨_,⟨_,_,tail,v,rfl,Nat.le_of_succ_le_succ le⟩,rfl⟩

theorem finishes_iff (ty : Typed [] e τ) :
    (ticks k e).isSome = true ↔ ∃ n v, TargetRun n e v ∧ Value v ∧ n+1 ≤ k := by
  simp only [Option.isSome_iff_exists,ticks_iff ty]
  exact ⟨fun ⟨_,_,_,path,v,rfl,le⟩ => ⟨_,_,path,v,le⟩,
    fun ⟨_,_,path,v,le⟩ => ⟨_,_,_,path,v,rfl,le⟩⟩

/-- No admissible assignment is distinct from exhausting the budget.
    The caller supplies a typed body. The test itself uses no proofs. -/
def check (Δ : Context) (e : Term) (k : Nat) : Option Bool :=
  if Δ.all possible then some (ticks k (e.sub (trial Δ))).isSome else none

theorem no_inputs : check Δ e k = none ↔ ¬ ∃ σ, Supplies Δ σ := by
  simp [check,← inhabited_iff]

open Koto.Observation Koto.Observation.Inspection
open Kernel.Internal (machine probe)
variable {V W B : Type} (P : Kernel.Program V) (g : Kernel.Gate V W)
  (loans : Lifetime.Loans) (view : V → B) (t : Kernel.Clock W) (h : Installed.Host)

abbrev Fits (k : Nat) (p : Kernel.Term V) :=
  Realizable (observe (machine P g loans) (probe P view))
    ⟨.active p,t,h⟩ (Kernel.Node V W) k

/-- A single finite run decides the budget for an entire inhabited
    interface. The concrete worker can use its original state space. -/
theorem check_iff (ty : Typed Δ e τ) :
    check Δ e k = some true ↔
      (∃ σ, Supplies Δ σ) ∧ ∀ σ, Supplies Δ σ →
        Fits P g loans view t h k (.eval (e.sub σ)) := by
  unfold check
  split
  next ready =>
    have trialOK := available.mp ready
    have typed := ty.values trialOK.1 trialOK.2
    rw [Option.some.injEq,finishes_iff typed]
    constructor
    · rintro ⟨n,v,path,done,le⟩
      refine ⟨⟨_,trialOK⟩,fun σ ok => ?_⟩
      obtain ⟨_,run,value⟩ := exact_steps (e := e) ok path done
      exact (Kernel.OpenEvaluation.worker_iff (xs := .nil) (e := e.sub σ) view rfl
        (ty.values ok.1 ok.2)).mpr ⟨_,_,run,value,le⟩
    · rintro ⟨_,all⟩
      exact (Kernel.OpenEvaluation.worker_iff (xs := .nil) (e := e.sub (trial Δ)) view
        rfl typed).mp (all _ trialOK)
  next empty => simp [← inhabited_iff,empty]

/-- Any checked kernel environment may supply the slots, including one
    with correlated or otherwise restricted choices. -/
theorem admitted (ty : Typed Δ e τ) (accept : check Δ e k = some true)
    (args : Kernel.Arguments.Fits Γ xs Δ) (ρ : Kernel.Assign Γ [] env) :
    Fits P g loans view t h k ((Kernel.Term.runPure e xs).sub env) := by
  obtain ⟨σ,r,v,a⟩ := (args.sub ρ).read
  have works := ((check_iff P g loans view t h ty).mp accept).2 σ ⟨v,a⟩
  have typed := ty.values v a
  exact (Kernel.OpenEvaluation.worker_iff view (Kernel.OpenEvaluation.close_eq r e) typed).mpr
    ((Kernel.OpenEvaluation.worker_iff (xs := .nil) (e := e.sub σ) view rfl typed).mp works)

/-- For a particular host, the converse only needs one realizable
    input, the trial itself. No other independence assumption is needed. -/
theorem host_iff (ty : Typed Δ e τ) (args : Kernel.Arguments.Fits Γ xs Δ)
    (witness : ∃ env, Kernel.Assign Γ [] env ∧
      (xs.sub env).close e = some (e.sub (trial Δ))) :
    check Δ e k = some true ↔
      ∀ env, Kernel.Assign Γ [] env →
        Fits P g loans view t h k ((Kernel.Term.runPure e xs).sub env) := by
  refine ⟨fun ok _ ρ => admitted P g loans view t h ty ok args ρ,?_⟩
  intro all
  obtain ⟨env,ρ,r⟩ := witness
  obtain ⟨σ,_,v,a⟩ := (args.sub ρ).read
  have ready := inhabited_iff.mpr (show ∃ s, Supplies Δ s from ⟨σ,v,a⟩)
  have ok := available.mp ready
  have typed := ty.values ok.1 ok.2
  have run := (Kernel.OpenEvaluation.worker_iff view r typed).mp (all env ρ)
  simp only [check,ready,ite_true,Option.some.injEq]
  exact (finishes_iff typed).mpr run

end Koto.RecursiveFunctions.CallbackBudget
