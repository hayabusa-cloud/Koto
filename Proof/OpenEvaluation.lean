import Proof.KernelBounds
import Proof.KernelWorker
import Proof.SymbolicReduction

/-! Open pure code runs in the same machine as requests and host actions.
    A pure variable can refer to an operand supplied on resumption. -/
namespace Koto.Kernel.OpenEvaluation

section Substitution
open RecursiveFunctions
variable {Δ : RecursiveFunctions.Context} {σ ρ : Nat → RecursiveFunctions.Term}

private theorem lift (h : ∀ i, i < n → σ i = ρ i) :
    ∀ i, i < n+1 → RecursiveFunctions.Term.liftSub σ i =
      RecursiveFunctions.Term.liftSub ρ i := by
  intro i lt
  cases i with
  | zero => rfl
  | succ i => simp only [RecursiveFunctions.Term.liftSub,h i (Nat.lt_of_succ_lt_succ lt)]

private theorem agree (body : RecursiveFunctions.Typed Δ e τ)
    (h : ∀ i, i < Δ.length → σ i = ρ i) : e.sub σ = e.sub ρ := by
  induction body generalizing σ ρ with
  | var look => exact h _ (List.getElem?_eq_some_iff.mp look).choose
  | unit => rfl
  | lam _ ih => exact congrArg _ (ih (lift h))
  | recFun _ ih => exact congrArg _ (ih (lift (lift h)))
  | app _ _ f x => simp only [RecursiveFunctions.Term.sub,f h,x h]
  | inst _ _ ih => exact congrArg _ (ih h)
  | tabs _ _ ih => exact congrArg _ (ih (by simpa [shift] using h))

/-- Two clients per slot suffice to characterize every type-preserving
    substitution. A variable tests the type and its abstraction tests
    immediate availability as a value. No condition applies beyond Δ. -/
theorem substitution_iff :
    (∀ e τ, RecursiveFunctions.Typed Δ e τ → RecursiveFunctions.Typed [] (e.sub σ) τ) ↔
      ∀ i τ, Δ[i]? = some τ → Value (σ i) ∧ RecursiveFunctions.Typed [] (σ i) τ := by
  constructor
  · intro all i τ atIndex
    refine ⟨?_,all _ _ (.var atIndex)⟩
    have abstracted := all _ _ (.tabs .var (.var
      (show (shift Δ)[i]? = some (τ.rename Nat.succ) by simp [shift,atIndex])))
    cases abstracted with
    | tabs v _ => exact v
  · intro ok e τ body
    let total := fun i => if i < Δ.length then σ i else RecursiveFunctions.Term.var i
    rw [agree (ρ := total) body (fun _ lt => (ite_eq_left lt).symm)]
    apply body.values
    · intro i
      unfold total
      split
      next lt => exact (ok i _ (List.getElem?_eq_getElem lt)).1
      · exact .var
    · intro i a look
      have lt := (List.getElem?_eq_some_iff.mp look).choose
      simpa only [total,ite_eq_left lt] using (ok i a look).2

end Substitution

variable {V W B : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {t : Clock W} {h : Installed.Host} {xs : Arguments V}

theorem close_eq (r : xs.read = some σ) (e) : xs.close e = some (e.sub σ) := by
  cases xs with
  | nil =>
    cases Option.some.inj r
    exact congrArg some (RecursiveFunctions.Usage.sub_id e).symm
  | cons => simp only [Arguments.close,r,Option.map_some]

/-- The open judgment quantifies over all later kernel substitutions.
    The very same assignment works for every pure body in this context. -/
theorem supply (ok : Arguments.Fits Γ xs Δ) (ρ : Assign Γ [] env) :
    ∃ σ, (xs.sub env).read = some σ ∧ ∀ e τ, RecursiveFunctions.Typed Δ e τ →
      (xs.sub env).close e = some (e.sub σ) ∧ RecursiveFunctions.Typed [] (e.sub σ) τ := by
  obtain ⟨σ,r,v,s⟩ := (ok.sub ρ).read
  exact ⟨σ,r,fun e _ body => ⟨close_eq r e,body.values v s⟩⟩

private theorem through (ks : Stack V) (step : Step P p q) :
    Step P (plug ks p) (plug ks q) := by
  induction ks with
  | nil => exact step
  | cons a _ ih =>
    cases a with
    | bind => exact .bind ih
    | handler => exact .handle ih

/-- Closing the operands consumes no extra kernel instruction. Both
    machines enter literally the same residual under the original stack. -/
theorem first (P : Program V) (ks : Stack V) (r : xs.close e = some z)
    (body : RecursiveFunctions.Typed [] z τ) :
    ∃ q, Step P (plug ks (.runPure e xs)) q ∧ Step P (plug ks (.eval z)) q := by
  obtain done | ⟨_,step⟩ := RecursiveFunctions.progress body
  · exact ⟨_,through ks (.pureValue r done),through ks (.value done)⟩
  · exact ⟨_,through ks (.runPure r step),through ks (.eval step)⟩

private theorem history (pStep : Step P p q) (rStep : Step P r q)
    (g : Gate V W) (loans : Lifetime.Loans) (view : V → B)
    (t : Clock W) (h : Installed.Host) (ls : List (Label V W)) :
    (execute P g loans ⟨.active p,t,h⟩ ls).map (Relational.read P view) =
      (execute P g loans ⟨.active r,t,h⟩ ls).map (Relational.read P view) := by
  induction ls generalizing h with
  | nil => simp [execute,Relational.read,pStep.inspect,rStep.inspect]
  | cons l _ ih =>
    cases l with
    | io ev =>
      cases ev with
      | host ev =>
        simp only [execute,advance]
        cases Installed.observe loans h (.host ev) with
        | none => rfl
        | some j => exact ih j
      | poll => simp only [execute,advance,pStep.inspect,rStep.inspect]
    | _ => simp only [execute,advance,pStep.inspect,rStep.inspect]

/-- Compare with a caller which substituted its pure values before entry.
    Even schedules with host activity before the first silent step and
    schedules which are refused give the same result. -/
theorem execution (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (ok : Arguments.Fits Γ xs Δ) (ρ : Assign Γ [] env)
    (body : RecursiveFunctions.Typed Δ e τ) :
    ∃ σ, (xs.sub env).read = some σ ∧
      ∀ (ks : Stack V) (view : V → B) (t : Clock W) (h : Installed.Host) ls,
        (execute P g loans ⟨.active (plug ks ((Term.runPure e xs).sub env)),t,h⟩ ls).map
          (Relational.read P view) =
        (execute P g loans ⟨.active (plug ks (.eval (e.sub σ))),t,h⟩ ls).map
          (Relational.read P view) := by
  obtain ⟨σ,r,typed⟩ := supply ok ρ
  obtain ⟨close,closed⟩ := typed e τ body
  refine ⟨σ,r,fun ks view t h ls => ?_⟩
  obtain ⟨_,left,right⟩ := first P ks close closed
  exact history left right g loans view t h ls

/-- Substituting at the kernel boundary preserves both directions of
    the pure cost theorem. The count charges ordinary and recursive
    calls and erases type applications. -/
theorem erased_calls (ok : Arguments.Fits Γ xs Δ) (ρ : Assign Γ [] env)
    (body : RecursiveFunctions.Typed Δ e τ) :
    ∃ σ, (xs.sub env).read = some σ ∧ ∀ n y,
      RecursiveFunctions.TargetRun n
        ((RecursiveFunctions.erase e).sub (RecursiveFunctions.erase ∘ σ)) y ↔
      ∃ z, RecursiveFunctions.SourceRun n (e.sub σ) z ∧ RecursiveFunctions.erase z = y := by
  obtain ⟨σ,r,typed⟩ := supply ok ρ
  refine ⟨σ,r,fun n y => ?_⟩
  rw [← RecursiveFunctions.erase_sub]
  exact RecursiveFunctions.cost_exact (typed e τ body).2

open Koto.Observation Koto.Observation.Inspection
open Internal (machine probe)
local notation "M" => machine P g loans

/-- A return after exactly n internal steps, with no intervening
    operation by the worker. Independent owner events remain enabled. -/
private inductive Returns (P : Program V) : Term V → Nat → Prop where
  | done : Returns P (.ret (.lit v)) 0
  | step : Step P p q → Returns P q n → Returns P p (n+1)

private theorem silent (step : Step P p q) :
    (M).silent ⟨.active p,t,h⟩ ⟨.active q,t,h⟩ := by
  simp [machine,advance,step.inspect]

private theorem Returns.delay (r : Returns P p n) (t : Clock W) (h : Installed.Host) :
    ∃ u, Delay M ⟨.active p,t,h⟩ n u := by
  induction r with
  | done => exact ⟨_,.nil⟩
  | step step _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons (silent step) tail⟩

private theorem Returns.next (r : Returns P p n)
    (a : (M).silent ⟨.active p,t,h⟩ u) :
    ∃ q m, u = ⟨.active q,t,h⟩ ∧ Returns P q m ∧ m+1 = n := by
  cases r with
  | done => contradiction
  | step step rest => exact ⟨_,_,Internal.commutes.unique a (silent step),rest,rfl⟩

private theorem Returns.reachable (r : Returns P p n)
    (path : Cut M ⟨.active p,t,h⟩ es u) :
    ∃ q m j, u = ⟨.active q,t,j⟩ ∧ Returns P q m ∧ m ≤ n := by
  induction path with
  | start => exact ⟨_,_,_,rfl,r,Nat.le_refl _⟩
  | silent _ a ih =>
    obtain ⟨_,_,_,rfl,rest,le⟩ := ih
    obtain ⟨_,_,rfl,tail,rfl⟩ := rest.next a
    exact ⟨_,_,_,rfl,tail,Nat.le_of_succ_le le⟩
  | @event _ _ c _ _ a ih =>
    obtain ⟨q,m,j,rfl,rest,le⟩ := ih
    obtain ⟨ne,act⟩ := a
    cases c with
    | silent => contradiction
    | resume => contradiction
    | save =>
      cases rest with
      | done => contradiction
      | step step _ => simp [advance,step.inspect] at act
    | io ev =>
      cases ev with
      | poll =>
        cases rest with
        | done => contradiction
        | step step _ => simp [advance,step.inspect] at act
      | host =>
        simp only [advance,Option.map_eq_some_iff] at act
        obtain ⟨_,_,rfl⟩ := act
        exact ⟨_,_,_,rfl,rest,le⟩

private theorem Returns.limit (r : Returns P p n) (d : Delay M ⟨.active p,t,h⟩ i u) :
    i ≤ n := by
  induction i generalizing p n with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    cases d with
    | cons a tail =>
      obtain ⟨_,_,rfl,rest,rfl⟩ := r.next a
      exact Nat.succ_le_succ (ih rest tail)

private theorem Returns.bound_iff (r : Returns P p n) :
    Bounded M ⟨.active p,t,h⟩ k ↔ n ≤ k := by
  constructor
  · intro bound
    obtain ⟨_,d⟩ := r.delay (g := g) (loans := loans) t h
    exact bound .start d
  · intro le es u i v path d
    obtain ⟨_,_,_,rfl,rest,small⟩ := r.reachable path
    exact Nat.le_trans (rest.limit d) (Nat.le_trans small le)

/-- TargetRun counts the steps of its argument. Here the argument
    still contains type applications, so each one costs a tick. -/
private theorem returns (P : Program V) (r : xs.close e = some z)
    (path : RecursiveFunctions.TargetRun n z v) (value : RecursiveFunctions.Value v) :
    Returns P (.runPure e xs) (n+1) := by
  induction path generalizing xs e with
  | nil => exact .step (.pureValue r value) .done
  | cons step _ ih => exact .step (.runPure r step) (ih (xs := .nil) (e := _) rfl value)

private theorem terminates (r : xs.close e = some z) (ty : RecursiveFunctions.Typed [] z τ)
    (limited : ∀ {i u}, Delay M ⟨.active (.runPure e xs),t,h⟩ i u → i ≤ k) :
    ∃ n v, RecursiveFunctions.TargetRun n z v ∧ RecursiveFunctions.Value v ∧ n+1 ≤ k := by
  induction k generalizing e xs z with
  | zero =>
    obtain ⟨_,step,_⟩ := first P [] r ty
    exact False.elim (Nat.not_succ_le_zero _ (limited (.cons (silent step) .nil)))
  | succ k ih =>
    obtain value | ⟨w,step⟩ := RecursiveFunctions.progress ty
    · exact ⟨_,_,.nil,value,Nat.succ_le_succ (Nat.zero_le _)⟩
    have next : ∀ {i u}, Delay M ⟨.active (.eval w),t,h⟩ i u → i ≤ k := by
      intro i u d
      exact Nat.le_of_succ_le_succ (limited (.cons (silent (.runPure r step)) d))
    obtain ⟨_,_,path,value,le⟩ := ih (xs := .nil) (e := w) rfl
      (RecursiveFunctions.preservation step ty) next
    exact ⟨_,_,.cons step path,value,Nat.succ_le_succ le⟩

/-- On a pure invocation by itself the existing worker is optimal.
    A finite budget exists exactly for a returning expression. One
    step exports its value. Host events do not restart the budget. -/
theorem worker_iff (view : V → B) (r : xs.close e = some z)
    (ty : RecursiveFunctions.Typed [] z τ) :
    Realizable (observe M (probe P view)) ⟨.active (.runPure e xs),t,h⟩ (Node V W) k ↔
      ∃ n v, RecursiveFunctions.TargetRun n z v ∧ RecursiveFunctions.Value v ∧ n+1 ≤ k := by
  rw [Internal.node_iff]
  exact ⟨fun bound => terminates r ty (fun d => bound .start d),
    fun ⟨_,_,path,value,le⟩ => (returns P r path value).bound_iff.mpr le⟩

private theorem substitute_steps (path : RecursiveFunctions.TargetRun n e v)
    (values : ∀ i, RecursiveFunctions.Value (σ i)) :
    RecursiveFunctions.TargetRun n (e.sub σ) (v.sub σ) := by
  induction path with
  | nil => exact .nil
  | cons step _ ih =>
    obtain ⟨_,m⟩ := step.label
    exact .cons (RecursiveFunctions.Usage.move_sub m values).step ih

/-- A symbolic execution to a value gives a single tight bound for all
    later operands, independent of their size and of the owner's ledger.
    If execution asks for a variable's behavior, use worker_iff instead. -/
theorem uniform (view : V → B) (ok : Arguments.Fits Γ xs Δ) (ρ : Assign Γ [] env)
    (path : RecursiveFunctions.TargetRun n e v) (value : RecursiveFunctions.Value v) :
    Realizable (observe M (probe P view)) ⟨.active ((Term.runPure e xs).sub env),t,h⟩
      (Node V W) k ↔ n+1 ≤ k := by
  obtain ⟨σ,r,values,_⟩ := (ok.sub ρ).read
  have done := returns P (close_eq r e) (substitute_steps path values) (value.sub values)
  rw [Internal.node_iff]
  exact done.bound_iff

section Bounded
open RecursiveFunctions.Usage (Code Valid Scope Supply kind)
open RecursiveFunctions (Ty Value shift)

variable {κ : Scope} {F : Bound} {Δ : RecursiveFunctions.Context}

/-- A bounded abstraction can capture unrestricted values. Each slot
    supplies a usage derivation independent of the eventual type argument. -/
inductive Captures (Γ : Context V) (κ : Scope) : Arguments V → RecursiveFunctions.Context → Prop where
  | nil : Captures Γ κ .nil []
  | cons : Has Γ a A → kind τ κ = some .unrestricted →
      (∀ x, A x → Value (f x) ∧ ∃ d : Code [] τ, d.term = f x ∧ Valid κ d) →
      Captures Γ κ tail types → Captures Γ κ (.cons a f tail) (τ :: types)

theorem Captures.fits (c : Captures Γ κ xs Δ) : Arguments.Fits Γ xs Δ := by
  induction c with
  | nil => exact .nil
  | cons h _ f _ ih =>
    refine .cons h ?_ ih
    intro x hx
    obtain ⟨v,d,eq,valid⟩ := f x hx
    exact ⟨v,eq ▸ valid.typed⟩

private theorem Captures.load (c : Captures Γ κ xs Δ) (ρ : Assign Γ [] env) :
    ∃ σ, (xs.sub env).read = some σ ∧ (∀ i, Value (σ i)) ∧
      Nonempty (Supply Δ [] σ (fun k => k = κ)) := by
  induction c with
  | nil => exact ⟨_,rfl,fun _ => .var,⟨Supply.id [] _⟩⟩
  | cons h _ f _ ih =>
    obtain ⟨x,r,hx⟩ := (h.sub ρ).closed
    obtain ⟨v,d,eq,valid⟩ := f x hx
    obtain ⟨σ,s,values,⟨table⟩⟩ := ih
    refine ⟨RecursiveFunctions.Term.push d.term σ,?_,?_,⟨?_⟩⟩
    · simp [Arguments.sub,Arguments.read,r,s,eq]
    · exact RecursiveFunctions.Usage.push_values (eq.symm ▸ v) values
    · exact Supply.cons d (by rintro _ rfl; exact valid) table

/-- Type specialization and loading the captured values use the same
    erased body. The target's first reduction implements type beta.
    Every later pure prefix retains a checked usage derivation. -/
theorem specialize (I : Interface V) (P : Program V) (row : Row) (s : Sequence.State)
    {body : Code (shift Δ) b} (scheme : Scheme F κ body .unrestricted)
    (accept : F.accepts κ a) (c : Captures Γ κ xs Δ) (ρ : Assign Γ [] env) :
    let redex := Term.runPure (.inst (.tabs body.term)) xs
    Typed I Γ row s redex (I.eval (b.inst a)) s ∧
      ∃ σ, (xs.sub env).read = some σ ∧
        Step P (redex.sub env) (.eval (body.term.sub σ)) ∧
        ∀ n z, RecursiveFunctions.SourceRun n (body.term.sub σ) z →
          ∃ result : Code [] (b.inst a), result.term = z ∧ Valid κ result ∧
            Typed I [] row s (.eval z) (I.eval (b.inst a)) s := by
  obtain ⟨_,d,eq,valid⟩ := scheme.specialize accept
  obtain ⟨_,u,_,admit⟩ := accept
  have typed := (scheme.uniform u admit).2.typed
  refine ⟨.runPure (.inst (.tabs scheme.value typed) a) c.fits,?_⟩
  obtain ⟨σ,r,values,⟨table⟩⟩ := c.load ρ
  refine ⟨σ,r,.runPure (close_eq r _) (.typeBeta (scheme.value.sub values)),?_⟩
  let loaded := d.values values table
  have usable : Valid κ loaded.code :=
    loaded.valid κ ⟨rfl,valid,by intro i h; simp [RecursiveFunctions.Usage.owner] at h⟩
  intro n z run
  rw [← eq,← loaded.term] at run
  obtain ⟨⟨result,equal,post⟩,_⟩ := RecursiveFunctions.Usage.preservation_run loaded.code usable run
  exact ⟨result,equal,post,.eval (equal ▸ post.typed)⟩

end Bounded
end Koto.Kernel.OpenEvaluation
