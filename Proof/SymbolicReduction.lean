import Proof.UsagePreservation

/-! Open evaluation with opaque value inputs. Substitution of actual values
    commutes with ordinary, recursive and type beta reduction. -/
namespace Koto.RecursiveFunctions.Usage

private theorem under_comp (r q : Nat → Nat) : under q ∘ under r = under (q ∘ r) := by
  funext i; cases i <;> rfl

private theorem rename_comp (e : Term) (r q : Nat → Nat) :
    (e.rename r).rename q = e.rename (q ∘ r) := by
  induction e generalizing r q <;> simp_all [Term.rename,under_comp]

private theorem under_sub (s : Nat → Term) (r : Nat → Nat) :
    Term.liftSub s ∘ under r = Term.liftSub (s ∘ r) := by funext i; cases i <;> rfl

private theorem sub_rename (e : Term) (s : Nat → Term) (r : Nat → Nat) :
    (e.rename r).sub s = e.sub (s ∘ r) := by
  induction e generalizing s r <;> simp_all [Term.sub,Term.rename,under_sub]

private theorem under_target (s : Nat → Term) (r : Nat → Nat) :
    (fun i => (Term.liftSub s i).rename (under r)) = Term.liftSub (fun i => (s i).rename r) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [Term.liftSub,rename_comp,under,Function.comp_def]

private theorem rename_sub (e : Term) (s : Nat → Term) (r : Nat → Nat) :
    (e.sub s).rename r = e.sub (fun i => (s i).rename r) := by
  induction e generalizing s r <;> simp_all [Term.sub,Term.rename,under_target]

private theorem under_both (s q : Nat → Term) :
    (fun i => (Term.liftSub s i).sub (Term.liftSub q)) = Term.liftSub (fun i => (s i).sub q) := by
  funext i; cases i with
  | zero => rfl
  | succ i => simp [Term.liftSub,sub_rename,rename_sub,Function.comp_def]

private theorem sub_comp (e : Term) (s q : Nat → Term) :
    (e.sub s).sub q = e.sub (fun i => (s i).sub q) := by
  induction e generalizing s q <;> simp_all [Term.sub,under_both]

theorem sub_id (e : Term) : e.sub Term.var = e := by
  have lift : Term.liftSub Term.var = Term.var := by funext i; cases i <;> rfl
  induction e <;> simp_all [Term.sub]

private theorem cancel_one (e : Term) (v : Term) : (e.rename Nat.succ).sub (Term.push v Term.var) = e := by
  rw [sub_rename]; exact sub_id e

/-- Open a substituted ordinary or recursive body with the actual argument
    and, for a recursive call, the closed recursive function itself. -/
theorem open_one (e : Term) (s : Nat → Term) (x : Term) :
    (e.sub (Term.liftSub s)).sub (Term.push x Term.var) = e.sub (Term.push x s) := by
  rw [sub_comp]; congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => exact cancel_one ..

theorem open_two (e : Term) (s : Nat → Term) (x f : Term) :
    (e.sub (Term.liftSub (Term.liftSub s))).sub (Term.push x (Term.push f Term.var)) =
      e.sub (Term.push x (Term.push f s)) := by
  rw [sub_comp]; congr 1
  funext i; cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      change (((s i).rename Nat.succ).rename Nat.succ).sub _ = s i
      rw [sub_rename,sub_rename]
      exact sub_id _

private theorem beta_sub (e v : Term) (s : Nat → Term) :
    (e.sub (Term.push v Term.var)).sub s = (e.sub (Term.liftSub s)).sub (Term.push (v.sub s) Term.var) := by
  rw [open_one,sub_comp]; congr 1; funext i; cases i <;> rfl

private theorem recursive_sub (e v : Term) (s : Nat → Term) :
    (e.sub (Term.push v (Term.push (.recFun e) Term.var))).sub s =
      (e.sub (Term.liftSub (Term.liftSub s))).sub
        (Term.push (v.sub s) (Term.push ((Term.recFun e).sub s) Term.var)) := by
  rw [open_two,sub_comp]; congr 1; funext i; cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem move_sub (move : Move n e z) (vs : ∀ i, Value (s i)) : Move n (e.sub s) (z.sub s) := by
  induction move with
  | beta x => rw [beta_sub]; exact .beta (x.sub vs)
  | call x => rw [recursive_sub]; exact .call (x.sub vs)
  | typeBeta v => exact .typeBeta (v.sub vs)
  | fn _ ih => exact .fn ih
  | arg v _ ih => exact .arg (v.sub vs) ih
  | typeFn _ ih => exact .typeFn ih

theorem run_sub (run : SourceRun n e z) (vs : ∀ i, Value (s i)) : SourceRun n (e.sub s) (z.sub s) := by
  induction run with
  | nil => exact .nil
  | cons m _ ih => exact .cons (move_sub m vs) ih

def Rigid (ctx : Context) := ∀ (i : Nat) (t : Ty), ctx[i]? = some t → ∃ k, t = Ty.var k

private theorem arrow (v : Value e) (h : Typed ctx e (.arr a b)) (rigid : Rigid ctx) :
    (∃ body, e = .lam body) ∨ ∃ body, e = .recFun body := by
  cases v <;> cases h <;> simp_all
  next i look => obtain ⟨_,bad⟩ := rigid i _ look; contradiction

private theorem poly (v : Value e) (h : Typed ctx e (.all a)) (rigid : Rigid ctx) :
    ∃ body, e = .tabs body ∧ Value body := by
  cases v <;> cases h <;> simp_all
  next i look => obtain ⟨_,bad⟩ := rigid i _ look; contradiction

theorem rigid_progress (d : Typed ctx e t) (rigid : Rigid ctx) : Value e ∨ ∃ z, Step e z := by
  induction d with
  | var _ => exact .inl .var
  | unit => exact .inl .unit
  | lam _ _ => exact .inl .lam
  | recFun _ _ => exact .inl .recFun
  | tabs v _ _ => exact .inl (.tabs v)
  | app fn _ hf hx =>
    rcases hf rigid with vf | ⟨_,step⟩
    · rcases hx rigid with vx | ⟨_,step⟩
      · rcases arrow vf fn rigid with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact .inr ⟨_,.beta vx⟩
        · exact .inr ⟨_,.call vx⟩
      · exact .inr ⟨_,.arg vf step⟩
    · exact .inr ⟨_,.fn step⟩
  | inst fn _ hf =>
    rcases hf rigid with vf | ⟨_,step⟩
    · obtain ⟨_,rfl,v⟩ := poly vf fn rigid
      exact .inr ⟨_,.typeBeta v⟩
    · exact .inr ⟨_,.typeFn step⟩

theorem move_unique (h : Move n e m) (g : Move k e z) : n = k ∧ m = z := by
  refine ⟨?_,deterministic h.step g.step⟩
  induction h generalizing k z <;> cases g <;>
    first | rfl | solve_by_elim [False.elim,Value.no_step,Move.step,Value.lam,Value.recFun,Value.tabs]

/-- Every run after replacing the opaque inputs with values comes from a
    symbolic run at exactly the same call count. -/
theorem reflect_inputs (d : Typed ctx e t) (rigid : Rigid ctx) (vs : ∀ i, Value (s i))
    (run : SourceRun n (e.sub s) y) : ∃ z, SourceRun n e z ∧ z.sub s = y := by
  generalize start : e.sub s = x at run
  induction run generalizing e with
  | nil => exact ⟨e,.nil,start⟩
  | cons concrete _ ih =>
    rcases rigid_progress d rigid with v | ⟨m,st⟩
    · exact False.elim ((v.sub vs).no_step (start ▸ concrete.step))
    · obtain ⟨c,symbolic⟩ := st.label
      obtain ⟨rfl,same⟩ := move_unique (move_sub symbolic vs) (start ▸ concrete)
      obtain ⟨z,tail,ends⟩ := ih (RecursiveFunctions.preservation st d) same
      exact ⟨z,.cons symbolic tail,ends⟩

theorem inputs_exact (d : Typed ctx e t) (rigid : Rigid ctx) (vs : ∀ i, Value (s i)) :
    (SourceRun n (e.sub s) y ∧ Value y) ↔ ∃ z, SourceRun n e z ∧ Value z ∧ z.sub s = y := by
  constructor
  · rintro ⟨run,val⟩
    obtain ⟨z,symbolic,rfl⟩ := reflect_inputs d rigid vs run
    rcases rigid_progress (symbolic.typed d) rigid with done | ⟨_,st⟩
    · exact ⟨z,symbolic,done,rfl⟩
    · obtain ⟨_,m⟩ := st.label
      exact False.elim (val.no_step (move_sub m vs).step)
  · rintro ⟨z,run,val,rfl⟩; exact ⟨run_sub run vs,val.sub vs⟩

private theorem opaque_origin (v : Value e) (d : Typed ctx e (.var k)) :
    ∃ j, e = .var j ∧ ctx[j]? = some (.var k) := by
  cases v <;> cases d
  exact ⟨_,rfl,by assumption⟩

/-- The result of a completed run selects an input. All ambient owners,
    including other inputs at the same type, must already have exactly the
    selector's usage in the original program. Supplied values may coincide. -/
theorem returned_input (d : Code ctx (.var k)) (valid : Valid κ d) (rigid : Rigid ctx)
    (vs : ∀ i, Value (s i)) :
    (SourceRun n (d.term.sub s) y ∧ Value y) ↔
    ∃ j, ctx[j]? = some (.var k) ∧ SourceRun n d.term (.var j) ∧ s j = y ∧
      ∀ i, owner κ ctx i = true → demand d.term (mark i) = mark i j := by
  rw [inputs_exact valid.typed rigid vs]
  constructor
  · rintro ⟨z,run,done,eq⟩
    obtain ⟨j,rfl,look⟩ := opaque_origin done (run.typed valid.typed)
    exact ⟨j,look,run,eq,fun i owned => ((preservation_run d valid run).2 i owned).symm⟩
  · rintro ⟨j,_,run,eq,_⟩
    exact ⟨.var j,run,.var,eq⟩

/-- Two distinct demanded owners rule out every returning concrete run of
    an opaque result, even when both names are supplied the same value. -/
theorem two_owners_cannot_return (d : Code ctx (.var k)) (valid : Valid κ d) (rigid : Rigid ctx)
    (vs : ∀ i, Value (s i)) (hi : owner κ ctx i = true) (hj : owner κ ctx j = true)
    (di : demand d.term (mark i) = .once) (dj : demand d.term (mark j) = .once) (ne : i ≠ j) :
    ¬(SourceRun n (d.term.sub s) y ∧ Value y) := by
  intro returns
  obtain ⟨out,_,_,_,row⟩ := (returned_input d valid rigid vs).mp returns
  have one (a) (h : mark a out = .once) : a = out := by
    by_cases eq : a = out
    · exact eq
    · simp [mark,eq] at h
  exact ne ((one i ((row i hi).symm.trans di)).trans (one j ((row j hj).symm.trans dj)).symm)

end Koto.RecursiveFunctions.Usage
