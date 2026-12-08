import Proof.PolymorphicUsage

namespace Koto.RecursiveFunctions.Usage

theorem Valid.available {d : Code ctx t} (h : Valid κ d) : Available κ ctx d.term := by
  cases d <;> exact h.2.1

theorem Valid.formed {d : Code ctx t} (h : Valid κ d) : (kind t κ).isSome = true := by
  cases d <;> exact h.1

theorem sealed_empty (h : Demand.mul .shared x ≠ .shared) : x = .absent := by
  cases x <;> first | rfl | contradiction

theorem value_free (d : Code ctx a) (ok : Valid κ d) (value : Value d.term)
    (un : kind a κ = some .unrestricted) (owns : owner κ ctx i = true) :
    demand d.term (mark i) = .absent := by
  have fits := ok.available i owns
  cases d with
  | var j look =>
    by_cases eq : i = j
    · subst j; simp [owner,look,un] at owns
    · simp [Code.term,demand,mark,eq]
  | unit => rfl
  | lam _ | recFun _ | tabs _ =>
    change Demand.mul .shared _ ≠ .shared at fits
    simp only [Code.term,demand,sealed_empty fits,Demand.mul_zero]
  | app _ _ | inst _ _ => cases value

private theorem supplied (arg : Code ctx a) (ok : Valid κ arg) (v : Value arg.term)
    (owns : owner κ ctx i = true) (p : Parameter κ a body) :
    (demand arg.term (mark i)).mul (demand body (mark 0)) = demand arg.term (mark i) := by
  obtain ⟨u,hu,use⟩ := p
  by_cases un : u = .unrestricted
  · subst u; simp [value_free arg ok v hu owns]
  · simp [use un]

/-- The body can directly use its surrounding owners. Substituting any
    admitted value contributes its ownership exactly once to the residual. -/
theorem scoped_cut (arg : Code ctx a) (ok : Valid κ arg) (v : Value arg.term)
    (owns : owner κ ctx i = true) (p : Parameter κ a body) :
    demand (body.sub (Term.push arg.term Term.var)) (mark i) =
      (demand body (extend .absent (mark i))).add (demand arg.term (mark i)) := by
  rw [open_body,supplied arg ok v owns p]

private theorem rec_env (v f : Term) (ρ : Nat → Demand) :
    (fun i => demand (Term.push v (Term.push f Term.var) i) ρ) =
      extend (demand v ρ) (extend (demand f ρ) ρ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem recursive_cut (arg : Code ctx a) (ok : Valid κ arg) (v : Value arg.term)
    (owns : owner κ ctx i = true) (p : Parameter κ a body)
    (capture : demand (.recFun body) (mark i) ≠ .shared) :
    demand (body.sub (Term.push arg.term (Term.push (.recFun body) Term.var))) (mark i) =
      demand arg.term (mark i) := by
  have zero := sealed_empty capture
  have no : demand (.recFun body) (mark i) = .absent := by
    change Demand.mul .shared _ = .absent
    rw [zero,Demand.mul_zero]
  rw [substitute,rec_env,no,head_use,zero,supplied arg ok v owns p,Demand.zero_add]

theorem next_mark (i : Nat) : extend .absent (mark i) = mark (i+1) := by
  funext n; cases n <;> simp [extend,mark]

theorem owner_shift (κ : Scope) (u : Mode) (ctx : Context) (i : Nat) :
    owner (extend (some u) κ) (shift ctx) i = owner κ ctx i := by
  simp only [owner,shift,List.getElem?_map]
  cases ctx[i]? <;> simp [kind_shift]

/-- Type erasure preserves the exact usage of each free affine or linear
    variable in an admitted source, including at higher-order function sites. -/
theorem erase_owner (d : Code ctx t) (ok : Valid κ d) (owns : owner κ ctx i = true) :
    demand (erase d.term) (mark i) = demand d.term (mark i) := by
  induction d generalizing κ i with
  | var | unit => rfl
  | lam _ ih =>
    simp only [Code.term,erase,demand,next_mark]
    rw [ih ok.2.2.2 (show owner κ (_ :: _) (i+1) = true from owns)]
  | recFun _ ih =>
    simp only [Code.term,erase,demand,next_mark]
    rw [ih ok.2.2.2 (show owner κ (_ :: _ :: _) (i+1+1) = true from owns)]
  | app _ _ hf hx => simp only [Code.term,erase,demand,hf ok.2.2.1 owns,hx ok.2.2.2 owns]
  | inst _ _ ih => exact ih ok.2.2.1 owns
  | @tabs ctx b body ih =>
    obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp ok.1
    obtain ⟨⟨u,formed⟩,_⟩ := (common_iff ..).mp hg
    have bodyOK := ok.2.2.2 u (by simp [formed])
    have live := (owner_shift κ u ctx i).trans owns
    have zero : demand body.term (mark i) = .absent := sealed_empty (ok.available i owns)
    simp only [Code.term,erase,demand,ih bodyOK live,zero,Demand.mul_zero]

end Koto.RecursiveFunctions.Usage
