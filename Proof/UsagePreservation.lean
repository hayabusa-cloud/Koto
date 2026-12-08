import Proof.UsageCut

namespace Koto.RecursiveFunctions.Usage

private theorem lambda_form (d : Code ctx t) (ok : Valid κ d) (eq : d.term = .lam e) :
    ∃ a b, ∃ body : Code (a::ctx) b, t = .arr a b ∧ body.term = e ∧
      Parameter κ a body.term ∧ Valid κ body := by
  cases d <;> cases eq
  case lam body => exact ⟨_,_,body,rfl,rfl,ok.2.2⟩

private theorem recursive_form (d : Code ctx t) (ok : Valid κ d) (eq : d.term = .recFun e) :
    ∃ a b, ∃ body : Code (a::.arr a b::ctx) b, t = .arr a b ∧ body.term = e ∧
      Parameter κ a body.term ∧ Valid κ body := by
  cases d <;> cases eq
  case recFun body => exact ⟨_,_,body,rfl,rfl,ok.2.2⟩

private theorem poly_form (d : Code ctx t) (ok : Valid κ d) (eq : d.term = .tabs e) :
    ∃ b, ∃ body : Code (shift ctx) b, t = .all b ∧ body.term = e ∧
      ∀ u, (kind b (extend (some u) κ)).isSome = true → Valid (extend (some u) κ) body := by
  cases d <;> cases eq
  case tabs body => exact ⟨_,body,rfl,rfl,ok.2.2.2⟩

private noncomputable def Code.instantiate (d : Code (shift ctx) b) (a : Ty) :
    Image ctx (Ty.inst b a) d.term (fun κ => Valid (extend (kind a κ) κ) d) := by
  have h := d.types (Ty.head a)
  have cancel : Ty.sub (Ty.head a) ∘ Ty.rename Nat.succ = id := funext (fun t => Ty.inst_shift t a)
  have scope (κ : Scope) : pulled (Ty.head a) κ = extend (kind a κ) κ := by
    funext i; cases i <;> rfl
  simpa only [shift,List.map_map,cancel,List.map_id_fun,id_eq,scope,Ty.inst] using h

private theorem app_cases (h : Step (.app f x) z) :
    (∃ m, Step f m ∧ z = .app m x) ∨
    (∃ y, Step x y ∧ z = .app f y) ∨
    (∃ b, f = .lam b ∧ Value x ∧ z = b.sub (Term.push x Term.var)) ∨
    (∃ b, f = .recFun b ∧ Value x ∧ z = b.sub (Term.push x (Term.push f Term.var))) := by
  cases h with
  | fn h => exact .inl ⟨_,h,rfl⟩
  | arg _ h => exact .inr (.inl ⟨_,h,rfl⟩)
  | beta v => exact .inr (.inr (.inl ⟨_,rfl,v,rfl⟩))
  | call v => exact .inr (.inr (.inr ⟨_,rfl,v,rfl⟩))

private theorem inst_cases (h : Step (.inst f) z) :
    (∃ m, Step f m ∧ z = .inst m) ∨ f = .tabs z := by
  cases h with
  | typeFn s => exact .inl ⟨_,s,rfl⟩
  | typeBeta _ => exact .inr rfl

def SameOwners (κ : Scope) (ctx : Context) (e z : Term) := ∀ i, owner κ ctx i = true →
  demand z (mark i) = demand e (mark i)

private theorem Available.after (ok : Available κ ctx e) (same : SameOwners κ ctx e z) :
    Available κ ctx z := fun i h => same i h ▸ ok i h

/-- Every operational step admits a new annotated derivation of the same
    type. All free affine and linear names have exactly their former usages. -/
theorem preservation (d : Code ctx t) (ok : Valid κ d) (step : Step d.term z) :
    (∃ next : Code ctx t, next.term = z ∧ Valid κ next) ∧ SameOwners κ ctx d.term z := by
  induction d generalizing z with
  | var _ _ => exact False.elim (Value.var.no_step step)
  | unit => exact False.elim (Value.unit.no_step step)
  | lam _ => exact False.elim (Value.lam.no_step step)
  | recFun _ => exact False.elim (Value.recFun.no_step step)
  | tabs _ => exact False.elim ((Value.tabs ok.2.2.1).no_step step)
  | @app ctx a b f x hf hx =>
    have vf := ok.2.2.1
    have vx := ok.2.2.2
    rcases app_cases step with ⟨m,s,rfl⟩ | ⟨y,s,rfl⟩ | ⟨e,eq,v,rfl⟩ | ⟨e,eq,v,rfl⟩
    · obtain ⟨⟨nf,rfl,vf'⟩,owners⟩ := hf vf s
      have same : SameOwners κ ctx (.app f.term x.term) (.app nf.term x.term) :=
        fun i h => congrArg (fun c => c.add (demand x.term (mark i))) (owners i h)
      exact ⟨⟨.app nf x,rfl,ok.1,ok.available.after same,vf',vx⟩,same⟩
    · obtain ⟨⟨nx,rfl,vx'⟩,owners⟩ := hx vx s
      have same : SameOwners κ ctx (.app f.term x.term) (.app f.term nx.term) :=
        fun i h => congrArg (Demand.add (demand f.term (mark i))) (owners i h)
      exact ⟨⟨.app f nx,rfl,ok.1,ok.available.after same,vf,vx'⟩,same⟩
    · obtain ⟨_,_,body,types,rfl,param,inner⟩ := lambda_form f vf eq
      cases types
      have zero (i) (own : owner κ ctx i = true) : demand body.term (extend .absent (mark i)) = .absent :=
        sealed_empty (show demand (.lam body.term) (mark i) ≠ .shared from eq ▸ vf.available i own)
      have same : SameOwners κ ctx (.app f.term x.term) (body.term.sub (Term.push x.term Term.var)) := by
        intro i own
        rw [scoped_cut x vx v own param,eq]
        simp [demand,zero i own]
      refine ⟨(bind_return x body v vx inner param).mpr ?_,same⟩
      intro i own
      rw [zero i own,Demand.zero_add]
      exact vx.available i own
    · obtain ⟨_,_,body,types,rfl,param,inner⟩ := recursive_form f vf eq
      cases types
      have same : SameOwners κ ctx (.app f.term x.term)
          (body.term.sub (Term.push x.term (Term.push f.term Term.var))) := by
        intro i own
        have capture : demand (.recFun body.term) (mark i) ≠ .shared := eq ▸ vf.available i own
        rw [eq,recursive_cut x vx v own param capture]
        simp [demand,sealed_empty capture]
      let pre := fun k => Valid k f ∧ Valid k x
      let self := (Supply.id ctx pre).cons f (fun _ h => h.1)
      let env := self.cons x (fun _ h => h.2)
      have fv : Value f.term := eq ▸ Value.recFun
      let out := body.values (push_values v (push_values fv (fun _ => .var))) env
      exact ⟨⟨out.code,out.term,out.valid κ ⟨⟨vf,vx⟩,inner,ok.available.after same⟩⟩,same⟩
  | @inst ctx b f a ih =>
    rcases inst_cases step with ⟨m,s,rfl⟩ | eq
    · obtain ⟨⟨nf,rfl,valid⟩,same⟩ := ih ok.2.2.1 s
      exact ⟨⟨.inst nf a,rfl,ok.1,ok.available.after same,valid,ok.2.2.2⟩,same⟩
    · obtain ⟨_,body,types,rfl,all⟩ := poly_form f ok.2.2.1 eq
      cases types
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ok.2.2.2
      let result := body.instantiate a
      have formed := ok.1
      rw [kind_inst,hu] at formed
      refine ⟨⟨result.code,result.term,result.valid κ (by rw [hu]; exact all u formed)⟩,?_⟩
      intro i owns
      have no := sealed_empty (show demand (.tabs body.term) (mark i) ≠ .shared from
        eq ▸ ok.2.2.1.available i owns)
      simp [Code.term,eq,demand,no]

theorem preservation_run (d : Code ctx t) (ok : Valid κ d) (r : SourceRun n d.term z) :
    (∃ next : Code ctx t, next.term = z ∧ Valid κ next) ∧ SameOwners κ ctx d.term z := by
  generalize start : d.term = e at r
  induction r generalizing d with
  | nil => exact ⟨⟨d,start,ok⟩,fun _ _ => start ▸ rfl⟩
  | cons m _ ih =>
    obtain ⟨⟨mid,eq,valid⟩,first⟩ := preservation d ok (start ▸ m.step)
    obtain ⟨out,rest⟩ := ih mid valid eq
    refine ⟨out,fun i owns => (rest i owns).trans ?_⟩
    simpa only [start] using first i owns

end Koto.RecursiveFunctions.Usage
