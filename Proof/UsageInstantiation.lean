import Proof.UsageReduction

namespace Koto.RecursiveFunctions.Usage

abbrev pulled (s : Nat → Ty) (κ : Scope) : Scope := fun i => kind (s i) κ

private theorem owner_types (s : Nat → Ty) (κ : Scope) (ctx : Context) (i : Nat) :
    owner κ (ctx.map (Ty.sub s)) i = owner (pulled s κ) ctx i := by
  simp only [owner,List.getElem?_map]
  cases ctx[i]? <;> simp [kind_sub]

private theorem available_types {e z : Term} (eq : z = e) (h : Available (pulled s κ) ctx e) :
    Available κ (ctx.map (Ty.sub s)) z := by
  intro i owns
  exact eq ▸ h i ((owner_types ..) ▸ owns)

private theorem parameter_types {e z : Term} (eq : z = e) (h : Parameter (pulled s κ) a e) :
    Parameter κ (a.sub s) z := by
  simpa [Parameter,kind_sub,pulled,eq] using h

theorem pulled_lift (s : Nat → Ty) (κ : Scope) (u : Mode) :
    pulled (Ty.liftSub s) (extend (some u) κ) = extend (some u) (pulled s κ) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact kind_shift (s i) u κ

/-- A single resulting annotated term works at every scope satisfying the
    premise. In particular each type application remains fixed beneath Λ. -/
structure Image (ctx : Context) (t : Ty) (raw : Term) (pre : Scope → Prop) where
  code : Code ctx t
  term : code.term = raw
  valid : ∀ κ, pre κ → Valid κ code

noncomputable def Code.types {ctx t} (d : Code ctx t) (s : Nat → Ty) :
    Image (ctx.map (Ty.sub s)) (t.sub s) d.term (fun κ => Valid (pulled s κ) d) := by
  induction d generalizing s with
  | var i hi =>
    refine ⟨.var i (by simp [List.getElem?_map,hi]),rfl,?_⟩
    intro κ h
    exact ⟨by simpa only [kind_sub] using h.1,available_types rfl h.available,trivial⟩
  | unit =>
    exact ⟨.unit,rfl,fun _ h => ⟨rfl,available_types rfl h.available,trivial⟩⟩
  | lam _ ih =>
    let b := ih s
    refine ⟨.lam b.code,congrArg Term.lam b.term,?_⟩
    intro κ h
    exact ⟨by simpa only [kind_sub] using h.1,available_types (congrArg Term.lam b.term) h.available,
      parameter_types b.term h.2.2.1,b.valid κ h.2.2.2⟩
  | recFun _ ih =>
    let b := ih s
    refine ⟨.recFun b.code,congrArg Term.recFun b.term,?_⟩
    intro κ h
    exact ⟨by simpa only [kind_sub] using h.1,available_types (congrArg Term.recFun b.term) h.available,
      parameter_types b.term h.2.2.1,b.valid κ h.2.2.2⟩
  | app fn arg hf hx =>
    let f := hf s
    let x := hx s
    have eq : Term.app f.code.term x.code.term = .app fn.term arg.term := by rw [f.term,x.term]
    refine ⟨.app f.code x.code,eq,?_⟩
    intro κ h
    exact ⟨by simpa only [kind_sub] using h.1,available_types eq h.available,
      f.valid κ h.2.2.1,x.valid κ h.2.2.2⟩
  | @tabs ctx b body ih =>
    have types := ih (Ty.liftSub s)
    have rearrange : (shift ctx).map (Ty.sub (Ty.liftSub s)) = shift (ctx.map (Ty.sub s)) := by
      simp [shift,List.map_map,Function.comp_def,Ty.lift_shift]
    rw [rearrange] at types
    refine ⟨.tabs types.code,congrArg Term.tabs types.term,?_⟩
    intro κ h
    refine ⟨by simpa only [kind_sub] using h.1,available_types (congrArg Term.tabs types.term) h.available,
      (by rw [types.term]; exact h.2.2.1),fun u yes => types.valid _ ?_⟩
    rw [pulled_lift]
    apply h.2.2.2 u
    simpa only [kind_sub,← pulled_lift] using yes
  | @inst ctx b f a ih =>
    have nf := ih s
    rw [Ty.sub_inst]
    refine ⟨.inst nf.code (a.sub s),congrArg Term.inst nf.term,?_⟩
    intro κ h
    refine ⟨?_,available_types (congrArg Term.inst nf.term) h.available,nf.valid κ h.2.2.1,?_⟩
    · simpa only [← Ty.sub_inst,kind_sub] using h.1
    · simpa only [kind_sub] using h.2.2.2

end Koto.RecursiveFunctions.Usage
