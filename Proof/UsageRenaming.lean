import Proof.UsageInstantiation

namespace Koto.RecursiveFunctions.Usage

structure Embeds (ctx dst : Context) (r : Nat → Nat) : Prop where
  lookup : ∀ {i t}, ctx[i]? = some t → dst[r i]? = some t
  injective : ∀ {i j}, r i = r j → i = j

theorem Embeds.up (m : Embeds ctx dst r) (a : Ty) : Embeds (a::ctx) (a::dst) (under r) where
  lookup := by intro i t atI; cases i with | zero => exact atI | succ i => exact m.lookup atI
  injective := by
    intro i j eq
    cases i <;> cases j <;> simp_all [under]
    exact m.injective eq

theorem Embeds.shift (m : Embeds ctx dst r) : Embeds (shift ctx) (shift dst) r where
  lookup := by
    intro i t atI
    simp only [RecursiveFunctions.shift,List.getElem?_map,Option.map_eq_some_iff] at atI ⊢
    obtain ⟨v,h,rfl⟩ := atI
    exact ⟨v,m.lookup h,rfl⟩
  injective := m.injective

private theorem ext_up (h : ∀ i, i < n → f i = g i) :
    ∀ i, i < n+1 → extend w f i = extend w g i := by
  intro i lt
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.lt_of_succ_lt_succ lt)

/-- A typed source cannot observe assignments beyond its free context. -/
theorem Code.scope (d : Code ctx t) (h : ∀ i, i < ctx.length → f i = g i) :
    demand d.term f = demand d.term g := by
  induction d generalizing f g with
  | var i look => exact h i (List.getElem?_eq_some_iff.mp look).1
  | unit => rfl
  | lam _ ih => exact congrArg (Demand.mul .shared) (ih (ext_up h))
  | recFun _ ih => exact congrArg (Demand.mul .shared) (ih (ext_up (ext_up h)))
  | app _ _ hf hx => simp only [Code.term,demand,hf h,hx h]
  | tabs _ ih => exact congrArg (Demand.mul .shared) (ih (by simpa [shift] using h))
  | inst _ _ ih => exact ih h

private theorem rename_available (m : Embeds ctx dst r) (d : Code ctx t)
    (valid : Valid κ d) : Available κ dst (d.term.rename r) := by
  intro i owned
  rw [rename]
  by_cases found : ∃ j, j < ctx.length ∧ r j = i
  · obtain ⟨j,lt,rfl⟩ := found
    have row : mark (r j) ∘ r = mark j := by
      funext k
      by_cases eq : j = k
      · simp [mark,eq]
      · have ne : r j ≠ r k := fun clash => eq (m.injective clash)
        simp [mark,eq,ne]
    rw [row]
    have look := List.getElem?_eq_getElem lt
    have present := m.lookup look
    exact valid.available j (by simpa [owner,look,present] using owned)
  · have zero : demand d.term (mark i ∘ r) = demand d.term (fun _ => .absent) := d.scope (by
      intro j lt
      have ne : i ≠ r j := fun eq => found ⟨j,lt,eq.symm⟩
      simp [mark,ne])
    simp [zero]

theorem Available.via (h : Available κ ctx e) (eq : z = e) : Available κ ctx z := by
  cases eq; exact h

theorem parameter_rename (p : Parameter κ a body) (r : Nat → Nat) :
    Parameter κ a (body.rename (under r)) := by
  have fixed : mark 0 ∘ under r = mark 0 := by funext i; cases i <;> rfl
  simpa [Parameter,rename,fixed] using p

noncomputable def Code.ren {ctx t} (d : Code ctx t) {dst r} (m : Embeds ctx dst r) :
    Image dst t (d.term.rename r) (fun κ => Valid κ d) := by
  induction d generalizing dst r with
  | var i look =>
    refine ⟨.var (r i) (m.lookup look),rfl,fun κ h => ?_⟩
    exact ⟨h.1,rename_available m _ h,trivial⟩
  | unit => exact ⟨.unit,rfl,fun _ h => ⟨h.1,rename_available m _ h,trivial⟩⟩
  | lam body ih =>
    let b := ih (m.up _)
    refine ⟨.lam b.code,congrArg Term.lam b.term,fun κ h => ?_⟩
    have fits := rename_available m _ h
    have changed : Term.lam b.code.term = _ := congrArg Term.lam b.term
    exact ⟨h.1,fits.via changed,by rw [b.term]; exact parameter_rename h.2.2.1 r,b.valid κ h.2.2.2⟩
  | recFun body ih =>
    let b := ih ((m.up _).up _)
    have changed := congrArg Term.recFun b.term
    refine ⟨.recFun b.code,changed,fun κ h => ?_⟩
    exact ⟨h.1,(rename_available m _ h).via changed,
      by rw [b.term]; exact parameter_rename h.2.2.1 (under r),b.valid κ h.2.2.2⟩
  | app fn arg hf hx =>
    let f := hf m
    let x := hx m
    have changed : (Code.app f.code x.code).term = (Code.app fn arg).term.rename r := by
      simp [Code.term,Term.rename,f.term,x.term]
    refine ⟨.app f.code x.code,changed,fun κ h => ?_⟩
    exact ⟨h.1,(rename_available m _ h).via changed,f.valid κ h.2.2.1,x.valid κ h.2.2.2⟩
  | tabs body ih =>
    let b := ih m.shift
    have changed := congrArg Term.tabs b.term
    refine ⟨.tabs b.code,changed,fun κ h => ?_⟩
    exact ⟨h.1,(rename_available m _ h).via changed,
      by rw [b.term]; exact h.2.2.1.rename r,fun u yes => b.valid _ (h.2.2.2 u yes)⟩
  | inst f a ih =>
    let b := ih m
    have changed := congrArg Term.inst b.term
    exact ⟨.inst b.code a,changed,fun κ h =>
      ⟨h.1,(rename_available m _ h).via changed,b.valid κ h.2.2.1,h.2.2.2⟩⟩

end Koto.RecursiveFunctions.Usage
