import Proof.SourceValueSub

/-! A converted function can be called using its original parameter
    rule. A converted quantifier can be specialized only at an admitted
    mode and with evidence for the original family. -/
namespace Koto.SourceType
open RecursiveFunctions.Usage (Mode)
open RecursiveFunctions.Usage.Mode

variable {ann : Ty} {Γ : List Ty} {rows : Rows} {Ξ : Context} {δ : Facts}
  {a b f t : Ty} {e z : Expr} {u : Mode}

theorem Has.lam_inverse (d : Has rows Ξ δ Γ e t) (eq : e = .lam ann z) :
    ∃ b u, Forms rows Ξ ann (.value u) ∧ Parameter u z ∧
      Has rows Ξ δ (ann::Γ) z b ∧ Convert rows Ξ (.arrow ann b) t := by
  induction d <;> try cases eq
  case lam h p body ih => exact ⟨_,_,h,p,body,.refl⟩
  case conv c _ ih =>
    obtain ⟨_,_,arg,p,body,via⟩ := ih rfl
    exact ⟨_,_,arg,p,body,via.trans c⟩

theorem Has.rec_inverse (d : Has rows Ξ δ Γ e t) (eq : e = .recFun ann z) :
    ∃ b u, Forms rows Ξ ann (.value u) ∧ Parameter u z ∧
      Has rows Ξ δ (ann::.arrow ann b::Γ) z b ∧ Convert rows Ξ (.arrow ann b) t := by
  induction d <;> try cases eq
  case recFun h p body ih => exact ⟨_,_,h,p,body,.refl⟩
  case conv c _ ih =>
    obtain ⟨_,_,arg,p,body,via⟩ := ih rfl
    exact ⟨_,_,arg,p,body,via.trans c⟩

theorem Has.tabs_inverse (d : Has rows Ξ δ Γ e t) (eq : e = .tabs ann z) :
    ∃ b g, Forms rows Ξ (.quant ann b) (.value g) ∧
      (∀ u, Admits rows Ξ ann b u → Has rows (push u Ξ) (δ.enter ann) (SourceType.raise Γ) z b) ∧
      Convert rows Ξ (.quant ann b) t := by
  induction d <;> try cases eq
  case tabs ok _ body _ => exact ⟨_,_,ok,body,.refl⟩
  case conv c _ ih =>
    obtain ⟨_,_,ok,body,via⟩ := ih rfl
    exact ⟨_,_,ok,body,via.trans c⟩

theorem Has.instantiate (d : Has rows Ξ δ Γ (.tabs ann z) (.quant f b))
    (arg : Forms rows Ξ a (.value u)) (adm : Admits rows Ξ f b u)
    (sat : Meets rows Ξ δ a (f.inst a)) : Has rows Ξ δ Γ (z.types (Ty.head a)) (b.inst a) := by
  obtain ⟨b',g,ok,body,conv⟩ := d.tabs_inverse rfl
  obtain ⟨l,r⟩ := conv.poly ok
  obtain ⟨fam,v,typ⟩ := adm
  have valid : Admits rows Ξ ann b' u :=
    ⟨(l u).preserves.mpr fam,v,(r u).preserves.mpr typ⟩
  have actual : Meets rows Ξ δ a (ann.inst a) :=
    .via sat .refl (.inst arg (l u).symm .refl)
  exact .conv ((body u valid).specialize arg actual) (.inst arg (r u) .refl)

theorem Has.membership (d : Has rows Ξ δ Γ e t) (eq : e = .inst (.tabs ann z) a) :
    Meets rows Ξ δ a (ann.inst a) := by
  induction d <;> try cases eq
  case inst _ body _ arg sat =>
    obtain ⟨_,_,ok,_,conv⟩ := body.tabs_inverse rfl
    exact .via sat .refl (.inst arg ((conv.poly ok).1 _).symm .refl)
  case conv _ _ ih => exact ih rfl

theorem push_values (v : Val z) (vs : ∀ i, Val (s i)) : ∀ i, Val (Expr.push z s i)
  | 0 => v
  | i+1 => vs i

theorem Has.beta (d : Has rows Ξ δ Γ (.lam ann e) (.arrow a b))
    (x : Has rows Ξ δ Γ z a) (v : Val z) :
    Has rows Ξ δ Γ (e.sub (Expr.push z Expr.var)) b ∧
      ∃ u, Forms rows Ξ a (.value u) ∧ Parameter u e := by
  obtain ⟨_,_,h,p,body,conv⟩ := d.lam_inverse rfl
  obtain ⟨l,r⟩ := conv.arrow (h.arr body.forms.choose_spec)
  exact ⟨.conv (body.values (push_values v fun _ => .var)
    ((Values.id _).cons (.conv x l.symm))) r,_,l.preserves.mp h,p⟩

theorem Has.call (d : Has rows Ξ δ Γ (.recFun ann e) (.arrow a b))
    (x : Has rows Ξ δ Γ z a) (v : Val z) :
    Has rows Ξ δ Γ (e.sub (Expr.push z (Expr.push (.recFun ann e) Expr.var))) b ∧
      ∃ u, Forms rows Ξ a (.value u) ∧ Parameter u e := by
  obtain ⟨_,_,h,p,body,conv⟩ := d.rec_inverse rfl
  obtain ⟨l,r⟩ := conv.arrow (h.arr body.forms.choose_spec)
  exact ⟨.conv (body.values (push_values v (push_values .recFun fun _ => .var))
    (((Values.id _).cons (.recFun h p body)).cons (.conv x l.symm))) r,
      _,l.preserves.mp h,p⟩

end Koto.SourceType
