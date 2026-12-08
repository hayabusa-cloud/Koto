import Proof.UsageEnvironment

namespace Koto.RecursiveFunctions.Usage

/-- Substitute an annotated family of values through every binder in the
    recursive System F core. At a type binder all admissible usages receive
    the same rebuilt derivation. -/
noncomputable def Code.values {ctx t} (d : Code ctx t) {dst s pre}
    (values : ∀ i, Value (s i)) (env : Supply ctx dst s pre) :
    Image dst t (d.term.sub s) (fun κ => pre κ ∧ Valid κ d ∧ Available κ dst (d.term.sub s)) := by
  induction d generalizing dst s pre with
  | var i look =>
    let v := env i _ look
    exact ⟨v.code,v.term,fun κ h => v.valid κ ⟨h.1,h.2.1.1⟩⟩
  | unit => exact ⟨.unit,rfl,fun _ h => ⟨h.2.1.1,h.2.2,trivial⟩⟩
  | lam body ih =>
    let b := ih (lift_values values) (env.up _)
    have changed := congrArg Term.lam b.term
    refine ⟨.lam b.code,changed,fun κ ⟨preOK,old,room⟩ => ?_⟩
    exact ⟨old.1,room.via changed,by rw [b.term]; exact parameter_sub old.2.2.1 s,
      b.valid κ ⟨preOK,old.2.2.2,Available.enter old.2.2.2.available room⟩⟩
  | recFun body ih =>
    let b := ih (lift_values (lift_values values)) ((env.up _).up _)
    have changed := congrArg Term.recFun b.term
    refine ⟨.recFun b.code,changed,fun κ ⟨preOK,old,room⟩ => ?_⟩
    exact ⟨old.1,room.via changed,by rw [b.term]; exact parameter_sub old.2.2.1 (Term.liftSub s),
      b.valid κ ⟨preOK,old.2.2.2,Available.enterRec old.2.2.2.available room⟩⟩
  | app fn arg hf hx =>
    let f := hf values env
    let x := hx values env
    have changed : (Code.app f.code x.code).term = (Code.app fn arg).term.sub s := by
      simp [Code.term,Term.sub,f.term,x.term]
    refine ⟨.app f.code x.code,changed,fun κ ⟨preOK,old,room⟩ => ?_⟩
    exact ⟨old.1,room.via changed,
      f.valid κ ⟨preOK,old.2.2.1,fun i owns => add_left_clear (room i owns)⟩,
      x.valid κ ⟨preOK,old.2.2.2,fun i owns => add_right_clear (room i owns)⟩⟩
  | tabs body ih =>
    let b := ih values env.shift
    have changed := congrArg Term.tabs b.term
    refine ⟨.tabs b.code,changed,fun κ ⟨preOK,old,room⟩ => ?_⟩
    exact ⟨old.1,room.via changed,by rw [b.term]; exact old.2.2.1.sub values,
      fun u yes => b.valid _ ⟨preOK,old.2.2.2 u yes,room.enterTypes⟩⟩
  | inst f a ih =>
    let b := ih values env
    have changed := congrArg Term.inst b.term
    refine ⟨.inst b.code a,changed,fun κ ⟨preOK,old,room⟩ => ?_⟩
    exact ⟨old.1,room.via changed,b.valid κ ⟨preOK,old.2.2.1,room⟩,old.2.2.2⟩

/-- Substitutions may identify named owners. The exact admissibility test
    is the combined usage in this particular body under that assignment. -/
theorem substitution_exact (d : Code ctx t) (values : ∀ i, Value (s i))
    (env : Supply ctx dst s pre) (ready : pre κ) (old : Valid κ d) :
    Valid κ (d.values (s := s) values env).code ↔ Available κ dst (d.term.sub s) :=
  ⟨fun h => h.available.via (d.values (s := s) values env).term.symm,
   fun room => (d.values (s := s) values env).valid κ ⟨ready,old,room⟩⟩

/-- The same test can be performed on the source using the independent
    usage of each replacement. It does not construct a substituted term. -/
theorem check_cut (d : Code ctx t) (values : ∀ i, Value (s i))
    (env : Supply ctx dst s pre) (ready : pre κ) (old : Valid κ d) :
    check κ (d.values (s := s) values env).code = true ↔
      ∀ j, owner κ dst j = true → demand d.term (fun i => demand (s i) (mark j)) ≠ .shared := by
  rw [check_exact,substitution_exact (s := s) d values env ready old]
  simp only [Available,substitute]

theorem push_values (v : Value x) (values : ∀ i, Value (s i)) : ∀ i, Value (Term.push x s i)
  | 0 => v
  | i+1 => values i

def Supply.id (ctx : Context) (pre : Scope → Prop) : Supply ctx ctx Term.var pre :=
  fun i _ h => ⟨.var i h,rfl,fun _ ok => variable_valid h ok.2⟩

def Supply.cons (v : Code dst a) (good : ∀ κ, pre κ → Valid κ v) (env : Supply ctx dst s pre) :
    Supply (a::ctx) dst (Term.push v.term s) pre := by
  intro i t look
  cases i with
  | zero =>
    obtain rfl : a = t := Option.some.inj look
    exact ⟨v,rfl,fun κ h => good κ h.1⟩
  | succ i => exact env i t look

/-- Direct bind/return opens its body with the actual value. The ambient
    owners may occur in the body, including under another scoped opening. -/
theorem bind_return (arg : Code ctx a) (body : Code (a::ctx) b) (v : Value arg.term)
    (legal : Valid κ arg) (inner : Valid κ body) (p : Parameter κ a body.term) :
    (∃ result : Code ctx b, result.term = body.term.sub (Term.push arg.term Term.var) ∧ Valid κ result) ↔
      ∀ i, owner κ ctx i = true →
        (demand body.term (extend .absent (mark i))).add (demand arg.term (mark i)) ≠ .shared := by
  constructor
  · rintro ⟨result,eq,ok⟩ i owns
    have fits := (ok.available.via eq.symm) i owns
    rwa [scoped_cut arg legal v owns p] at fits
  · intro together
    let env := (Supply.id ctx (fun k => Valid k arg)).cons arg (fun _ h => h)
    let result := body.values (push_values v (fun _ => .var)) env
    refine ⟨result.code,result.term,result.valid κ ⟨legal,inner,?_⟩⟩
    intro i owns
    rw [scoped_cut arg legal v owns p]
    exact together i owns

end Koto.RecursiveFunctions.Usage
