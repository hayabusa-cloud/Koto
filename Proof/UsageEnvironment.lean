import Proof.UsageRenaming

namespace Koto.RecursiveFunctions.Usage

theorem variable_valid (look : ctx[i]? = some a) (formed : (kind a κ).isSome = true) :
    Valid κ (.var i look) := by
  refine ⟨formed,fun j _ => ?_,trivial⟩
  simp only [Code.term,demand,mark]; split <;> decide

/-- Each supplied variable has a single annotated replacement, valid wherever
    its type is formed and the caller has supplied the common premise. -/
abbrev Supply (ctx dst : Context) (s : Nat → Term) (pre : Scope → Prop) :=
  ∀ i t, ctx[i]? = some t → Image dst t (s i) (fun κ => pre κ ∧ (kind t κ).isSome = true)

theorem weaken (a : Ty) (ctx : Context) : Embeds ctx (a::ctx) Nat.succ where
  lookup := fun h => h
  injective := Nat.succ.inj

noncomputable def Supply.up (env : Supply ctx dst s pre) (a : Ty) :
    Supply (a::ctx) (a::dst) (Term.liftSub s) pre := by
  intro i t look
  cases i with
  | zero =>
    obtain rfl : a = t := Option.some.inj look
    exact ⟨.var 0 rfl,rfl,fun _ h => variable_valid _ h.2⟩
  | succ i =>
    let base := env i t look
    let lifted := base.code.ren (weaken a dst)
    exact ⟨lifted.code,lifted.term.trans (congrArg (Term.rename Nat.succ) base.term),
      fun κ p => lifted.valid κ (base.valid κ p)⟩

theorem rename_as_sub (a : Ty) (r : Nat → Nat) : a.rename r = a.sub (Ty.var ∘ r) := by
  rw [← Ty.sub_id (a.rename r),Ty.sub_rename]

noncomputable def Code.raiseTypes (d : Code ctx t) :
    Image (shift ctx) (t.rename Nat.succ) d.term (fun κ => Valid (κ ∘ Nat.succ) d) := by
  have h := d.types (Ty.var ∘ Nat.succ)
  have eq : Ty.sub (Ty.var ∘ Nat.succ) = Ty.rename Nat.succ :=
    funext (fun a => (rename_as_sub a Nat.succ).symm)
  have scope (κ : Scope) : pulled (Ty.var ∘ Nat.succ) κ = κ ∘ Nat.succ := by funext i; rfl
  simpa only [eq,shift,scope] using h

noncomputable def Supply.shift (env : Supply ctx dst s pre) :
    Supply (RecursiveFunctions.shift ctx) (RecursiveFunctions.shift dst) s (fun κ => pre (κ ∘ Nat.succ)) := by
  intro i t look
  cases hit : ctx[i]? with
  | none => simp [RecursiveFunctions.shift,List.getElem?_map,hit] at look
  | some a =>
    obtain rfl : a.rename Nat.succ = t := by simpa [RecursiveFunctions.shift,List.getElem?_map,hit] using look
    let base := env i a hit
    let lifted := base.code.raiseTypes
    exact ⟨lifted.code,lifted.term.trans base.term,fun κ h =>
      lifted.valid κ (base.valid _ ⟨h.1,by simpa only [kind_rename] using h.2⟩)⟩

theorem lift_values (vs : ∀ i, Value (s i)) : ∀ i, Value (Term.liftSub s i)
  | 0 => .var
  | i+1 => (vs i).rename Nat.succ

theorem fresh (e : Term) (s : Nat → Term) :
    demand (e.sub (Term.liftSub s)) (mark 0) = demand e (mark 0) := by
  rw [substitute]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Term.liftSub,rename]
    have zero : mark 0 ∘ Nat.succ = (fun _ => .absent) := by funext j; rfl
    rw [zero,empty]; rfl

theorem parameter_sub (p : Parameter κ a body) (s : Nat → Term) :
    Parameter κ a (body.sub (Term.liftSub s)) := by simpa [Parameter,fresh] using p

theorem add_left_clear (h : Demand.add a b ≠ .shared) : a ≠ .shared := by
  cases a <;> cases b <;> simp_all [Demand.add]

theorem add_right_clear (h : Demand.add a b ≠ .shared) : b ≠ .shared :=
  add_left_clear (Demand.add_comm a b ▸ h)

theorem Available.enter (old : Available κ (a::ctx) body)
    (room : Available κ dst (.lam (body.sub (Term.liftSub s)))) :
    Available κ (a::dst) (body.sub (Term.liftSub s)) := by
  intro j owns
  cases j with
  | zero => rw [fresh]; exact old 0 owns
  | succ i =>
    have clear := sealed_empty (room i owns)
    simpa only [next_mark] using (show demand _ (extend .absent (mark i)) ≠ .shared from
      fun bad => by rw [clear] at bad; contradiction)

theorem Available.enterRec (old : Available κ (a::.arr a b::ctx) body)
    (room : Available κ dst (.recFun (body.sub (Term.liftSub (Term.liftSub s))))) :
    Available κ (a::.arr a b::dst) (body.sub (Term.liftSub (Term.liftSub s))) := by
  intro j owns
  cases j with
  | zero => rw [fresh]; exact old 0 owns
  | succ j =>
    cases j with
    | zero =>
      cases ha : (kind a κ).isSome <;> cases hb : (kind b κ).isSome <;> simp [owner,kind,ha,hb] at owns
    | succ i =>
      have clear := sealed_empty (room i owns)
      simpa only [next_mark] using (show demand _ (extend .absent (extend .absent (mark i))) ≠ .shared from
        fun bad => by rw [clear] at bad; contradiction)

theorem Available.enterTypes (room : Available κ dst (.tabs e)) :
    Available (extend (some u) κ) (shift dst) e := by
  intro i owns
  rw [owner_shift] at owns
  have zero := sealed_empty (room i owns)
  simp [zero]

end Koto.RecursiveFunctions.Usage
