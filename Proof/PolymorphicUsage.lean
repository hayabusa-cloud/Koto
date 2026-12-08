import Proof.UsageFormation

/-! Fixed source derivations for the pure-arrow fragment. Each abstraction
    has one argument type and each type application one argument type across
    all admitted usages. Operational terms retain neither annotation. -/
namespace Koto.RecursiveFunctions.Usage

inductive Code : Context → Ty → Type where
  | var (index : Nat) (lookup : ctx[index]? = some a) : Code ctx a
  | unit : Code ctx .unit
  | lam : Code (a::ctx) b → Code ctx (.arr a b)
  | recFun : Code (a::.arr a b::ctx) b → Code ctx (.arr a b)
  | app : Code ctx (.arr a b) → Code ctx a → Code ctx b
  | tabs : Code (shift ctx) b → Code ctx (.all b)
  | inst : Code ctx (.all b) → (a : Ty) → Code ctx (Ty.inst b a)

def Code.term : Code ctx t → Term
  | .var i _ => .var i
  | .unit => .unit
  | .lam b => .lam b.term
  | .recFun b => .recFun b.term
  | .app f x => .app f.term x.term
  | .tabs b => .tabs b.term
  | .inst b _ => .inst b.term

def isValue : Term → Bool
  | .var _ | .unit | .lam _ | .recFun _ => true
  | .tabs b => isValue b
  | .app _ _ | .inst _ => false

theorem value_iff (e : Term) : isValue e = true ↔ Value e := by
  induction e <;> constructor <;> intro h <;> first
    | exact .var | exact .unit | exact .lam | exact .recFun | rfl | contradiction
    | exact .tabs (by solve_by_elim [Iff.mp])
    | cases h <;> solve_by_elim [Iff.mpr]

def owner (κ : Scope) (ctx : Context) (i : Nat) :=
  match ctx[i]?.bind (fun t => kind t κ) with
  | some .linear | some .affine => true
  | _ => false

def Available (κ : Scope) (ctx : Context) (e : Term) : Prop :=
  ∀ i, owner κ ctx i = true → demand e (mark i) ≠ .shared

private def available (κ : Scope) (ctx : Context) (e : Term) :=
  (List.range ctx.length).all fun i => !(owner κ ctx i) || demand e (mark i) != .shared

private theorem available_iff : available κ ctx e = true ↔ Available κ ctx e := by
  simp only [available,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',
    bne_iff_ne,Available]
  constructor
  · intro all i owns
    by_cases lt : i < ctx.length
    · rcases all i lt with no | ok
      · simp [owns] at no
      · exact ok
    · simp [owner,List.getElem?_eq_none (Nat.le_of_not_lt lt)] at owns
  · intro all i _
    cases h : owner κ ctx i with
    | false => exact Or.inl rfl
    | true => exact Or.inr (all i h)

def Parameter (κ : Scope) (a : Ty) (body : Term) : Prop :=
  ∃ u, kind a κ = some u ∧ (u ≠ .unrestricted → demand body (mark 0) = .once)

private def parameter (κ : Scope) (a : Ty) (body : Term) : Bool :=
  match kind a κ with
  | none => false
  | some .unrestricted => true
  | some _ => demand body (mark 0) == .once

private theorem parameter_iff : parameter κ a body = true ↔ Parameter κ a body := by
  unfold parameter Parameter
  cases kind a κ with
  | none => simp
  | some u => cases u <;> simp

/-- Each structural premise quantifies over the actual owned positions. The
    same body derivation is checked at every formed usage of a type binder. -/
def Valid (κ : Scope) {ctx t} (d : Code ctx t) : Prop :=
  (kind t κ).isSome = true ∧ Available κ ctx d.term ∧
  match d with
  | .var .. | .unit => True
  | @Code.lam a _ _ b => Parameter κ a b.term ∧ Valid κ b
  | @Code.recFun a _ _ b => Parameter κ a b.term ∧ Valid κ b
  | .app f x => Valid κ f ∧ Valid κ x
  | @Code.tabs _ b body =>
    Value body.term ∧ ∀ u, (kind b (extend (some u) κ)).isSome = true → Valid (extend (some u) κ) body
  | .inst f a => Valid κ f ∧ (kind a κ).isSome = true

def check (κ : Scope) {ctx t} (d : Code ctx t) : Bool :=
  (kind t κ).isSome && available κ ctx d.term &&
  match d with
  | .var .. | .unit => true
  | @Code.lam a _ _ b => parameter κ a b.term && check κ b
  | @Code.recFun a _ _ b => parameter κ a b.term && check κ b
  | .app f x => check κ f && check κ x
  | @Code.tabs _ b body => isValue body.term && modes.all fun u =>
    !(kind b (extend (some u) κ)).isSome || check (extend (some u) κ) body
  | .inst f a => check κ f && (kind a κ).isSome

private theorem none_or (x : Option α) (p : Prop) : (x = none ∨ p) ↔ (x.isSome = true → p) := by
  cases x <;> simp

theorem check_exact (d : Code ctx t) (κ : Scope) : check κ d = true ↔ Valid κ d := by
  induction d generalizing κ <;>
    simp [check,Valid,available_iff,parameter_iff,value_iff,List.all_eq_true,in_modes,
      none_or,and_assoc, *]

theorem Valid.typed {d : Code ctx t} (h : Valid κ d) : Typed ctx d.term t := by
  induction d generalizing κ with
  | var i hi => exact .var hi
  | unit => exact .unit
  | lam _ ih => exact .lam (ih h.2.2.2)
  | recFun _ ih => exact .recFun (ih h.2.2.2)
  | app _ _ hf hx => exact .app (hf h.2.2.1) (hx h.2.2.2)
  | @tabs ctx b body ih =>
    obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨⟨u,bodyKind⟩,_⟩ := (common_iff ..).mp hg
    exact .tabs h.2.2.1 (ih (h.2.2.2 u (by simp [bodyKind])))
  | inst _ a ih => exact .inst (ih h.2.2.1) a

end Koto.RecursiveFunctions.Usage
