import Proof.RequirementQuote

/-! Substitution at a nonescaping read of a guarded owner. A client can
    choose its remaining code from the complete result of each inspection. -/
namespace Koto.GuardRead

inductive Representation where
  | requirement | expression

def Representation.kind : Representation → RequirementQuote.Kind
  | .requirement => .requirement
  | .expression => .expression

inductive Report (Label : Type) where
  | ok (checked : Nat)
  | err (label : Label) (checked : Nat)
  deriving DecidableEq, Repr

inductive Family (Label : Type) where
  | plain (form : Representation)
  | named (form : Representation) (label : Label)

def Family.form : Family L → Representation
  | .plain f | .named f _ => f

def Family.Answer : Family L → Type
  | .plain _ => Bool
  | .named _ _ => Report L

def Family.answer (f : Family L) (b : Bool) : f.Answer :=
  match f with
  | .plain _ => b
  | .named _ l => if b then .ok 1 else .err l 1

/-- `need`, `needExpr`, `checkRule` and `checkRuleExpr` retain the
    requirement's answer, including the full report of a named rule. -/
theorem policy_observation (f : Family L) {W : I → Type} {r : RequirementQuote.Value W i} {p : W i → Bool}
    (h : RequirementQuote.Denotes f.form.kind r p) (c : W i) :
    (RequirementQuote.run f.form.kind r c).map f.answer = some (f.answer (p c)) := by
  rw [RequirementQuote.eval_denotes h]
  rfl

/-- The policy and the owned focus occupy different fields. `A` can be a
    Boolean or an entire report. A stored policy can inspect only `C`. -/
structure Guard (C A F : Type) where
  policy : C → A
  focus : F

inductive Owner (C A F : Type) where
  | name
  | guard (g : Guard C A F)

inductive Test (C A F : Type) where
  | check (owner : Owner C A F) (world : C)
  | policy (f : C → A) (world : C)

inductive Body (C A F : Type) where
  | give (owner : Owner C A F)
  | read (test : Test C A F) (next : A → Body C A F)

inductive Slot (F : Type) where
  | name
  | focus (id : F)

inductive Transfer : Slot F → Owner C A F → Prop where
  | name : Transfer .name .name
  | guard : Transfer (.focus g.focus) (.guard g)

inductive Readable : Slot F → Test C A F → Prop where
  | borrow : Readable .name (.check .name c)
  | policy : Readable s (.policy f c)

inductive Typed : Slot F → Body C A F → Prop where
  | give : Transfer s v → Typed s (.give v)
  | read : Readable s t → (∀ a, Typed s (k a)) → Typed s (.read t k)

def Owner.resolve (g : Guard C A F) : Owner C A F → Guard C A F
  | .name => g
  | .guard v => v

def Test.observe (g : Guard C A F) : Test C A F → A
  | .check v c => (v.resolve g).policy c
  | .policy f c => f c

def Test.subst (project : Bool) (g : Guard C A F) : Test C A F → Test C A F
  | .check .name c => if project then .policy g.policy c else .check (.guard g) c
  | t => t

def Body.subst (project : Bool) (g : Guard C A F) : Body C A F → Body C A F
  | .give v => .give (.guard (v.resolve g))
  | .read t k => .read (t.subst project g) (fun a => (k a).subst project g)

private theorem typed_read (g : Guard C A F) (h : Readable .name t) :
    Readable (.focus g.focus) (t.subst true g) := by cases h <;> exact .policy

/-- Reads retain the same owned focus in the row. A return transfers the
    whole original carrier out of that row. -/
theorem substitution {b : Body C A F} (g : Guard C A F) (h : Typed .name b) :
    Typed (.focus g.focus) (b.subst true g) := by
  generalize eq : Slot.name = s at h
  induction h with
  | give move => subst s; cases move; exact .give .guard
  | read test _ ih => subst s; exact .read (typed_read g test) ih

def Body.run (g : Guard C A F) : Body C A F → List A × Guard C A F
  | .give v => ([], v.resolve g)
  | .read t k =>
    let a := t.observe g
    let rest := (k a).run g
    (a :: rest.1, rest.2)

private theorem read_answer (g env : Guard C A F) (t : Test C A F) :
    (t.subst true g).observe env = t.observe g := by
  cases t with
  | policy => rfl
  | check v c => cases v <;> rfl

theorem observations (g env : Guard C A F) (b : Body C A F) :
    (b.subst true g).run env = b.run g := by
  induction b with
  | give => rfl
  | read t k ih => simp [Body.subst,Body.run,read_answer,ih]

/-- A literal copy is a well-typed alternative exactly in bodies where
    no guard inspection uses the local name. Typing checks every arm. -/
def Test.ordinary : Test C A F → Prop
  | .check .name _ => False
  | _ => True

def Body.ordinary : Body C A F → Prop
  | .give _ => True
  | .read t k => t.ordinary ∧ ∀ a, (k a).ordinary

private theorem ordinary_read (g : Guard C A F) (h : Readable .name t) :
    Readable (.focus g.focus) (t.subst false g) ↔ t.ordinary := by
  cases h with
  | borrow => constructor <;> intro bad <;> cases bad
  | policy => exact ⟨fun _ => trivial, fun _ => .policy⟩

theorem ordinary_iff {b : Body C A F} (g : Guard C A F) (h : Typed .name b) :
    Typed (.focus g.focus) (b.subst false g) ↔ b.ordinary := by
  generalize eq : Slot.name = s at h
  induction h with
  | give move =>
    subst s; cases move
    exact ⟨fun _ => trivial, fun _ => .give .guard⟩
  | read test _ ih =>
    subst s
    constructor
    · intro ok
      cases ok with | read t k => exact ⟨(ordinary_read g test).mp t, fun a => (ih a).mp (k a)⟩
    · rintro ⟨t,k⟩
      exact .read ((ordinary_read g test).mpr t) (fun a => (ih a).mpr (k a))

theorem read_then_return (g : Guard C A F) (c : C) :
    let b : Body C A F := .read (.check .name c) (fun _ => .give .name)
    Typed .name b ∧ ¬Typed (.focus g.focus) (b.subst false g) ∧
      Typed (.focus g.focus) (b.subst true g) ∧ (b.subst true g).run g = ([g.policy c],g) := by
  intro b
  have typed : Typed .name b := .read .borrow (fun _ => .give .name)
  exact ⟨typed, fun h => ((ordinary_iff g typed).mp h).1, substitution g typed, rfl⟩

end Koto.GuardRead
