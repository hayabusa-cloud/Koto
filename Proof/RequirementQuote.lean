import Std

/-! Quotation of closed contextual requirements. Each ambient sort has its
    own carrier. Total host predicates and context projections are parameters. -/
namespace Koto.RequirementQuote

inductive Kind where
  | predicate | requirement | expression

/-- `testWith r` is the source function `λc. need(c,r)`. The raw grammar
    keeps malformed atoms representable so that typing and progress can be
    tested independently. Binary conjunction and disjunction with constants
    represent their finite variadic forms. -/
inductive Value {I : Type} (W : I → Type) : I → Type where
  | fn (f : W i → Bool) : Value W i
  | testWith (r : Value W i) : Value W i
  | reflect (q : Value W i) : Value W i
  | pull (f : W i → W j) (r : Value W j) : Value W i
  | constant (b : Bool) : Value W i
  | atom (p : Value W i) : Value W i
  | neg (q : Value W i) : Value W i
  | both (a b : Value W i) : Value W i
  | either (a b : Value W i) : Value W i
  | pullExpr (f : W i → W j) (q : Value W j) : Value W i

variable {I : Type} {W : I → Type}

inductive Typed : Kind → {i : I} → Value W i → Prop where
  | fn : Typed .predicate (.fn f)
  | testWith : Typed .requirement r → Typed .predicate (.testWith r)
  | reflect : Typed .expression q → Typed .requirement (.reflect q)
  | pull : Typed .requirement r → Typed .requirement (.pull f r)
  | constant : Typed .expression (.constant b)
  | atom : Typed .predicate p → Typed .expression (.atom p)
  | neg : Typed .expression q → Typed .expression (.neg q)
  | both : Typed .expression a → Typed .expression b → Typed .expression (.both a b)
  | either : Typed .expression a → Typed .expression b → Typed .expression (.either a b)
  | pullExpr : Typed .expression q → Typed .expression (.pullExpr f q)

/-- Choose the source eliminator. A predicate is applied, a requirement is
    observed with `need`, and an expression is observed with `needExpr`.
    A missing rule leaves the observation stuck. -/
def run {i : I} (k : Kind) (v : Value W i) (c : W i) : Option Bool :=
  match v, k with
  | .fn f, .predicate => some (f c)
  | .testWith r, .predicate => run .requirement r c
  | .reflect q, .requirement => run .expression q c
  | .pull f r, .requirement => run .requirement r (f c)
  | .constant b, .expression => some b
  | .atom p, .expression => run .predicate p c
  | .neg q, .expression => (run .expression q c).map Bool.not
  | .both a b, .expression => do
    if ← run .expression a c then run .expression b c else return false
  | .either a b, .expression => do
    if ← run .expression a c then return true else run .expression b c
  | .pullExpr f q, .expression => run .expression q (f c)
  | _, _ => none

/-- The total Boolean denotation of each well-typed value. Composition at a
    pullback changes the domain to the caller's ambient type. -/
inductive Denotes : Kind → {i : I} → Value W i → (W i → Bool) → Prop where
  | fn : Denotes .predicate (.fn p) p
  | testWith : Denotes .requirement r p → Denotes .predicate (.testWith r) p
  | reflect : Denotes .expression q p → Denotes .requirement (.reflect q) p
  | pull : Denotes .requirement r p → Denotes .requirement (.pull f r) (p ∘ f)
  | constant : Denotes .expression (.constant b) (fun _ => b)
  | atom : Denotes .predicate q p → Denotes .expression (.atom q) p
  | neg : Denotes .expression q p → Denotes .expression (.neg q) (fun c => !(p c))
  | both : Denotes .expression a p → Denotes .expression b q →
      Denotes .expression (.both a b) (fun c => p c && q c)
  | either : Denotes .expression a p → Denotes .expression b q →
      Denotes .expression (.either a b) (fun c => p c || q c)
  | pullExpr : Denotes .expression q p → Denotes .expression (.pullExpr f q) (p ∘ f)

theorem total {v : Value W i} (h : Typed k v) : ∃ p, Denotes k v p := by
  induction h with
  | fn => exact ⟨_, .fn⟩
  | constant => exact ⟨_, .constant⟩
  | testWith _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .testWith h⟩
  | reflect _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .reflect h⟩
  | pull _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pull h⟩
  | atom _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .atom h⟩
  | neg _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .neg h⟩
  | pullExpr _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pullExpr h⟩
  | both _ _ lh rh =>
    obtain ⟨_, left⟩ := lh
    obtain ⟨_, right⟩ := rh
    exact ⟨_, .both left right⟩
  | either _ _ lh rh =>
    obtain ⟨_, left⟩ := lh
    obtain ⟨_, right⟩ := rh
    exact ⟨_, .either left right⟩

theorem eval_denotes {v : Value W i} {p : W i → Bool} (h : Denotes k v p)
    (c : W i) : run k v c = some (p c) := by
  induction h with
  | fn | constant => rfl
  | testWith _ ih | reflect _ ih | atom _ ih => exact ih c
  | pull _ ih | pullExpr _ ih => exact ih _
  | neg _ ih => simp [run, ih]
  | both _ _ lh rh | either _ _ lh rh =>
    simp [run, lh, rh]
    split <;> simp_all

def quote (r : Value W i) : Value W i := .atom (.testWith r)

theorem quote_preserves {r : Value W i} (typed : Typed .requirement r) :
    Typed .expression (quote r) ∧ ∃ p : W i → Bool, ∀ c,
      run .requirement r c = some (p c) ∧ run .expression (quote r) c = some (p c) := by
  obtain ⟨p, h⟩ := total typed
  exact ⟨.atom (.testWith typed), p, fun c => ⟨eval_denotes h c, eval_denotes (.atom (.testWith h)) c⟩⟩

/-- A reflected requirement is observable through `need`. Putting it directly
    inside an atom would apply the reflected constructor to a context. -/
theorem reflected_atom (c : W i) :
    let r : Value W i := .reflect (.constant true)
    Typed .requirement r ∧ ¬Typed .expression (.atom r) ∧
      run .expression (.atom r) c = none ∧ run .expression (quote r) c = some true := by
  refine ⟨.reflect .constant, ?_, rfl, rfl⟩
  intro typed
  cases typed with | atom h => cases h

end Koto.RequirementQuote
