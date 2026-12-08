import Proof.OwnedSurface
import Proof.SurfaceTyping
import Proof.EndpointReplacement

/-! Simultaneous arguments at a structured endpoint join. Each incoming vector
    is read in its own scope before any of the new names are bound. The
    elaboration exposes ordinary lexical moves to the ownership checker. -/
namespace Koto.JoinArguments

open Sequence (Kind Resource Ty Value)
open OwnedSurface (Line Inputs)

inductive ParamType where
  | scalar (ty : Ty)
  | owner (kind : Kind)
  deriving DecidableEq, Repr

abbrev Params := List (String × ParamType)

structure Scope where
  values : Surface.Context
  owners : Inputs

private def Scope.fresh (s : Scope) (n : String) : Bool :=
  (s.owners.lookup n).isNone && (Surface.lookupType n s.values).isNone

private def Scope.add (s : Scope) (n : String) : ParamType → Scope
  | .scalar t => {s with values := (n,t)::s.values}
  | .owner k => {s with owners := (n,k)::s.owners}

def extend (s : Scope) : Params → Option Scope
  | [] => some s
  | (name,t)::ps => if s.fresh name then extend (s.add name t) ps else none

theorem extend_fresh_values {s inner : Scope} (ok : extend s ps = some inner) :
    ∀ f ∈ ps, Surface.lookupType f.1 s.values = none := by
  induction ps generalizing s inner with
  | nil => simp
  | cons f ps ih =>
    rcases f with ⟨key,ty⟩
    simp only [extend] at ok
    split at ok
    next ready =>
      have fresh : Surface.lookupType key s.values = none := by
        simpa [Scope.fresh] using (Bool.and_eq_true_iff.mp ready).2
      intro item hit
      rcases List.mem_cons.mp hit with rfl | rest
      · exact fresh
      · have h := ih ok _ rest
        cases ty with
        | owner => exact h
        | scalar t =>
          by_cases eq : item.1 = key
          · simpa only [eq] using fresh
          · simpa [Scope.add,Surface.lookupType,eq] using h
    next => cases ok

/-- The entire vector is checked in the predecessor scope, including unused inputs. -/
def arguments (s : Scope) : Params → List Surface.Expr → Option (List Line)
  | [], [] => some []
  | (name,.scalar ty)::ps, e::es => do
    guard (e.infer s.values == some ty)
    return .define name e :: (← arguments s ps es)
  | (name,.owner kind)::ps, (.var src)::es => do
    guard (s.owners.lookup src == some kind)
    return .move name src :: (← arguments s ps es)
  | _, _ => none

def advance (s : Scope) : Line → Option Scope
  | .move dst src => do return s.add dst (.owner (← s.owners.lookup src))
  | .recv t (some n) => some (s.add n (.scalar t))
  | .define n e => do return s.add n (.scalar (← e.infer s.values))
  | _ => some s

/-- All successfully resolved names of the incoming scope keep their types. -/
private structure Extends (s t : Scope) : Prop where
  values : ∀ x a, Surface.lookupType x s.values = some a → Surface.lookupType x t.values = some a
  owners : ∀ x k, s.owners.lookup x = some k → t.owners.lookup x = some k

private theorem Extends.add (h : Extends s t) (fresh : t.fresh x = true) (ty : ParamType) :
    Extends s (t.add x ty) := by
  have both := Bool.and_eq_true_iff.mp fresh
  have fv : Surface.lookupType x t.values = none := by simpa using both.2
  have fo : t.owners.lookup x = none := by simpa using both.1
  constructor
  · intro n a found
    have old := h.values n a found
    have ne : n ≠ x := by rintro rfl; simp [fv] at old
    cases ty <;> simp [Scope.add,Surface.lookupType,ne,old]
  · intro n k found
    have old := h.owners n k found
    have ne : n ≠ x := by rintro rfl; simp [fo] at old
    have diff : (n == x) = false := beq_eq_false_iff_ne.mpr ne
    cases ty <;> simp [Scope.add,List.lookup_cons,diff,old]

private theorem advance_arguments {base current inner : Scope} (le : Extends base current)
    (names : extend current ps = some inner) (checked : arguments base ps args = some ls) :
    ls.foldlM advance current = some inner := by
  induction ps generalizing current inner args ls with
  | nil => cases args <;> cases checked; exact names
  | cons f ps ih =>
    rcases f with ⟨n,t⟩
    simp only [extend] at names
    split at names
    next fresh =>
      have le' := le.add fresh t
      cases args with
      | nil => cases t <;> cases checked
      | cons e es =>
        cases t with
        | scalar ty =>
          by_cases h : e.infer base.values = some ty
          · obtain ⟨rest,hr,rfl⟩ := (by simpa [arguments,h,guard,Option.bind_eq_some_iff] using checked)
            simpa [advance,Surface.Expr.infer_mono le.values h] using ih le' names hr
          · simp [arguments,h,guard] at checked; cases checked
        | owner k =>
          cases e <;> try cases checked
          rename_i src
          by_cases h : base.owners.lookup src = some k
          · obtain ⟨rest,hr,rfl⟩ := (by simpa [arguments,h,guard,Option.bind_eq_some_iff] using checked)
            simpa [advance,le.owners src k h] using ih le' names hr
          · simp [arguments,h,guard] at checked; cases checked
    next => cases names

/-- Introducing the admitted vector one line at a time yields exactly the
    simultaneously declared scope. Later arguments cannot use a new binder. -/
theorem argument_scope (names : extend s ps = some inner) (checked : arguments s ps args = some ls) :
    ls.foldlM advance s = some inner := advance_arguments ⟨fun _ _ h => h,fun _ _ h => h⟩ names checked

inductive Source where
  | ret (value : Surface.Expr)
  | seq (line : Line) (rest : Source)
  | branch (test : Surface.Expr) (yes no : Source)
  | join (test : Surface.Expr) (params : Params) (yes no : List Surface.Expr) (body : Source)

abbrev Build := Surface.Expr → Params → List Line → List Line → OwnedSurface.Source → OwnedSurface.Source

def separate (t : Surface.Expr) (_ : Params) (y n : List Line) (tail : OwnedSurface.Source) :
    OwnedSurface.Source := .branch t (y.foldr .seq tail) (n.foldr .seq tail)

/-- Validate the original argument vectors before choosing any representation. -/
def expandWith (build : Build) (s : Scope) : Source → Option OwnedSurface.Source
  | .ret v => some (.ret v)
  | .seq l p => do return .seq l (← expandWith build (← advance s l) p)
  | .branch t y n => do return .branch t (← expandWith build s y) (← expandWith build s n)
  | .join t ps y n p => if t.infer s.values = some .bool then do
    let inner ← extend s ps
    let left ← arguments s ps y
    let right ← arguments s ps n
    let tail ← expandWith build inner p
    return build t ps left right tail
    else none


theorem bind_rel {R : α → β → Prop} {S : γ → δ → Prop}
    {f : α → Option γ} {g : β → Option δ} (rel : Option.Rel R u v)
    (next : ∀ {x y}, R x y → Option.Rel S (f x) (g y)) :
    Option.Rel S (u.bind f) (v.bind g) := by
  cases rel with
  | none => exact .none
  | some h => exact next h

/-- Changing how a join binds its two predecessors is compositional provided
    it respects the chosen relation at the common continuation. -/
theorem expandWith_rel {R : OwnedSurface.Source → OwnedSurface.Source → Prop}
    {a b : Build} (ret : ∀ v, R (.ret v) (.ret v))
    (seq : ∀ l {x y}, R x y → R (.seq l x) (.seq l y))
    (branch : ∀ t {x y u v}, R x u → R y v → R (.branch t x y) (.branch t u v))
    (join : ∀ t ps ys ns {x y}, R x y → R (a t ps ys ns x) (b t ps ys ns y))
    (p : Source) (s : Scope) : Option.Rel R (expandWith a s p) (expandWith b s p) := by
  induction p generalizing s with
  | ret v => exact .some (ret v)
  | seq l p ih =>
    cases h : advance s l with
    | none => simp only [expandWith,h]; exact .none
    | some inner =>
      simp only [expandWith,h]
      exact bind_rel (f:=fun x => some (OwnedSurface.Source.seq l x)) (g:=fun y => some (OwnedSurface.Source.seq l y))
        (ih inner) (fun rel => .some (seq l rel))
  | branch t y n iy ino =>
    exact bind_rel (iy s) (fun hy => bind_rel (ino s) (fun hn => .some (branch t hy hn)))
  | join t ps ys ns p ih =>
    by_cases typed : t.infer s.values = some .bool
    · simp only [expandWith,typed,ite_true]
      cases h : extend s ps with
      | none => exact .none
      | some inner =>
        cases hl : arguments s ps ys with
        | none => exact .none
        | some left =>
          cases hr : arguments s ps ns with
          | none => exact .none
          | some right =>
            exact bind_rel (f:=fun x => some (a t ps left right x)) (g:=fun y => some (b t ps left right y))
              (ih inner) (fun rel => .some (join t ps left right rel))
    · simp only [expandWith,typed,ite_false]; exact .none

abbrev expand := expandWith separate

def elaborate (ds : Inputs) (p : Source) : Option Surface.Program := do
  OwnedSurface.elaborate ds (← expand ⟨[],ds⟩ p)

/-- A successful join contains exactly one common body under both substitutions. -/
theorem expand_join_iff :
    expand s (.join t ps y n p) = some q ↔
      t.infer s.values = some .bool ∧ ∃ inner left right tail,
        extend s ps = some inner ∧ arguments s ps y = some left ∧
        arguments s ps n = some right ∧ expand inner p = some tail ∧
        q = .branch t (left.foldr .seq tail) (right.foldr .seq tail) := by
  by_cases h : t.infer s.values = some .bool
  · cases hi : extend s ps with
    | none => simp [expand,expandWith,h,hi]
    | some inner =>
      cases hl : arguments s ps y <;> cases hr : arguments s ps n <;>
        cases hb : expand inner p <;> simp [expand,expandWith,h,hi,hl,hr,hb,separate,eq_comm]
  · simp [expand,expandWith,h]

/-- In each syntactic arm the lexical ownership checker recovers a plan whose
    physical release word is exactly the one in the elaborated endpoint. -/
theorem elaborated_paths (ok : elaborate ds p = some core) :
    ∃ raw tree, expand ⟨[],ds⟩ p = some raw ∧
      OwnedSurface.resolve (OwnedSurface.inputEnv ds) raw = some ⟨core,tree⟩ ∧
      ∀ route e, tree.select route = some e → ∃ plan,
        OwnershipPlan.compile e (OwnedSurface.schema ds) = some plan ∧
        (OwnedSurface.releases core).select route = some plan.releases := by
  obtain ⟨raw,h,checked⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tree,hr,paths⟩ := OwnedSurface.elaborated_paths checked
  exact ⟨raw,tree,h,hr,paths⟩

/-- Direct operand positions in a finite residual after pure tests are decided.
    A selector may denote a literal, a parameter or an expression fixed by the
    incoming valuation. Boolean receives still admit both futures. -/
inductive Block (V R : Type) where
  | ret (value : V)
  | send (value : V) (tail : Block V R)
  | release (owner : R) (tail : Block V R)
  | recv (ty : Ty) (tail : Block V R)
  | close (tail : Block V R)
  | receive (yes no : Block V R)

namespace Block

def instantiate (v : V → Value) (r : R → Resource) : Block V R → Branch.Program
  | .ret x => .pure (v x)
  | .send x b => .seq (.send (v x)) (instantiate v r b)
  | .release x b => .seq (.release (r x)) (instantiate v r b)
  | .recv t b => .seq (.recv t) (instantiate v r b)
  | .close b => .seq .close (instantiate v r b)
  | .receive y n => .receive (instantiate v r y) (instantiate v r n)

def values : Block V R → List V
  | .ret x => [x]
  | .send x b => x :: b.values
  | .release _ b | .recv _ b | .close b => b.values
  | .receive y n => y.values ++ n.values

def owners : Block V R → List R
  | .ret _ => []
  | .release x b => x :: b.owners
  | .send _ b | .recv _ b | .close b => b.owners
  | .receive y n => y.owners ++ n.owners

/-- Least support for equality of two direct instantiations of a fixed shape. -/
theorem instantiate_iff (b : Block V R) (v w : V → Value) (r s : R → Resource) :
    b.instantiate v r = b.instantiate w s ↔
      (∀ x ∈ b.values, v x = w x) ∧ (∀ x ∈ b.owners, r x = s x) := by
  induction b <;> simp_all [instantiate, values, owners, List.mem_cons, or_imp,
    forall_and, and_assoc, and_left_comm, and_comm]

/-- Exact reuse at an already represented address. No branch-specific operand
    registers or late indirection are part of the instruction format. -/
theorem reuse_iff (b : Block V R) (here : Branch.Represents code pc (b.instantiate v r)) :
    Branch.Represents code pc (b.instantiate w s) ↔
      (∀ x ∈ b.values, v x = w x) ∧ (∀ x ∈ b.owners, r x = s x) := by
  rw [← instantiate_iff]
  exact ⟨EndpointReplacement.unique_residual here, fun eq => eq ▸ here⟩

end Block
end Koto.JoinArguments
