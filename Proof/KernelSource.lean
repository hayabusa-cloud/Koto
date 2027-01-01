import Proof.RecursiveFunctions
import Proof.Preservation

/-! Open administrative computations. The static interface and executable
    definitions are separate. In particular, the reducer has no access to
    effect rows, capability transformers or proofs of type preservation. -/
namespace Koto.Kernel
open Sequence (State Action)

abbrev SortOf (V : Type) := V → Prop
abbrev Context (V : Type) := List (SortOf V)

/-- Variables are de Bruijn indices. A pure operation in an atom must
    be total. Recursion and effects belong to computations. -/
inductive Atom (V : Type) where
  | var (i : Nat)
  | lit (v : V)
  | map (f : V → V) (a : Atom V)
  | pair (f : V → V → V) (a b : Atom V)

variable {V : Type}

def Atom.read : Atom V → Option V
  | .var _ => none
  | .lit v => some v
  | .map f a => a.read.map f
  | .pair f a b => a.read.bind fun x => b.read.map (f x)

inductive Has (Γ : Context V) : Atom V → SortOf V → Prop where
  | var : Γ[i]? = some A → Has Γ (.var i) A
  | lit : A v → Has Γ (.lit v) A
  | map : Has Γ a A → (∀ v, A v → B (f v)) → Has Γ (.map f a) B
  | pair : Has Γ a A → Has Γ b B → (∀ v w, A v → B w → C (f v w)) →
      Has Γ (.pair f a b) C

theorem Has.closed (ok : Has [] a A) : ∃ v, a.read = some v ∧ A v := by
  induction ok with
  | var h => simp at h
  | lit h => exact ⟨_,rfl,h⟩
  | map _ f ih =>
    obtain ⟨x,r,h⟩ := ih
    exact ⟨_,by simp [Atom.read,r],f x h⟩
  | pair _ _ f ih jh =>
    obtain ⟨x,r,h⟩ := ih
    obtain ⟨y,s,k⟩ := jh
    exact ⟨_,by simp [Atom.read,r,s],f x y h k⟩

theorem Has.read (ok : Has [] a A) (r : a.read = some v) : A v := by
  obtain ⟨_,read,h⟩ := ok.closed
  cases Option.some.inj (read.symm.trans r)
  exact h

/-- The first operand supplies pure variable zero. Each projection reads
    an unrestricted value in the surrounding kernel context. -/
inductive Arguments (V : Type) where
  | nil
  | cons (a : Atom V) (project : V → RecursiveFunctions.Term) (rest : Arguments V)

namespace Arguments
open RecursiveFunctions

inductive Fits (Γ : Kernel.Context V) : Arguments V → RecursiveFunctions.Context → Prop where
  | nil : Fits Γ .nil []
  | cons : Has Γ a A → (∀ x, A x → Value (f x) ∧ Typed [] (f x) τ) →
      Fits Γ xs Δ → Fits Γ (.cons a f xs) (τ :: Δ)

def read : Arguments V → Option (Nat → Term)
  | .nil => some Term.var
  | .cons a f xs => a.read.bind fun v => xs.read.map (Term.push (f v))

/-- Closed residuals bypass substitution, including on every recursive step. -/
def close (xs : Arguments V) (e : Term) : Option Term :=
  match xs with
  | .nil => some e
  | .cons .. => xs.read.map e.sub

theorem Fits.read (ok : Fits [] xs Δ) : ∃ σ, xs.read = some σ ∧
    (∀ i, Value (σ i)) ∧ (∀ {i τ}, Δ[i]? = some τ → Typed [] (σ i) τ) := by
  induction ok with
  | nil => exact ⟨_,rfl,fun _ => .var,by simp⟩
  | @cons _ _ project _ _ _ h f _ ih =>
    obtain ⟨x,r,hx⟩ := h.closed
    obtain ⟨v,t⟩ := f x hx
    obtain ⟨σ,s,vs,ts⟩ := ih
    refine ⟨Term.push (project x) σ,by simp [Arguments.read,r,s],?_,?_⟩
    · intro i
      cases i with
      | zero => exact v
      | succ => exact vs _
    · intro i τ eq
      cases i with
      | zero => cases Option.some.inj eq; exact t
      | succ => exact ts eq

theorem Fits.closed (ok : Fits [] xs Δ) (body : Typed Δ e τ) :
    ∃ z, xs.close e = some z ∧ Typed [] z τ := by
  obtain ⟨σ,r,v,t⟩ := ok.read
  cases ok with
  | nil => exact ⟨_,rfl,body⟩
  | cons => exact ⟨_,by simp only [close,r,Option.map_some],body.values v t⟩

end Arguments

inductive Op where
  | user (name : Nat)
  | ask
  | shift (site : Nat)
  | blocked
  | more
  deriving DecidableEq

/-- A row records where an operation can be exposed. The parameter and
    answer types are global to an operation, the residual state is local. -/
abbrev Row := Op → State → Prop
def Sub (d e : Row) := ∀ o s, d o s → e o s
theorem Sub.refl (d : Row) : Sub d d := fun _ _ h => h
theorem Sub.trans (a : Sub d e) (b : Sub e f) : Sub d f := fun o s h => b o s (a o s h)

inductive Depth where
  | shallow | deep
  deriving DecidableEq

def Depth.select (m : Depth) (inside outside : α) :=
  match m with
  | .shallow => inside
  | .deep => outside

inductive Term (V : Type) where
  | ret (a : Atom V)
  | bind (p q : Term V)
  | branch (test : V → Bool) (a : Atom V) (yes no : Term V)
  | perform (op : Op) (param : Atom V)
  | handle (name : Nat) (p : Term V)
  | call (address : V → Nat) (arg : Atom V)
  | runPure (p : RecursiveFunctions.Term) (args : Arguments V)
  | action (a : Action)

def Term.eval (e : RecursiveFunctions.Term) : Term V := .runPure e .nil

/-- A clause may branch and compute before using its continuation.
    Each path either stops or supplies one answer. The suffix receives
    the result of resumption. It has no access to the spent claim. -/
inductive Clause (V : Type) where
  | stop (p : Term V)
  | resume (arg : Atom V) (suffix : Term V)
  | bind (p : Term V) (q : Clause V)
  | branch (test : V → Bool) (a : Atom V) (yes no : Clause V)

structure Delimiter (V : Type) where
  onReturn : Term V
  lookup : Op → Option (Depth × Clause V)

structure Program (V : Type) where
  code : Nat → Term V
  handler : Nat → Delimiter V
  pureValue : RecursiveFunctions.Term → V
  reply : Action → Bool → V

structure FunctionSpec (V : Type) where
  input : SortOf V
  start : State
  effects : Row
  result : SortOf V
  finish : State

structure Port (V : Type) where
  effects : Row
  result : SortOf V
  finish : State

structure Region (V : Type) where
  inside : Port V
  outside : Port V

structure Interface (V : Type) where
  input : Op → SortOf V
  answer : Op → SortOf V
  fn : Nat → FunctionSpec V
  region : Nat → Region V
  eval : RecursiveFunctions.Ty → SortOf V
  reply : Action → SortOf V


inductive Typed (I : Interface V) : Context V → Row → State → Term V → SortOf V → State → Prop where
  | ret : Has Γ a A → Typed I Γ d s (.ret a) A s
  | bind : Typed I Γ d s p A u → Typed I (A :: Γ) d u q B t → Typed I Γ d s (.bind p q) B t
  | branch : Has Γ a A → Typed I Γ d s p B t → Typed I Γ d s q B t →
      Typed I Γ d s (.branch test a p q) B t
  | perform : Has Γ a (I.input op) → d op s → Typed I Γ d s (.perform op a) (I.answer op) s
  | handle :
      Typed I Γ (I.region h).inside.effects s p (I.region h).inside.result
        (I.region h).inside.finish →
      Sub (I.region h).outside.effects d →
      Typed I Γ d s (.handle h p) (I.region h).outside.result (I.region h).outside.finish
  | call : Has Γ a A →
      (∀ v, A v → (I.fn (f v)).input v ∧ (I.fn (f v)).start = s ∧
        Sub (I.fn (f v)).effects d ∧ (I.fn (f v)).result = B ∧ (I.fn (f v)).finish = t) →
      Typed I Γ d s (.call f a) B t
  | runPure : RecursiveFunctions.Typed Δ e τ → Arguments.Fits Γ xs Δ →
      Typed I Γ d s (.runPure e xs) (I.eval τ) s
  | action : a.Valid s t → Typed I Γ d s (.action a) (I.reply a) t

theorem Typed.eval {I : Interface V} (body : RecursiveFunctions.Typed [] e τ) :
    Typed I Γ d s (.eval e) (I.eval τ) s := .runPure body .nil

/-- The saved continuation starts at the cut and returns to port Z.
    A computation before the resume must restore the cut's exact input. -/
inductive Arm (I : Interface V) (answer : SortOf V) (cut : State) (Z B : Port V) :
    Context V → State → Clause V → Prop where
  | stop : cut = Z.finish → Typed I Γ B.effects s p B.result B.finish →
      Arm I answer cut Z B Γ s (.stop p)
  | resume : Has Γ a answer →
      Typed I (Z.result :: Γ) B.effects Z.finish q B.result B.finish →
      Arm I answer cut Z B Γ cut (.resume a q)
  | bind : Typed I Γ B.effects s p A u → Arm I answer cut Z B (A :: Γ) u q →
      Arm I answer cut Z B Γ s (.bind p q)
  | branch : Has Γ a A → Arm I answer cut Z B Γ s p → Arm I answer cut Z B Γ s q →
      Arm I answer cut Z B Γ s (.branch test a p q)

structure Handles (I : Interface V) (h : Delimiter V) (inside outside : Port V) : Prop where
  returns : Typed I [inside.result] outside.effects inside.finish h.onReturn outside.result outside.finish
  forward : ∀ o s, inside.effects o s → h.lookup o = none → outside.effects o s
  cuts : ∀ o s m c, inside.effects o s → h.lookup o = some (m,c) →
    (m = .shallow → Sub inside.effects outside.effects) ∧
    Arm I (I.answer o) s (m.select inside outside) outside [I.input o] s c

/-- Calls have a separate entry contract. Handler cuts, pure evaluation
    and host replies obey the same laws for every choice of entry rule. -/
structure CheckedFor (I : Interface V) (P : Program V) (body : Nat → Prop) : Prop where
  code : ∀ i, body i
  handler : ∀ h, Handles I (P.handler h) (I.region h).inside (I.region h).outside
  pureValue : ∀ v τ, RecursiveFunctions.Value v → RecursiveFunctions.Typed [] v τ →
    I.eval τ (P.pureValue v)
  reply : ∀ a b, I.reply a (P.reply a b)

abbrev Checked (I : Interface V) (P : Program V) :=
  CheckedFor I P fun i => Typed I [(I.fn i).input] (I.fn i).effects (I.fn i).start
    (P.code i) (I.fn i).result (I.fn i).finish

end Koto.Kernel
