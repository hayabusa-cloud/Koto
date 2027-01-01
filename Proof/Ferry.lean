import Proof.Lifetime

/-! Direct table lowering for typed aggregate expressions. Ports and
tables have fixed layouts. The stack contains only untagged words. -/
namespace Koto.Ferry

variable {S V : Type} {E : S → S → S → Type} {s t u : S}

structure Source (S : Type) (E : S → S → S → Type) (V : Type) where
  size : S → Nat
  act : {s t u : S} → E s t u → Nat → Nat → Nat
  see : S → Nat → V

structure Image (S : Type) (E : S → S → S → Type) (V : Type) where
  stride : S → Nat
  pair : {s t u : S} → E s t u → Array Nat
  output : S → Array V

variable (q : Source S E V)

def compile : Image S E V where
  stride := q.size
  pair {s t _} e := Array.ofFn fun k : Fin (q.size s * q.size t) =>
    q.act e (k.val / q.size t) (k.val % q.size t)
  output s := Array.ofFn fun k : Fin (q.size s) => q.see s k.val

theorem cell (e : E s t u) {x y : Nat} (hx : x < q.size s) (hy : y < q.size t) :
    ((compile q).pair e)[q.size t * x + y]? = some (q.act e x y) := by
  have lt : q.size t * x + y < q.size s * q.size t := by
    rw [Nat.mul_comm (q.size s)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hy _)
      (by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ hx)
  rw [compile,Array.getElem?_ofFn,dite_eq_left lt]
  simp [Nat.mul_add_div (Nat.zero_lt_of_lt hy),Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hy]

theorem output (s : S) (a : Nat) (h : a < q.size s) :
    ((compile q).output s)[a]? = some (q.see s a) := by
  simp [compile,h]

inductive Term (E : S → S → S → Type) : S → Type
  | input {s : S} : Nat → Term E s
  | merge {s : S} : Term E s → Term E s → Term E s
  | apply {s t u : S} : E s t u → Term E s → Term E t → Term E u

inductive Ins (E : S → S → S → Type)
  | push : Nat → Ins E
  | join : Ins E
  | lookup {s t u : S} : E s t u → Ins E

inductive Event (E : S → S → S → Type)
  | load : Nat → Event E
  | union : Event E
  | atPair {s t u : S} : E s t u → Nat → Event E
  | answer : S → Nat → Event E

def value : {s : S} → Term E s → Nat
  | _, .input n => n
  | _, .merge p r => value p ||| value r
  | _, .apply e p r => q.act e (value p) (value r)

def Fits : {s : S} → Term E s → Prop
  | s, .input n => n < q.size s
  | s, .merge p r => Fits p ∧ Fits r ∧ value q (.merge p r) < q.size s
  | u, .apply e p r => Fits p ∧ Fits r ∧ value q (.apply e p r) < q.size u

theorem bound (p : Term E s) (ok : Fits q p) : value q p < q.size s := by
  cases p with
  | input => exact ok
  | merge | apply => exact ok.2.2

def direct : {s : S} → Term E s → List (Event E)
  | _, .input n => [.load n]
  | _, .merge p r => direct p ++ (direct r ++ [.union])
  | _, .apply (t:=t) e p r =>
    direct p ++ (direct r ++ [.atPair e (q.size t * value q p + value q r)])

def emit : {s : S} → Term E s → List (Ins E) → List (Ins E)
  | _, .input n, k => .push n :: k
  | _, .merge p r, k => emit p (emit r (.join :: k))
  | _, .apply e p r, k => emit p (emit r (.lookup e :: k))

abbrev Result (E : S → S → S → Type) := Option (List Nat × List (Event E))

def prefixTrace (es : List (Event E)) : Result E → Result E
  | none => none
  | some (st,events) => some (st, es ++ events)

variable (image : Image S E V)

def execute : List (Ins E) → List Nat → Result E
  | [], st => some (st,[])
  | .push n :: k, st => prefixTrace [.load n] (execute k (n::st))
  | .join :: k, b::a::st => prefixTrace [.union] (execute k ((a ||| b)::st))
  | .lookup (t:=t) e :: k, b::a::st =>
    let addr := image.stride t * a + b
    match (image.pair e)[addr]? with
    | none => none
    | some v => prefixTrace [.atPair e addr] (execute k (v::st))
  | _,_ => none

theorem chain (xs ys : List (Event E)) (r : Result E) :
    prefixTrace xs (prefixTrace ys r) = prefixTrace (xs ++ ys) r := by
  cases r <;> simp [prefixTrace,List.append_assoc]

theorem lower (p : Term E s) (ok : Fits q p) (k : List (Ins E)) (st : List Nat) :
    execute (compile q) (emit p k) st =
      prefixTrace (direct q p) (execute (compile q) k (value q p :: st)) := by
  induction p generalizing k st with
  | input => simp [emit,execute,value,direct]
  | merge p r hp hr =>
    rw [emit,hp ok.1,hr ok.2.1,execute,chain,chain,direct,value,List.append_assoc]
  | apply e p r hp hr =>
    rw [emit,hp ok.1,hr ok.2.1,execute]
    simp only [show (compile q).stride = q.size from rfl,
      cell q e (bound q p ok.1) (bound q r ok.2.1),chain,direct,value]

def finish (s : S) (code : List (Ins E)) : Option (V × List (Event E)) := do
  let ([a],trace) ← execute image code [] | none
  let v ← (image.output s)[a]?
  return (v,trace ++ [.answer s a])

theorem exact_run (p : Term E s) (ok : Fits q p) :
    finish (compile q) s (emit p []) =
      some (q.see s (value q p),direct q p ++ [.answer s (value q p)]) := by
  simp [finish,lower q p ok,execute,prefixTrace,output q _ _ (bound q p ok)]

theorem cost (p : Term E s) (k : List (Ins E)) :
    (emit p k).length = (direct q p).length + k.length := by
  induction p generalizing k with
  | input => simp [emit,direct,Nat.add_comm]
  | merge _ _ hp hr | apply _ _ _ hp hr =>
    simp [emit,direct,hp,hr]
    omega

theorem safe {loans : Lifetime.Loans} {first last : Lifetime.State}
    {es : List Lifetime.Event} (host : Lifetime.Run loans first es last)
    (valid : Lifetime.Safe loans first) (p : Term E s) (ok : Fits q p) :
    finish (compile q) s (emit p []) =
      some (q.see s (value q p),direct q p ++ [.answer s (value q p)]) ∧
    Lifetime.Safe loans last ∧ ∀ k ∈ first.live, ∀ u ∈ loans k, u ∈ last.retired →
      Lifetime.Event.cqe k false ∈ es :=
  ⟨exact_run q p ok,host.preserves_safe valid,
    fun _ h _ hu => Lifetime.retirement_requires_terminal host valid h hu⟩

end Koto.Ferry
