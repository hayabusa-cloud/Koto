import FacetBits

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

structure Layout (I : Type) (n : Nat) where
  pack : (I → Bool) → Fin n
  unpack : Fin n → I → Bool
  restore : ∀ p, unpack (pack p) = p

def bit (x : Bool) : Fin 2 := if x then 1 else 0

def consLayout {k n : Nat} (a : Layout (Fin k) n) :
    Layout (Fin (k+1)) (n*2) where
  pack p := index (a.pack (fun i => p i.succ)) (bit (p 0))
  unpack i := Fin.cases ((Braid.unpack i).2 == (1 : Fin 2))
    (a.unpack (Braid.unpack i).1)
  restore p := by
    simp only [unpackIndex,a.restore]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      cases p 0 <;> rfl
    · simp

def layout : (n : Nat) → Layout (Fin n) (2^n)
  | 0 => ⟨fun _ => 0,fun _ => Fin.elim0,fun _ => funext fun i => Fin.elim0 i⟩
  | n+1 => consLayout (layout n)

variable {T I J H : Type} {f : I → T → Bool} {d : J → T → Bool}
  {ct : Cover T} {ci : Cover I} {cj : Cover J} {x y : T → Bool}

variable {n m : Nat}

def emitBits (ct : Cover T) (f : I → T → Bool) (a : Layout I m) (y : T → Bool) :=
  a.pack (collect ct f y)

def prior (ct : Cover T) (ci : Cover I) (f : I → T → Bool) (d : J → T → Bool)
    (x : T → Bool) (a : Layout I m) (k : Fin m) :=
  translate ct ci f d x (a.unpack k)

theorem priorOK {a : Layout I m} (h : canChange ct ci cj f d x = true) :
    meaning (prior ct ci f d x a (emitBits ct f a y)) =
      status (groups d) (add (meaning x) (meaning y)) := by
  rw [prior,emitBits,a.restore]
  exact translatesBits (changeCheck.mp h)

def zero (_ : T) := false

theorem priorEmpty {a : Layout I m} (h : canChange ct ci cj f d zero = true) :
    meaning (prior ct ci f d zero a (emitBits ct f a y)) =
      status (groups d) (meaning y) := by
  rw [priorOK h]
  have e : add (meaning zero) (meaning y) = meaning y := by
    funext t
    simp [add,meaning,zero]
  rw [e]

theorem directOK {a : Layout J n} :
    meaning (a.unpack (emitBits ct d a y)) = status (groups d) (meaning y) := by
  rw [emitBits,a.restore,collected]

structure Edition (T J : Type) (D : J → Bag T) (m : Nat) where
  readout : Fin m → J → Bool
  carries : Fin m → Bag T → Prop
  sound : ∀ {k y}, carries k y → meaning (readout k) = status D y

def current (ct : Cover T) (d : J → T → Bool) (a : Layout J n) :
    Edition T J (groups d) n where
  readout := a.unpack
  carries k v := ∃ u, k = emitBits ct d a u ∧ v = meaning u
  sound := by rintro k v ⟨_,rfl,rfl⟩; exact directOK

def old (a : Layout I m) (h : canChange ct ci cj f d zero = true) :
    Edition T J (groups d) m where
  readout := prior ct ci f d zero a
  carries k v := ∃ u, k = emitBits ct f a u ∧ v = meaning u
  sound := by rintro k v ⟨_,rfl,rfl⟩; exact priorEmpty h

end Koto.Facet
