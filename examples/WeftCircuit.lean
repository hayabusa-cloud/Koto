import WeftContext
import TelltaleTables

namespace Koto.Weft
open Telltale Braid

/-- One identifier for each candidate (link, send time). Different
candidates can share endpoints, including both directions of a cycle. -/
structure Circuit (s m n : Nat) where
  read : Fin s → Nat → Row n
  keep : ∀ i {u t}, u ≤ t → ∀ x y, read i t x = read i t y → read i u x = read i u y
  src : Fin m → Fin s
  dst : Fin m → Fin s
  stamp : Fin m → Nat
  extra : Fin m → Nat
  permit : Fin m → Row n
  due : Fin s → Nat
  answer : Fin s → Row n

abbrev Mask (m : Nat) := Fin m → Bool
abbrev Signals (m n : Nat) := Fin m → Row n
abbrev Word (n : Nat) := Vector (Fin n) n

variable {s m n : Nat} (c : Circuit s m n) (a : Mask m)

def plant : Plant (Fin s) (Fin m) (Fin n) :=
  ⟨fun i t => kernel (c.read i t), c.keep, c.src, c.dst,
   fun e => c.extra e + 1, fun _ => Nat.succ_pos _, fun e => kernel (c.permit e)⟩

def slots : Calendar (Fin m) := fun e t => a e = true ∧ t = c.stamp e

def goals : Demand (Fin s) (Fin n) :=
  fun i t x y => t = c.due i → c.answer i x = c.answer i y

def feasible := Possible (plant c) (slots c a) (goals c)

def parents (i : Fin s) (t : Nat) :=
  (List.finRange m).filter fun e =>
    a e && c.dst e == i && decide (c.stamp e + (c.extra e + 1) ≤ t)

theorem member {e : Fin m} {i : Fin s} {t : Nat} : e ∈ parents c a i t ↔
    a e = true ∧ c.dst e = i ∧ c.stamp e + (c.extra e + 1) ≤ t := by
  simp [parents,and_assoc]

theorem earlier {e : Fin m} {i : Fin s} {t : Nat} (h : e ∈ parents c a i t) :
    c.stamp e < t := by
  have := (member c a).mp h
  omega

def key (r : Signals m n) (i : Fin s) (t : Nat) (x : Fin n) :=
  (c.read i t x, (parents c a i t).map fun j => r j x)

theorem keyEq (r : Signals m n) (i : Fin s) (t : Nat) (x y : Fin n) :
    key c a r i t x = key c a r i t y ↔ c.read i t x = c.read i t y ∧
      ∀ j ∈ parents c a i t, r j x = r j y := by
  simp only [key, Prod.mk.injEq, List.map_inj_left]

theorem fetched {d : Nat} {X : Type} (f : Fin d → X) : (Vector.ofFn f).get = f :=
  tab_eq f

def transmit (r : Signals m n) (e : Fin m) : Word n :=
  let k := Vector.ofFn (key c a r (c.src e) (c.stamp e))
  let adj := Vector.ofFn (near k.get (c.permit e))
  let regions := Vector.ofFn (search (indices n) adj.get)
  Vector.ofFn fun x => ((List.finRange n).find? (regions.get x).contains).getD x

theorem transmitted (r : Signals m n) (e : Fin m) (x y : Fin n) :
    (transmit c a r e).get x = (transmit c a r e).get y ↔
    Joined (kernel (key c a r (c.src e) (c.stamp e))) (kernel (c.permit e)) x y := by
  let k := key c a r (c.src e) (c.stamp e)
  let test := fun u => (search (indices n) (near k (c.permit e)) u).contains
  have h := identifies (r:=Joined (kernel k) (kernel (c.permit e))) test
    (by simp [test,searched,path]) Joined.id (fun _ _ => row.symm) x y
  simpa only [transmit,fetched,label,tab_eq,test,k] using h

/-- Each layer shares the previous materialized rows. Unavailable or
later sends cannot affect any earlier decision. -/
def layer : Nat → Vector (Word n) m
  | 0 => Vector.ofFn fun _ => Vector.ofFn id
  | k+1 =>
    let prev := layer k
    Vector.ofFn fun e => if a e && decide (c.stamp e = k) then
      transmit c a (fun j => (prev.get j).get) e else prev.get e

def wires (k : Nat) : Signals m n := fun e => ((layer c a k).get e).get

end Koto.Weft
