import Proof.Lifetime

/-! A port commits one ordinal per message. Rank computation is pure and
    the receive register is written only on a successful in-range reply. -/
namespace Koto.Port

open Sequence (Resource)

-- The offsets of a sum and the strides of a product are independent of
-- the representation the host uses for the corresponding wire frame.
def split (n v : Nat) : Sum Nat Nat := if v < n then .inl v else .inr (v - n)

theorem sum_left {v n : Nat} (h : v < n) : split n v = .inl v := by simp [split, h]

theorem sum_right (n v : Nat) : split n (n+v) = .inr v := by simp [split]

theorem product {x y n m : Nat} (a : x < n) (b : y < m) :
    x*m+y < n*m ∧ (x*m+y)/m = x ∧ (x*m+y)%m = y := by
  have pos : 0 < m := by omega
  have low := Nat.mul_le_mul_right m a
  rw [Nat.succ_mul] at low
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt b, Nat.zero_add]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt b]

inductive Word where
  | lit (n : Nat)
  | input (i : Nat)
  | offset (n : Nat) (v : Word)
  | pair (base : Nat) (x y : Word)
  | field (stride width : Nat) (v : Word)
  | payload (start width : Nat) (v : Word)
  | choose (cut : Nat) (v a b : Word)
  deriving DecidableEq, Repr

def Word.eval (r : List Nat) : Word → Nat
  | .lit n => n
  | .input i => r[i]?.getD 0
  | .offset n v => n + v.eval r
  | .pair m a b => a.eval r * m + b.eval r
  | .field n m v => v.eval r / n % m
  | .payload n m v => (v.eval r - n) % m
  | .choose n v a b => if v.eval r < n then a.eval r else b.eval r

def Word.width (r : List Nat) : Word → Nat
  | .lit n => n+1
  | .input i => r[i]?.getD 0
  | .offset n v => n + v.width r
  | .pair m a _ => a.width r * m
  | .field _ m _ | .payload _ m _ => m
  | .choose _ _ a b => max (a.width r) (b.width r)

def Word.valid (r : List Nat) (w : Word) : Bool :=
  0 < w.width r && w.width r ≤ 4294967295 && match w with
  | .lit _ | .input _ => true
  | .offset _ v | .payload _ _ v => v.valid r
  | .field n _ v => 0 < n && v.valid r
  | .pair m a b => b.width r ≤ m && a.valid r && b.valid r
  | .choose _ v a b => v.valid r && a.valid r && b.valid r

def Fits (values sizes : List Nat) : Prop :=
  ∀ i : Nat, 0 < sizes[i]?.getD 0 → values[i]?.getD 0 < sizes[i]?.getD 0

theorem Word.bounded {r s : List Nat} (h : Fits r s) (w : Word) (ok : w.valid s) :
    w.eval r < w.width s := by
  induction w with
  | lit n => simp [eval,width]
  | input i =>
    rw [valid] at ok
    exact h i (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  | offset n v ih =>
    simp only [valid, Bool.and_eq_true] at ok
    exact Nat.add_lt_add_left (ih ok.2) n
  | pair m a b ia ib =>
    rw [valid] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (product (ia ok.2.1.2) (Nat.lt_of_lt_of_le (ib ok.2.2) ok.2.1.1)).1
  | field n m v _ =>
    rw [valid] at ok
    simp only [Bool.and_eq_true, width] at ok
    exact Nat.mod_lt _ (of_decide_eq_true ok.1.1)
  | payload n m v _ =>
    rw [valid] at ok
    simp only [Bool.and_eq_true, width] at ok
    exact Nat.mod_lt _ (of_decide_eq_true ok.1.1)
  | choose n v a b _ ia ib =>
    rw [valid] at ok
    simp only [Bool.and_eq_true] at ok
    simp only [eval,width]
    split
    · exact Nat.lt_of_lt_of_le (ia ok.2.1.2) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ib ok.2.2) (Nat.le_max_right ..)

inductive Op where
  | acquire (r : Resource)
  | accept (r : Resource)
  | delegate (r : Resource)
  | release (r : Resource)
  | recv (schema : String) (size : Nat) (slot : Option Resource)
  | send (schema : String) (size : Nat) (slot : Option Resource) (value : Word)
  | close
  | ret (size : Nat) (result : Word)
  deriving DecidableEq, Repr

structure Context where
  held : List Resource
  sizes : List Nat := []
  closed : Bool := false
  deriving DecidableEq, Repr

def permitted (c : Context) (r : Option Resource) := r.all (c.held.contains ·)

def checked (c : Context) (ops : List Op) : Bool :=
  match ops with
  | [] => false
  | a :: tail =>
    match a with
    | .acquire r | .accept r =>
      !c.closed && !c.held.contains r && checked {c with held := r :: c.held} tail
    | .delegate r => !c.closed && c.held.contains r && checked {c with held := c.held.erase r} tail
    | .release r => c.held.contains r && checked {c with held := c.held.erase r} tail
    | .recv _ size r => !c.closed && permitted c r && 0 < size && size ≤ 4294967295 &&
        checked {c with sizes := c.sizes ++ [size]} tail
    | .send _ size r v => !c.closed && permitted c r && v.valid c.sizes && v.width c.sizes ≤ size &&
        checked c tail
    | .close => !c.closed && checked {c with closed := true} tail
    | .ret n v => c.closed && c.held.isEmpty && tail.isEmpty && v.valid c.sizes && v.width c.sizes ≤ n

structure Interface where
  inputs : List Resource
  code : List Op
  deriving DecidableEq, Repr

def Interface.valid (p : Interface) : Bool :=
  decide p.inputs.Nodup && checked {held := p.inputs} p.code

/-- A checked cut is indexed by the actual remaining word. A prefix can
    suspend repeatedly. A committed receive appends exactly one value. -/
inductive Commit : Context → Op → Context → Prop where
  | acquire : Commit c (.acquire r) {c with held := r :: c.held}
  | accept : Commit c (.accept r) {c with held := r :: c.held}
  | delegate : Commit c (.delegate r) {c with held := c.held.erase r}
  | release : Commit c (.release r) {c with held := c.held.erase r}
  | recv : Commit c (.recv s n r) {c with sizes := c.sizes ++ [n]}
  | send : Commit c (.send s n r e) c
  | close : Commit c .close {c with closed := true}

theorem commit_preserves {c d : Context} {a : Op} {xs : List Op}
    (step : Commit c a d) (ok : checked c (a::xs)) (once : c.held.Nodup) :
    checked d xs ∧ d.held.Nodup := by
  cases step <;> simp only [checked, Bool.and_eq_true, Bool.not_eq_true'
    ] at ok <;> refine ⟨ok.2, ?_⟩
  · exact List.nodup_cons.mpr ⟨by simpa using ok.1.2, once⟩
  · exact List.nodup_cons.mpr ⟨by simpa using ok.1.2, once⟩
  · exact once.erase _
  · exact once.erase _
  all_goals exact once

theorem returns {c : Context} {v : Word} {n : Nat} {values : List Nat}
    (ok : checked c [.ret n v]) (h : Fits values c.sizes) :
    c.held = [] ∧ c.closed ∧ v.eval values < n := by
  simp only [checked, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.2, ok.1.1.1.1, Nat.lt_of_lt_of_le (v.bounded h ok.1.2) ok.2⟩

end Koto.Port
