import WeirWindow

/-! At a receiver handoff, all possible unread messages contain the
same read count. Existing commitments are therefore a precolored
clique. Preserve the words by changing the future bindings. -/
namespace Koto.WeirRepair
open WeirWindow RippleWidth

abbrev Pin := Nat × Nat

def Twin (x y : Pin) := x.1 = y.1 ↔ x.2 = y.2

def Locks (lo : Code) (k n q : Nat) (x : Pin) :=
  Region k n x.1 ∧ lo x.1 ≤ k ∧ x.2 < q

def Agree (pins : List Pin) := ∀ x ∈ pins, ∀ y ∈ pins, Twin x y

def Keeps (pins : List Pin) (a : Code) := ∀ x ∈ pins, a x.1 = x.2

def cross (i j v : Nat) := if v = i then j else if v = j then i else v

theorem reflect (i j v : Nat) : cross i j (cross i j v) = v := by
  by_cases a : v = i
  · simp [cross,a]
  by_cases b : v = j
  · simp [cross,b]
  simp [cross,a,b]

def rename (seed : Code) : List Pin → Code
  | [] => id
  | x::xs =>
    let u := rename seed xs
    cross (u (seed x.1)) x.2 ∘ u

theorem injective (seed : Code) (pins : List Pin) (i j : Nat)
    (h : rename seed pins i = rename seed pins j) : i = j := by
  induction pins with
  | nil => exact h
  | cons x xs ih =>
    let u := rename seed xs
    have e := congrArg (cross (u (seed x.1)) x.2) h
    simp only [rename,Function.comp_apply,u,reflect] at e
    exact ih e

theorem bounded (seed : Code) (pins : List Pin) (q : Nat)
    (bounds : ∀ x ∈ pins, seed x.1 < q ∧ x.2 < q) (i : Nat) (lt : i < q) :
    rename seed pins i < q := by
  induction pins generalizing i with
  | nil => exact lt
  | cons x xs ih =>
    have u := bounds x List.mem_cons_self
    have a := ih (fun y h => bounds y (List.mem_cons_of_mem _ h))
    have b := a _ u.1
    have c := a _ lt
    rw [rename,Function.comp_apply,cross]
    split <;> first | exact u.2 | split <;> assumption

theorem fixed (seed : Code) (pins : List Pin) (ok : Agree pins)
    (diff : ∀ x ∈ pins, ∀ y ∈ pins, seed x.1 = seed y.1 → x.1 = y.1) :
    Keeps pins (rename seed pins ∘ seed) := by
  induction pins with
  | nil => simp [Keeps]
  | cons x xs ih =>
    have add : ∀ y ∈ xs, y ∈ x::xs := fun _ h => List.mem_cons_of_mem _ h
    have prior := ih (fun a ha b hb => ok a (add _ ha) b (add _ hb))
      (fun a ha b hb => diff a (add _ ha) b (add _ hb))
    intro y h
    rw [Function.comp_apply,rename,Function.comp_apply,cross]
    split
    next eq =>
      exact ((ok _ h _ List.mem_cons_self).mp
        (diff _ h _ List.mem_cons_self (injective _ _ _ _ eq))).symm
    next ne =>
      rcases List.mem_cons.mp h with e|mem
      · subst y; contradiction
      have v := prior y mem
      rw [Function.comp_apply] at v
      rw [ite_eq_right (fun eq => ne (by rw [(ok y (add _ mem) x List.mem_cons_self).mpr
        (v.symm.trans eq)])),v]

variable (lo : Code) (k n q : Nat)

def rebuild (pins : List Pin) : Code :=
  let seed := dense lo k n
  rename seed pins ∘ seed

def Works (pins : List Pin) (a : Code) :=
  Valid lo k n a ∧ Inside a k n q ∧ Keeps pins a

theorem distinct (a : Code) (ok : Valid lo k n a) (x y : Pin)
    (u : Locks lo k n q x) (v : Locks lo k n q y) (eq : a x.1 = a y.1) : x.1 = y.1 := by
  unfold Locks Region at u v
  rcases Nat.lt_trichotomy x.1 y.1 with lt|same|lt
  · exact False.elim (ok _ _ u.1.1 lt v.1.2 (by omega) eq)
  · exact same
  exact False.elim (ok _ _ v.1.1 lt u.1.2 (by omega) eq.symm)


theorem feasible (valid : ∀ i, lo i ≤ i) (pins : List Pin)
    (locked : ∀ x ∈ pins, Locks lo k n q x) :
    (∃ a, Works lo k n q pins a) → tail lo n k ≤ q ∧ Agree pins := by
  rintro ⟨a,safe,limit,keep⟩
  refine ⟨necessary lo valid safe (fits limit),?_⟩
  intro x hx y hy
  unfold Twin
  rw [← keep x hx,← keep y hy]
  exact ⟨congrArg a,distinct lo k n q a safe _ _ (locked _ hx) (locked _ hy)⟩

theorem construct (pins : List Pin) (locked : ∀ x ∈ pins, Locks lo k n q x)
    (size : tail lo n k ≤ q) (ok : Agree pins) :
    Works lo k n q pins (rebuild lo k n pins) ∧ AllWindows lo k n (rebuild lo k n pins) := by
  let seed := dense lo k n
  obtain ⟨safe,limit⟩ := compact lo k n
  have small : Inside seed k n q := fun i h => Nat.lt_of_lt_of_le (limit _ h) size
  have bound := fun x hx => And.intro (small _ (locked x hx).1) (locked x hx).2.2
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact fun i j a b c e eq => safe _ _ a b c e (injective seed pins _ _ eq)
  · exact fun i m => bounded seed pins q bound _ (small i m)
  · exact fixed seed pins ok (fun x hx y hy => distinct lo k n q seed safe x y
      (locked _ hx) (locked _ hy))
  intro i j _ _
  exact renamed lo (rename seed pins ∘ fun v => (palette lo n k).idxOf v) i j

theorem exact (valid : ∀ i, lo i ≤ i) (pins : List Pin)
    (locked : ∀ x ∈ pins, Locks lo k n q x) :
    (∃ a, Works lo k n q pins a) ↔
      Works lo k n q pins (rebuild lo k n pins) ∧ AllWindows lo k n (rebuild lo k n pins) := by
  constructor
  · intro h
    obtain ⟨sz,ok⟩ := feasible lo k n q valid pins locked h
    exact construct lo k n q pins locked sz ok
  exact fun h => ⟨_,h.1⟩

end Koto.WeirRepair
