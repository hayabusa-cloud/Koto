import TelltaleChannel
import BraidGraph

namespace Koto.Telltale
open Braid

variable {n : Nat} {A B : Type}

abbrev Row (n : Nat) := Fin n → Fin n

def near [BEq A] [BEq B] (a : Fin n → A) (b : Fin n → B) (x : Fin n) :=
  (List.finRange n).filter fun y => a x == a y || b x == b y

section
variable [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
  {a : Fin n → A} {b : Fin n → B} {x y : Fin n}

theorem near_iff : y ∈ near a b x ↔ a x = a y ∨ b x = b y := by
  simp [near]

theorem path : Arrives (near a b) x y ↔ Joined (kernel a) (kernel b) x y := by
  constructor
  · intro h
    induction h with
    | start => exact .id _
    | more _ e k =>
      rcases near_iff.mp e with l|l
      · exact .chain k (.localEq l)
      exact .chain k (.hidden l)
  intro h
  suffices ∀ z, Arrives (near a b) z x ↔ Arrives (near a b) z y from
    (this x).mp .start
  induction h with
  | id => exact fun _ => Iff.rfl
  | localEq e =>
    exact fun _ => ⟨fun k => .more k (near_iff.mpr (.inl e)),
      fun k => .more k (near_iff.mpr (.inl (Eq.symm e)))⟩
  | hidden e =>
    exact fun _ => ⟨fun k => .more k (near_iff.mpr (.inr e)),
      fun k => .more k (near_iff.mpr (.inr (Eq.symm e)))⟩
  | rev _ p => exact fun _ => (p _).symm
  | chain _ _ p q => exact fun _ => (p _).trans (q _)
end

def tab (a : Fin n → A) := (Vector.ofFn a).get

theorem tab_eq (a : Fin n → A) : tab a = a := by
  funext i
  simp [tab,Vector.get,Vector.ofFn]
  rfl

def label (test : Fin n → Fin n → Bool) : Row n :=
  tab fun x => ((List.finRange n).find? (test x)).getD x

theorem identifies {r : Rel (Fin n)} (test : Fin n → Fin n → Bool)
    (spec : ∀ x y, test x y = true ↔ r x y) (id : ∀ x, r x x)
    (eq : ∀ x y, r x y ↔ r x = r y) (x y : Fin n) :
    label test x = label test y ↔ r x y := by
  have found (z : Fin n) : r z (label test z) := by
    rw [label,tab_eq]
    cases e : (List.finRange n).find? (test z) with
    | none => exact id z
    | some v => exact (spec z v).mp (List.find?_some e)
  constructor
  · intro e
    have k := found x
    rw [e] at k
    exact (eq _ _).mpr (((eq _ _).mp k).trans ((eq _ _).mp (found y)).symm)
  intro e
  have h : test x = test y := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [spec,spec,(eq _ _).mp e]
  rw [label,tab_eq]
  rw [h]
  cases k : (List.finRange n).find? (test y) with
  | some => rfl
  | none =>
    have z := List.find?_eq_none.mp k y (List.mem_finRange y)
    simp [(spec y y).mpr (id y)] at z

def classify [BEq A] (a : Fin n → A) : Row n := label fun x y => a x == a y

theorem classify_eq [BEq A] [LawfulBEq A] (a : Fin n → A) (x y : Fin n) :
    classify a x = classify a y ↔ a x = a y := by
  apply identifies (r:=kernel a) _ (by simp [kernel]) (fun _ => rfl) _ x y
  intro u v
  exact ⟨fun e => by unfold kernel at *; rw [e],
    fun e => (congrFun e v).mpr rfl⟩

def signal (a b : Row n) : Row n :=
  label fun x =>
    let region := search (indices n) (near a b) x
    fun y => region.contains y

theorem signal_eq (a b : Row n) (x y : Fin n) :
    signal a b x = signal a b y ↔ Joined (kernel a) (kernel b) x y := by
  exact identifies _ (by simp [searched,path])
    Joined.id (fun _ _ => row.symm) x y

end Koto.Telltale
