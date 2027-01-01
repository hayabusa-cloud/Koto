import MosaicHorn

/-! An unbounded family. Each of n disclosures specifies a pair and
hides which member occurred. Exactly 2^n minimal worlds survive. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

abbrev Token := Nat × Bool

def discrete (E : Type) : Order E where
  rel := Eq
  refl _ := rfl
  trans := Eq.trans

instance [DecidableEq E] : DecidableRel (discrete E).rel := fun x y =>
  inferInstanceAs (Decidable (x = y))

theorem atom : cone (discrete E) x i ↔ i ∈ x := by
  simp [cone,discrete]

def either (n : Nat) : Test Token :=
  .probe (n,true) (.ret true) (bit (n,false))

def questions : Nat → List (Test Token)
  | 0 => []
  | n+1 => questions n ++ [either n]

def add (n : Nat) (b : Bool) (s : Basis Token) := s.map (fun x => (n,b)::x)

def choices : Nat → Basis Token
  | 0 => [[]]
  | n+1 => add n true (choices n) ++ add n false (choices n)

variable {n : Nat} {b : Bool} {r : Basis Token} {a d : Support Token}

theorem count (n : Nat) : (choices n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choices,add,ih,Nat.pow_succ,Nat.mul_two]

theorem bounded (h : a ∈ choices n) (m : z' ∈ a) : Prod.fst z' < n := by
  induction n generalizing a with
  | zero =>
    have e : a = [] := List.mem_singleton.mp h
    simp [e] at m
  | succ n ih =>
    rcases List.mem_append.mp h with k|k <;>
      obtain ⟨x,t,rfl⟩ := List.mem_map.mp k <;>
      rcases List.mem_cons.mp m with rfl|q
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih t q)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ih t q)

theorem cancelToken (m : a ∈ choices n)
    (h : Subsumes (discrete Token) ((n,b)::a) ((n,b)::d)) :
    Subsumes (discrete Token) a d := by
  intro i k
  apply atom.mpr
  rcases List.mem_cons.mp (atom.mp (h i (List.mem_cons_of_mem _ k))) with rfl|q
  · exact (Nat.lt_irrefl _ (bounded m k)).elim
  exact q

theorem splitThin (h : Thin (discrete Token) (choices n)) :
    Thin (discrete Token) (add n b (choices n)) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem
    (fun m t e => ⟨fun k => e.1 (cancelToken m k),fun k => e.2 (cancelToken t k)⟩) h

theorem incomparable (n : Nat) : Thin (discrete Token) (choices n) := by
  induction n with
  | zero => exact .cons (by simp) .nil
  | succ n ih =>
    apply List.pairwise_append.mpr
    refine ⟨splitThin ih,splitThin ih,?_⟩
    intro x m y k
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,f,rfl⟩ := List.mem_map.mp k
    constructor
    · intro r
      rcases List.mem_cons.mp (atom.mp (r _ List.mem_cons_self)) with j|j
      · cases j
      exact Nat.lt_irrefl n (bounded f j)
    intro r
    rcases List.mem_cons.mp (atom.mp (r _ List.mem_cons_self)) with j|j
    · cases j
    exact Nat.lt_irrefl n (bounded e j)

theorem extra {w : World Token} :
    Allows (add n b r) w ↔ w (n,b) ∧ Allows r w := by
  constructor
  · rintro ⟨x,m,k⟩
    obtain ⟨a,e,rfl⟩ := List.mem_map.mp m
    exact ⟨(positive.mp k).1,a,e,(positive.mp k).2⟩
  rintro ⟨q,a,e,k⟩
  exact ⟨_,List.mem_map.mpr ⟨a,e,rfl⟩,positive.mpr ⟨q,k⟩⟩

theorem either_iff {w : World Token} :
    Accept w (either n) ↔ w (n,true) ∨ w (n,false) := by
  by_cases h : w (n,true) <;> simp [either,bit,Accept,h]

theorem widthBasis (n : Nat) :
    Equiv (discrete Token) (choices n) (run (discrete Token) (start Token) (questions n)) := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih =>
    intro w c
    rw [questions,run,List.foldl_append,List.foldl_cons,List.foldl_nil,step_iff c,
      choices,alternatives,extra,extra]
    constructor
    · intro h
      have b : Allows (choices n) w := h.elim And.right And.right
      exact ⟨w,c,(ih _ c).mp b,either_iff.mpr (h.imp And.left And.left),fun _ m => m⟩
    rintro ⟨v,k,e,a,le⟩
    have d := ((ih _ k).mpr e).more le
    exact (either_iff.mp a).imp (fun h => ⟨le _ h,d⟩) (fun h => ⟨le _ h,d⟩)

theorem exponential (n : Nat) :
    let state := run (discrete Token) (start Token) (questions n)
    state.length = 2^n ∧ ∀ t, SameTests (discrete Token) (fun _ => True) state t →
      2^n ≤ t.length := by
  let p := discrete Token
  have h := widthBasis n
  have a := incomparable n
  have k : Thin p (start Token) := .cons (by simp) .nil
  constructor
  · rw [← count]
    exact Nat.le_antisymm ((normalized k).least (fun w c => (h w c).symm)) (a.least h)
  intro t b
  rw [← count]
  exact a.least (fun w c => (h w c).trans (allEvents.mp (same_iff.mpr b) w c))

end Koto.Mosaic
