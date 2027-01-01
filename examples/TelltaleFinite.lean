import TelltaleFixed
import BraidGraph

namespace Koto.Telltale
open Braid

variable {S W : Type} {g : Net S W} {K L : State S W}

abbrev Test (S W : Type) := S × W × W

noncomputable def rank (c : Cover (Test S W)) (K : State S W) : Nat := by
  classical
  exact (c.items.filter fun p => decide (K p.1 p.2.1 p.2.2)).length

theorem shrink (c : Cover (Test S W)) (h : refines L K) (ne : L ≠ K) :
    rank c L < rank c K := by
  classical
  let live := fun M : State S W => fun p : Test S W => decide (M p.1 p.2.1 p.2.2)
  have filter (xs : List (Test S W)) :
      List.Sublist (xs.filter (live L)) (xs.filter (live K)) := by
    induction xs with
    | nil => exact .slnil
    | cons p ps ih =>
      by_cases l : L p.1 p.2.1 p.2.2
      · simpa [List.filter_cons,live,l,h _ _ _ l] using List.Sublist.cons_cons p ih
      by_cases k : K p.1 p.2.1 p.2.2
      · simpa [List.filter_cons,live,l,k] using List.Sublist.cons p ih
      simpa [List.filter_cons,live,l,k] using ih
  have sub := filter c.items
  by_cases e : c.items.filter (live L) = c.items.filter (live K)
  · apply False.elim
    apply ne
    apply antisymm h
    intro i x y m
    have k : (i,x,y) ∈ c.items.filter (live K) :=
      List.mem_filter.mpr ⟨c.full _,decide_eq_true m⟩
    rw [← e] at k
    exact of_decide_eq_true (List.mem_filter.mp k).2
  exact Nat.lt_of_le_of_ne sub.length_le (fun v => e (sub.eq_of_length v))

theorem stabilizes (c : Cover (Test S W)) (n : Nat) (h : rank c K ≤ n) :
    iterate g K n = core g K := by
  apply reaches
  induction n generalizing K with
  | zero =>
    apply stationary.mpr
    exact Classical.byContradiction fun ne =>
      Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (shrink c descends ne) h)
  | succ n ih =>
    by_cases e : tick g K = K
    · have eq (m : Nat) : iterate g K m = K := by
        induction m with
        | zero => rfl
        | succ _ k => rw [iterate,k,e]
      rw [eq]
      exact stationary.mpr e
    have v : iterate g K (n+1) = iterate g (tick g K) n := by
      clear ih h
      induction n with
      | zero => rfl
      | succ _ k => exact congrArg (tick g) k
    rw [v]
    exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (shrink c descends e) h))

theorem finite (c : Cover (Test S W)) (g : Net S W) (K : State S W) :
    iterate g K c.items.length = core g K :=
  stabilizes c _ (List.length_filter_le _ _)

theorem feasible (c : Cover (Test S W)) :
    (∃ xs P, (∀ a ∈ xs, allowed g a) ∧ Play K xs P ∧ refines P L) ↔
      refines (core g K) L := by
  constructor
  · rintro ⟨xs,P,v,h,d⟩
    exact compose (unavoidable h v inside closed) d
  intro t
  refine ⟨_,_,?_,realize g K c.items.length,by rwa [finite]⟩
  intro a m
  have e := (List.mem_replicate.mp m).2
  subst a
  exact ⟨g,fun _ h => h,rfl⟩

end Koto.Telltale
