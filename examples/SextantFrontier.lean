import SextantTrade
import SextantImage
import FacetSynthesis

namespace Koto.Sextant
open Braid Facet

variable {X Q V : Type} {r s n : Nat}

/-- Enumerate decision trees, independently of any particular layout,
available capacities or deployment offers. -/
def trees (q : Cover Q) (v : Cover V) : (n : Nat) → Cover (Tree Q V r n)
  | 0 => ⟨v.items.map Tree.stop,by
      intro p
      cases p with | stop x => exact List.mem_map.mpr ⟨x,v.full x,rfl⟩⟩
  | n+1 =>
    let all := cross q (assignments (trees q v n) r)
    ⟨all.items.map (fun z => Tree.ask z.1 z.2),by
      intro p
      cases p with | ask a f => exact List.mem_map.mpr ⟨(a,f),all.full _,rfl⟩⟩

namespace Law
variable [DecidableEq V]

def checks (d : Law X Q V r) : {n : Nat} → List X → Tree Q V r n → Bool
  | _, xs, .stop v => xs.all fun x => decide (v = d.due x)
  | _, xs, .ask q k => (List.finRange r).all fun j => checks d (d.branch xs q j) (k j)

theorem checksIff (d : Law X Q V r) (xs : List X) (p : Tree Q V r n) :
    d.checks xs p = true ↔ d.Meets xs p := by
  induction p generalizing xs with
  | stop => simp only [checks,List.all_eq_true,decide_eq_true_eq,leaf]
  | ask _ _ ih => simp only [checks,List.all_eq_true,List.mem_finRange,forall_const,ih,round]

end Law

namespace Image
variable [NeZero r] [DecidableEq Q] [DecidableEq V]
  (d : Law X Q V r) (v : Cover V) (input : Fin s → List X)

/-- A cofinal list of implementations for partial observations.
Duplicates and dominated candidates are harmless. -/
def basis (n : Nat) :=
  let ps := assignments (trees (r:=r) d.queries v n) s
  (ps.items.filter fun p =>
    (List.finRange s).all fun x => d.checks (input x) (p x)).map build

theorem basisValid {a : Image Q V r s n} (h : a ∈ basis d v input n) : Valid d input a := by
  obtain ⟨p,e,rfl⟩ := List.mem_map.mp h
  intro x y m t l
  have h := (d.checksIff _ _).mp (List.all_eq_true.mp (List.mem_filter.mp e).2 x (List.mem_finRange x))
  exact (congrFun (correct p x) t).trans (h y m t l)

theorem cofinal {b : Image Q V r s n} (h : Valid d input b) :
    ∃ a ∈ basis d v input n, Table.AtMost a.costs b.costs := by
  refine ⟨build b.program,?_,minimal b.program b (fun _ => rfl)⟩
  refine List.mem_map.mpr ⟨b.program,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · exact (assignments (trees d.queries v n) s).full _
  exact List.all_eq_true.mpr (fun i _ => (d.checksIff _ _).mpr (h i))

/-- Exact for any downward-closed host constraint, including joint
budgets that trade one boundary against another. No richness premise. -/
theorem frontier (n : Nat) (ok : List Nat → Bool)
    (down : ∀ {xs ys}, Table.AtMost xs ys → ok ys = true → ok xs = true) :
    ((basis d v input n).find? fun a => ok a.costs).isSome = true ↔
      ∃ b : Image Q V r s n, Valid d input b ∧ ok b.costs = true := by
  cases e : (basis d v input n).find? (fun a => ok a.costs) with
  | none =>
    refine ⟨fun k => by contradiction,?_⟩
    rintro ⟨b,l,k⟩
    obtain ⟨a,h,m⟩ := cofinal d v input l
    exact False.elim ((List.find?_eq_none.mp e a h) (down m k))
  | some a =>
    exact ⟨fun _ => ⟨a,basisValid d v input (List.mem_of_find?_eq_some e),List.find?_some (p:=fun a : Image Q V r s n => ok a.costs) e⟩,
      fun _ => rfl⟩

end Image
end Koto.Sextant
