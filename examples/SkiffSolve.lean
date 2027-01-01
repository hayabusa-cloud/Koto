import SkiffBuffer
import FacetPlan

namespace Koto.Skiff
open Braid
variable {E K S P : Type}

def solo (S : Type) : Permit S where
  ok u := ∀ i j, u i → u j → i = j
  less h g := fun _ _ x y => g _ _ (h _ x) (h _ y)
  idle := fun _ _ => False.elim

def feasible (d : Law E K) (loc : E → S) :=
  Install (Serves d) (atSites (solo S) loc) (fun _ => True)

variable (ce : Cover E) (ck : Cover K) (d : Law E K) (loc : E → S)

include ce in
theorem completeRollout : feasible d loc ↔ Stable d ∧
    ∀ i j, Together (close (need d)) i j → loc i = loc j := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := h.valid
    have g := ends d x y
    unfold feasible at h
    rw [mixed g,install] at h
    refine ⟨g,?_⟩
    exact fun i j t => h.authorized i trivial (loc i) (loc j)
      ⟨i,⟨.stay _,.stay _⟩,rfl⟩ ⟨j,t,rfl⟩
  rintro ⟨g,f⟩
  unfold feasible
  rw [mixed g,install,realizable]
  refine ⟨(regular _).full,⟨ce.items,fun _ _ => ce.full _⟩,?_⟩
  rintro i _ _ _ ⟨j,t,rfl⟩ ⟨k,u,rfl⟩
  exact (f i j t).symm.trans (f i k u)

def valid := ce.items.all fun i => ce.items.all fun j => ck.items.all fun k =>
  d i j false false k && d i j false true k && d i j true true k

theorem stableCheck : valid ce ck d = true ↔ Stable d := by
  simp only [valid,List.all_eq_true,ce.full,ck.full,forall_const,Bool.and_eq_true,
    Stable,and_assoc]

def conflict (x y : E) := ck.items.any fun k => !(d x y true false k)

theorem conflictCheck (x y : E) : conflict ck d x y = true ↔ need d x y := by
  simp [conflict,need,List.any_eq_true,ck.full]

def successors (x : E) := ce.items.filter (conflict ck d x)

theorem neighboring (x y : E) :
    y ∈ successors ce ck d x ↔ need d x y := by
  simp only [successors,List.mem_filter,ce.full,true_and,conflictCheck]

variable [BEq E] [LawfulBEq E]

def reaches (x y : E) := (search ce (successors ce ck d) x).contains y

theorem paths (x y : E) :
    reaches ce ck d x y = true ↔ close (need d) x y := by
  rw [reaches,List.contains_iff_mem,searched]
  constructor
  · intro r
    induction r with
    | start => exact .stay _
    | more _ w ih => exact Way.join ih (edge ((neighboring ce ck d _ _).mp w))
  intro r
  suffices aux : ∀ {i j}, Way (need d) i j → Arrives (successors ce ck d) x i →
      Arrives (successors ce ck d) x j from aux r .start
  intro i j t
  induction t with
  | stay => exact id
  | next a _ ih => exact fun g => ih (.more g ((neighboring ce ck d _ _).mpr a))

variable [DecidableEq S]

def accepts := valid ce ck d && ce.items.all fun i => ce.items.all fun j =>
  !(reaches ce ck d i j && reaches ce ck d j i) || decide (loc i = loc j)

theorem decision : accepts ce ck d loc = true ↔ feasible d loc := by
  rw [completeRollout ce d loc]
  simp only [accepts,Bool.and_eq_true,stableCheck,List.all_eq_true,ce.full,forall_const]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  simp only [Together,← paths ce ck d]
  cases reaches ce ck d i j <;> cases reaches ce ck d j i <;> simp

def solve (choices : Cover P) (laws : P → Law E K) (place : P → E → S) (fee : P → Nat) :=
  Facet.pick choices (fun q => accepts ce ck (laws q) (place q)) fee

theorem optimize (choices : Cover P) (laws : P → Law E K) (place : P → E → S) (fee : P → Nat) :
    Facet.Optimal (fun q => feasible (laws q) (place q)) fee (solve ce ck choices laws place fee) :=
  Facet.optimal choices fee (fun _ => decision ce ck _ _)

end Koto.Skiff
