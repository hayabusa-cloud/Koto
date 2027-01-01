import SkiffSolve

namespace Koto.Skiff
open Braid
variable {E K P : Type} [BEq E] [LawfulBEq E]
variable (ce : Cover E) (ck : Cover K) (d : Law E K)

def prior (x y : E) := reaches ce ck d x y && !reaches ce ck d y x

theorem priorSpec (x y : E) : prior ce ck d x y = true ↔ strict (close (need d)) x y := by
  unfold prior strict
  rw [← paths ce ck d,← paths ce ck d]
  simp

def sufficient (x : E) (r : E → Bool) :=
  ce.items.all fun z => !(prior ce ck d x z) ||
    ce.items.any fun y => r y && prior ce ck d x y && reaches ce ck d y z

theorem sufficientSpec (x : E) (r : E → Bool) :
    sufficient ce ck d x r = true ↔ Enough (close (need d)) x (fun y => r y = true) := by
  simp only [sufficient,List.all_eq_true,ce.full,forall_const,Bool.or_eq_true,List.any_eq_true,
    true_and,Bool.and_eq_true,paths,priorSpec,and_assoc,Enough]
  apply forall_congr'
  intro z
  rw [← priorSpec ce ck d]
  cases prior ce ck d x z <;> simp

def chooseReads (x : E) (choices : Cover P) (readout : P → E → Bool) (fee : P → Nat) :=
  Facet.pick choices (fun i => sufficient ce ck d x (readout i)) fee

theorem cheapest (x : E) (C : Permit E) (t : Live (close (need d)) C x)
    (choices : Cover P) (readout : P → E → Bool) (fee : P → Nat) :
    Facet.Optimal (fun i => Detect (close (need d)) C x (fun y => readout i y = true))
      fee (chooseReads ce ck d x choices readout fee) :=
  Facet.optimal choices fee (fun _ => (sufficientSpec ce ck d x _).trans (notices t _).symm)

def flags (x : E) (readout : E → Bool) :=
  ce.items.filter fun y => readout y && prior ce ck d x y

/-- Strict evaluation, one flag access per listed address. -/
def test (state : E → Bool) : List E → Bool × Nat
  | [] => (true,0)
  | i::l => let t := test state l
            (state i && t.1, t.2 + 1)

omit [BEq E] [LawfulBEq E] in
theorem scan (s : E → Bool) (l : List E) :
    (test s l).2 = l.length ∧ ((test s l).1 = true ↔ ∀ i ∈ l, s i = true) := by
  induction l with
  | nil => simp [test]
  | cons i l ih => simp [test,ih.1,ih.2]

theorem runGuard (x : E) (r s : E → Bool)
    (ok : sufficient ce ck d x r = true)
    (closed : Cut (close (need d)) (fun y => s y = true)) :
    let l := flags ce ck d x r
    (test s l).2 = l.length ∧
    ((test s l).1 = true ↔ Ready (close (need d)) x (fun y => s y = true)) := by
  refine ⟨(scan _ _).1,?_⟩
  rw [(scan _ _).2,← guard _ ((sufficientSpec _ _ _ _ _).mp ok) closed]
  simp only [flags,List.mem_filter,ce.full,true_and,Bool.and_eq_true,priorSpec,Sub,Meet]
  exact forall_congr' fun _ => ⟨fun f h => f h.symm,fun f h => f h.symm⟩

end Koto.Skiff
