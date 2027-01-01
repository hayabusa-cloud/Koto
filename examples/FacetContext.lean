import FacetMarket

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T W : Type} {u n : Nat} {a : Layout T n} {cw : Cover W}

def contextAt (a : Layout T n) (q : Fin u → Fin n) (i : Fin u) (x : T → Bool) :=
  fun j => if j = i then x else a.unpack (q j)

def contextBatch (ct : Cover T) (a : Layout T n) (q : Fin u → Fin n) : Inputs (Fin u) T :=
  fun j => ⟨concept a (q j),finiteBag ct _⟩

theorem contextEq (ct : Cover T) (a : Layout T n) (q : Fin u → Fin n)
    (i : Fin u) (x : T → Bool) :
    groups (contextAt a q i x) = change (contextBatch ct a q) i (meaning x) := by
  funext j
  by_cases p : j = i <;> simp [contextAt,change,p,contextBatch,concept,groups]

theorem allContexts (ct : Cover T) (a : Layout T n) (env : Inputs (Fin u) T) :
    ∃ q, contextBatch ct a q = env := by
  let q := fun j => Classical.choose (express a (env j).val)
  exact ⟨q,funext fun j => Subtype.ext (Classical.choose_spec (express a (env j).val))⟩

variable [BEq V] [LawfulBEq V]
  {eval : (Fin u → T → Bool) → W → V} {view : (Fin u → Bag T) → W → V}

def compareAt (a : Layout T n) (cw : Cover W)
    (eval : (Fin u → T → Bool) → W → V) (i : Fin u) : Probe T :=
  fun x y => (assignments (indices n) u).items.all fun q =>
    cw.items.all fun w =>
      eval (contextAt a q i x) w == eval (contextAt a q i y) w

/-- Compute the local test from a finite observation function.
The equality compares all other sites and all client questions. -/
theorem reflected (ct : Cover T) (e : ∀ x w, eval x w = view (groups x) w) (i : Fin u) :
    Exact (compareAt a cw eval i) (localView view i) := by
  intro x y
  simp only [compareAt,every,beq_iff_eq,e,contextEq ct]
  constructor
  · intro h
    funext env w
    obtain ⟨q,rfl⟩ := allContexts ct a env
    exact h q w
  exact fun h q w => congrFun (congrFun h (contextBatch ct a q)) w

end Koto.Facet
