import PennonWidth
import FacetPlan
import BraidTable

namespace Koto.Pennon
open Braid Skiff
variable {E K W : Type} [DecidableEq E]

abbrev Matrix (E K W : Type) := E → K → W → E → Bool → Bool
def meaning (d : Matrix E K W) : Law E K W := fun i k w j b => d i k w j b = true
def listSet (u : List E) : Mark E := fun i => i ∈ u

variable (ce : Cover E) (ck : Cover K) (cw : Cover W) (d : Matrix E K W)

def check (i : E) (u : List E) (k : K) (w : W) :=
  ce.items.all fun j => d i k w j true && (decide (j ∈ i::u) || d i k w j false)

def select (i : E) (u : List E) (k : K) :=
  cw.items.find? (check ce d i u k)

def openAt (i : E) (u : List E) :=
  ck.items.all fun k => (select ce cw d i u k).isSome

theorem checked (i : E) (u : List E) (k : K) (w : W) :
    check ce d i u k w = true ↔ Good (meaning d) i (add i (listSet u)) k w := by
  simp only [check,List.all_eq_true,ce.full,forall_const,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,Good,meaning,add,listSet,List.mem_cons]
  apply forall_congr'; intro j
  exact and_congr_right fun _ =>
    ⟨fun x n => x.resolve_left n,fun f => Classical.or_iff_not_imp_left.mpr f⟩

theorem opened (i : E) (u : List E) :
    openAt ce ck cw d i u = true ↔ (direct (meaning d)).ready i (listSet u) := by
  simp only [openAt,select,List.all_eq_true,ck.full,forall_const,List.find?_isSome,
    cw.full,true_and,checked]
  rfl

theorem selected {i : E} {u : List E} {k : K} {w : W}
    (r : select ce cw d i u k = some w) :
    Good (meaning d) i (add i (listSet u)) k w :=
  (checked _ _ _ _ _ _).mp (List.find?_some r)

theorem later {i j : E} {u : List E} {k : K} {w : W} {b : Bool}
    (r : select ce cw d i u k = some w) (ack : add i (listSet u) j → b = true) :
    d i k w j b = true := by
  obtain ⟨new,old⟩ := selected ce cw d r j
  cases b with
  | true => exact new
  | false => exact old (fun m => Bool.false_ne_true (ack m))

/-- Materialize one page when the gate opens. The default is never used
on such a page. No row search or version test occurs on issue. -/
def page {n : Nat} (d : Matrix E (Fin n) W) (i : E) (u : List E) (fallback : W) :=
  Vector.ofFn fun k => (select ce cw d i u k).getD fallback

theorem issued {n : Nat} (d : Matrix E (Fin n) W) (ck : Cover (Fin n))
    (i : E) (u : List E) (fallback : W) (k : Fin n)
    (ok : openAt ce ck cw d i u = true) :
    ∃ w, read (page ce cw d i u fallback) k = (w,1) ∧ select ce cw d i u k = some w := by
  have t := List.all_eq_true.mp ok k (ck.full _)
  change (select ce cw d i u k).isSome = true at t
  cases e : select ce cw d i u k with
  | none => rw [e] at t; contradiction
  | some w =>
    refine ⟨w,?_,rfl⟩
    simp [Braid.read,page,Vector.get,Vector.ofFn]
    change (select ce cw d i u k).getD fallback = w
    rw [e]; rfl

end Koto.Pennon
