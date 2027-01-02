import Proof.SourceOpaque
import Proof.SourceInvocation

/-! A returning higher-order handle computation fixes the exact slot
    of its result before any input identities are supplied. Computing
    the slot alone never authorizes skipping the computation. -/
namespace Koto.SourceType
open Sequence (Kind)
open LexicalOwnership (Schema)
open RecursiveFunctions (Term Value SourceRun TargetRun erase)
open RecursiveFunctions.Usage (mark demand)
open RecursiveFunctions.Usage.Mode

def handle : Kind → Ty
  | .fd => .base (.resource .fd)
  | .buffer => .base (.resource .bufReg)

def handles (s : Schema) := s.map (fun p => handle p.2)

def predict (s : Schema) (e : Expr) :=
  (List.range s.length).find? (fun i => decide (demand e.raw (mark i) = .once))

variable {rows : Rows} {Ξ : Context} {δ : Facts} {s : Schema} {k : Kind}
  {e v : Expr} {i x : Nat}

theorem handles_opaque (s : Schema) : Opaque (handles s) := by
  intro i a look
  rw [handles,List.getElem?_map,Option.map_eq_some_iff] at look
  obtain ⟨⟨_,j⟩,_,rfl⟩ := look
  cases j <;> rfl

theorem owns_slot (hit : s[i]? = some (x,k)) : Owner rows Ξ (handles s) i := by
  refine ⟨handle k,linear,by simp [handles,List.getElem?_map,hit],?_,by decide⟩
  cases k <;> rfl

theorem take_slot (nd : (s.map Prod.fst).Nodup) (hit : s[i]? = some (x,k)) :
    SourceEntry.Take x k s (s.eraseIdx i) := by
  induction s generalizing i with
  | nil => simp at hit
  | cons a s ih =>
    obtain ⟨y,j⟩ := a
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact .here
    | succ i =>
      have ne : x ≠ y := by
        rintro rfl
        exact fresh (List.mem_map.mpr ⟨(x,k),List.mem_of_getElem? hit,rfl⟩)
      exact .there ne (ih nd hit)

private theorem canonical (d : Has rows Ξ δ Γ v t) (val : Val v) (eq : Γ = handles s)
    (target : Convert rows Ξ t (handle k)) :
    ∃ i x, s[i]? = some (x,k) ∧ v = .var i := by
  induction d with
  | var hit form =>
    rw [eq,handles,List.getElem?_map,Option.map_eq_some_iff] at hit
    obtain ⟨⟨x,j⟩,look,rfl⟩ := hit
    have same := target.expose form
    cases j <;> cases k <;> cases same <;> exact ⟨_,_,look,rfl⟩
  | unit =>
    have same := target.expose (kind := .value unrestricted) rfl
    cases k <;> cases same
  | lam arg _ body | recFun arg _ body =>
    have same := target.expose (arg.arr body.forms.choose_spec)
    cases k <;> cases same
  | app | inst => cases val
  | tabs _ all _ =>
    have same := target.expose all
    cases k <;> cases same
  | conv _ via ih => exact ih val eq (via.trans target)

/-- Every call prefix has the same slot prediction. This includes
    prefixes of a computation that never returns. -/
theorem predict_prefix (d : Checked rows Ξ δ (handles s) e t) (run : PathOf n e z) :
    predict s z = predict s e := by
  have same := (d.run run).2
  have agree : ∀ j ∈ List.range s.length, demand z.raw (mark j) = demand e.raw (mark j) := by
    intro j mem
    have lt := List.mem_range.mp mem
    have h : s[j]? = some (s[j].1,s[j].2) := List.getElem?_eq_getElem lt
    exact same j (owns_slot h)
  unfold predict
  generalize List.range s.length = l at *
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.find?_cons,List.find?_cons,agree i (.head _),ih fun j h => agree j (.tail _ h)]

private theorem predict_var (hit : s[i]? = some (x,k)) : predict s (.var i) = some i := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  unfold predict
  cases h : List.find? _ _ with
  | none => exact False.elim ((List.find?_eq_none.mp h i (List.mem_range.mpr lt)) (by simp [Expr.raw,demand,mark]))
  | some j =>
    have eq := List.find?_some h
    by_cases p : j = i
    · rw [p]
    · simp [Expr.raw,demand,mark,p] at eq

theorem origin (d : Checked rows Ξ δ (handles s) e (handle k)) (run : PathOf n e v)
    (val : Val v) : ∃ i x, s[i]? = some (x,k) ∧ v = .var i ∧ predict s e = some i ∧
      ∀ j, j < s.length → demand e.raw (mark j) = mark j i := by
  obtain ⟨result,same⟩ := d.run run
  obtain ⟨i,x,hit,rfl⟩ := canonical result.derivation val rfl .refl
  refine ⟨i,x,hit,rfl,(predict_prefix d run).symm.trans (predict_var hit),?_⟩
  intro j lt
  have look : s[j]? = some (s[j].1,s[j].2) := List.getElem?_eq_getElem lt
  exact (same j (owns_slot look)).symm

theorem erased_origin {v : Term} (d : Checked rows Ξ δ (handles s) e (handle k)) :
    TargetRun n (erase e.raw) v ∧ Value v ↔
      ∃ i x, PathOf n e (.var i) ∧ v = .var i ∧ s[i]? = some (x,k) ∧
        predict s e = some i := by
  rw [d.returns (handles_opaque _)]
  constructor
  · rintro ⟨z,steps,val,rfl⟩
    obtain ⟨i,x,hit,rfl,eq,_⟩ := origin d steps val
    exact ⟨i,x,steps,rfl,hit,eq⟩
  · rintro ⟨i,x,run,rfl,_⟩
    exact ⟨_,run,.var,rfl⟩

end Koto.SourceType
