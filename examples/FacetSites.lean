import FacetColor

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {U T : Type} {I : U → Type}

abbrev Inputs (U T : Type) := U → {x : Bag T // Batch x}

def change [DecidableEq U] (a : Inputs U T) (i : U) (x : Bag T) : U → Bag T :=
  fun j => if j = i then x else (a j).val

def localView [DecidableEq U] (v : (U → Bag T) → V) (i : U) (x : Bag T) :=
  fun a : Inputs U T => v (change a i x)

def Joint (send : (i : U) → Bag T → Bag (I i)) (v : (U → Bag T) → V) :=
  ∃ receiver : ((i : U) → Bag (I i)) → V, ∀ a : Inputs U T,
    receiver (fun i => send i (a i).val) = v (fun i => (a i).val)

variable [DecidableEq U] {send : (i : U) → Bag T → Bag (I i)} {v : (U → Bag T) → V}

def replace (a : Inputs U T) (i : U) (x : {x : Bag T // Batch x}) : Inputs U T :=
  fun j => if j = i then x else a j

theorem replacing (a : Inputs U T) (i : U) (x : {x : Bag T // Batch x}) :
    (fun j => (replace a i x j).val) = change a i x.val := by
  funext j
  by_cases h : j = i <;> simp [change,replace,h]

theorem hybrid (r : ∀ i, Reads (send i) (localView v i))
    (xs : List U) (a b : Inputs U T)
    (eq : ∀ i, send i (a i).val = send i (b i).val)
    (fixed : ∀ i, i ∉ xs → a i = b i) :
    v (fun i => (a i).val) = v (fun i => (b i).val) := by
  induction xs generalizing a with
  | nil =>
    have h : a = b := funext fun i => fixed i (by simp)
    rw [h]
  | cons i xs ih =>
    let c := replace a i (b i)
    have e : v (fun j => (a j).val) = v (fun j => (c j).val) := by
      obtain ⟨f,h⟩ := r i
      have q := congrFun ((h _ (a i).property).symm.trans
        ((congrArg f (eq i)).trans (h _ (b i).property))) a
      have p : change a i (a i).val = fun j => (a j).val := by
        funext j
        by_cases k : j = i <;> simp [change,k]
      rw [show (fun j => (c j).val) = _ from replacing a i (b i),← p]
      exact q
    refine e.trans (ih c ?_ ?_)
    · intro j
      by_cases p : j = i <;> simp [c,replace,p,eq]
    intro j n
    by_cases p : j = i
    · simp [c,replace,p]
    simp [c,replace,p,fixed j (by simp [p,n])]

theorem locality (sites : Cover U) :
    Joint send v ↔ ∀ i, Reads (send i) (localView v i) := by
  classical
  constructor
  · rintro ⟨f,h⟩ i
    refine ⟨fun p a => f (fun j => if h : j = i then h.symm ▸ p else send j (a j).val),fun x k => ?_⟩
    funext a
    have e := h (replace a i ⟨x,k⟩)
    rw [replacing] at e
    refine Eq.trans (congrArg f ?_) e
    funext j
    by_cases p : j = i
    · subst j; simp [replace]
    simp [p,replace]
  intro r
  let tag := fun a : Inputs U T => fun i => send i (a i).val
  let possible := fun t => ∃ a, tag a = t
  let back := fun t => if h : possible t then Classical.choose h else fun _ => ⟨empty,.nil⟩
  refine ⟨fun t => v (fun i => (back t i).val), fun a => ?_⟩
  have k : possible (tag a) := ⟨a,rfl⟩
  have e : tag (back (tag a)) = tag a := by
    simp only [back,dite_eq_left k]
    exact Classical.choose_spec k
  exact hybrid r sites.items (back (tag a)) a (fun i => congrFun e i)
    (fun i n => (n (sites.full i)).elim)

end Koto.Facet
