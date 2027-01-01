import CairnPath

/-! Contraction computes a retraction onto the legal one-bit senders.
The seed is arbitrary. Valid prior encoders are fixed points. -/
namespace Koto.Cairn

structure Edge (X : Type) where
  a : X
  b : X
  diff : Bool

variable {X : Type}

def satisfies (f : X → Bool) (e : Edge X) := f e.b = (f e.a ^^ e.diff)
def solution (es : List (Edge X)) (f : X → Bool) := ∀ e ∈ es, satisfies f e

def relation (es : List (Edge X)) : Theory X :=
  fun x y d => Edge.mk x y d ∈ es

theorem meaning (es : List (Edge X)) (f : X → Bool) :
    solution es f ↔ obey (relation es) f :=
  ⟨fun h x y d m => h ⟨x,y,d⟩ m,fun h e m => h e.a e.b e.diff m⟩

variable [DecidableEq X]

namespace Edge

def name (r : Edge X) (x : X) := if x = r.b then r.a else x
def sign (r : Edge X) (x : X) := if x = r.b then r.diff else false
def lift (r : Edge X) (f : X → Bool) := fun x => f (r.name x) ^^ r.sign x
def lower (r e : Edge X) : Edge X :=
  ⟨r.name e.a,r.name e.b,(r.sign e.a ^^ r.sign e.b) ^^ e.diff⟩

theorem pull (r e : Edge X) (f : X → Bool) :
    satisfies (r.lift f) e ↔ satisfies f (r.lower e) := by
  simp only [satisfies,lift,lower]
  cases r.sign e.a <;> cases r.sign e.b <;> cases e.diff <;>
    cases f (r.name e.a) <;> cases f (r.name e.b) <;> decide

theorem consistent (r : Edge X) (f : X → Bool) (h : ¬(r.a = r.b ∧ r.diff = true)) :
    satisfies (r.lift f) r := by
  by_cases a : r.a = r.b
  · have b : r.diff = false := Bool.eq_false_iff.mpr (fun d => h ⟨a,d⟩)
    simp [satisfies,a,b]
  simp [satisfies,lift,name,sign,a]

theorem stable {r : Edge X} {f : X → Bool} (h : satisfies f r) : r.lift f = f := by
  funext x
  by_cases a : x = r.b
  · subst x
    simpa [lift,name,sign] using h.symm
  simp [lift,name,sign,a]

end Edge

def contract (seed : X → Bool) : (es : List (Edge X)) → Option (X → Bool)
  | [] => some seed
  | r :: es =>
    if r.a = r.b ∧ r.diff = true then none
    else (contract seed (es.map r.lower)).map r.lift
termination_by es => es.length

theorem exactImage (seed : X → Bool) (es : List (Edge X)) :
    match contract seed es with
    | none => ∀ f, ¬ solution es f
    | some f => solution es f ∧ (solution es seed → f = seed) := by
  cases es with
  | nil => simp [contract,solution]
  | cons r es =>
    have up (f : X → Bool) (h : solution (r::es) f) : solution (es.map r.lower) f := by
      intro e m
      obtain ⟨e,b,rfl⟩ := List.mem_map.mp m
      apply (r.pull e f).mp
      rw [Edge.stable (h _ List.mem_cons_self)]
      exact h _ (.tail _ b)
    rw [contract]
    by_cases bad : r.a = r.b ∧ r.diff = true
    · rw [ite_eq_left bad]
      intro f h
      have b := h r List.mem_cons_self
      simp [satisfies,bad.1,bad.2] at b
    · have good := bad
      rw [ite_eq_right good]
      have ih := exactImage seed (es.map r.lower)
      cases he : contract seed (es.map r.lower) with
      | none =>
        rw [he] at ih
        exact fun f h => ih f (up f h)
      | some f =>
        rw [he] at ih
        refine ⟨?_,fun h => ?_⟩
        · intro e m
          rcases List.mem_cons.mp m with rfl|a
          · exact Edge.consistent _ _ good
          exact (r.pull e f).mpr (ih.1 _ (List.mem_map.mpr ⟨e,a,rfl⟩))
        · change r.lift f = seed
          rw [ih.2 (up seed h)]
          exact Edge.stable (h r List.mem_cons_self)
termination_by es.length
decreasing_by simp

theorem succeeds (seed : X → Bool) (es : List (Edge X)) :
    (contract seed es).isSome = true ↔ Clean (relation es) := by
  have h := exactImage seed es
  cases e : contract seed es with
  | none =>
    rw [e] at h
    refine ⟨by simp,fun ok => ?_⟩
    obtain ⟨f,g⟩ := sectionOf _ ok
    exact (h f ((meaning es f).mpr g)).elim
  | some f =>
    rw [e] at h
    exact ⟨fun _ => clean ((meaning es f).mp h.1),fun _ => rfl⟩

end Koto.Cairn
