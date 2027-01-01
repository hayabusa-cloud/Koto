import AtlasScope
import AtlasSearch

/-! Lower local stacks to rows and materialize constant addresses. -/
namespace Koto.Atlas
namespace Rule
variable {I X A W : Type} (p : I → Rule X A)

/-- The list of admissible histories is a compiler input. It may repeat
histories and omit unreachable ones. The proof obligation is exact coverage. -/
structure Listing where
  states : List ((i : I) × (p i).State)
  covers : ∀ i h, (⟨i,h⟩ ∈ states) ↔ (p i).allowed h

def lower (l : Listing p) (past : List (W × X)) : Source (Port p) X A W where
  live := past
  rows := l.states.map fun ⟨i,h⟩ =>
    (⟨i,(p i).scope.look h⟩,(p i).key h,(p i).reply h)

theorem rows (l : Listing p) (past : List (W × X)) :
    (lower p l past).law = collect (project p) := by
  funext j x a
  apply propext
  constructor
  · intro r
    obtain ⟨⟨i,h⟩,m,eq⟩ := List.mem_map.mp r
    cases eq
    exact ⟨h,⟨(l.covers _ _).mp m,rfl⟩,rfl,rfl⟩
  · cases j with
    | mk i v =>
      change (∃ h : (p i).State, ((p i).allowed h ∧ (p i).scope.look h = v) ∧
        (p i).key h = x ∧ (p i).reply h = a) → _
      rintro ⟨h,⟨u,rfl⟩,rfl,rfl⟩
      exact List.mem_map.mpr ⟨⟨i,h⟩,(l.covers i h).mpr u,rfl⟩

/-- An executable decision procedure for the joint obligation on local stacks. -/
theorem decision [DecidableEq (Port p)] [DecidableEq X] [DecidableEq W] [DecidableEq A]
    (l : Listing p) (past : List (W × X)) (words : List W) (w₀ : W) (a₀ : A)
    (all : ∀ w, w ∈ words) :
    ((lower p l past).solve words w₀ a₀).isSome = true ↔
    ∃ e : X → W, ∀ w, accepts p (fun x => (w,x) ∈ past ∨ e x = w) := by
  letI : Nonempty A := ⟨a₀⟩
  rw [Source.complete _ _ _ _ all,rows,derive]
  rfl

end Rule

/-- Each port binds its own row at installation. -/
structure Image (I A : Type) (n k : Nat) where
  writer : Vector (Fin k) n
  reader : I → Vector A k

namespace Image
variable {I A : Type} {n k : Nat}

def freeze (c : Code I (Fin n) A (Fin k)) : Image I A n k :=
  ⟨Vector.ofFn c.emit,fun i => Vector.ofFn (c.read i)⟩

def code (v : Image I A n k) : Code I (Fin n) A (Fin k) :=
  ⟨fun x => v.writer[x.val],fun i w => (v.reader i)[w.val]⟩

theorem exact_code (c : Code I (Fin n) A (Fin k)) : (freeze c).code = c := by
  cases c
  simp [code,freeze]

variable [DecidableEq I] [DecidableEq A] (s : Source I (Fin n) A (Fin k))

def build (words : List (Fin k)) (w₀ : Fin k) (a₀ : A) :=
  (s.solve words w₀ a₀).map freeze

theorem certified {words : List (Fin k)} {w₀ : Fin k} {a₀ : A} {v : Image I A n k}
    (h : build s words w₀ a₀ = some v) : s.Correct v.code := by
  obtain ⟨c,m,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [exact_code]
  exact s.sound m

end Image
end Koto.Atlas
