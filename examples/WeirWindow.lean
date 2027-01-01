import RippleExec

/-! Storage over every contiguous window, including a window starting
at a receiver's current read count. Names outside it are irrelevant. -/
namespace Koto.WeirWindow
open RippleBank RippleClock RippleWidth

abbrev Code := Nat → Nat

def Region (k n : Nat) (r : Nat) := k ≤ r ∧ r < n

def Valid (lo : Code) (k n : Nat) (a : Code) :=
  ∀ i j, k ≤ i → i < j → j < n → lo j ≤ i → a i ≠ a j

def Fits (a : Code) (k n q : Nat) :=
  ∃ xs : List Nat, xs.length ≤ q ∧ ∀ i, Region k n i → a i ∈ xs

def Inside (a : Code) (k n q : Nat) :=
  ∀ i, Region k n i → a i < q

theorem fits {a : Code} {k n q} (h : Inside a k n q) : Fits a k n q :=
  ⟨List.range q,by simp,fun i m => List.mem_range.mpr (h _ m)⟩

variable (lo : Code)

def palette (n k : Nat) := (List.range n).filter fun i => decide (k < stamp lo n i)

theorem used (n k i : Nat) (h : Region k n i) : pick lo i ∈ palette lo n k := by
  have high := past lo h.2
  have small := (chosen lo i).1
  unfold Region at h
  simp only [palette,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

theorem necessary (valid : ∀ i, lo i ≤ i) {k n q a}
    (safe : Valid lo k n a) (limit : Fits a k n q) : tail lo n k ≤ q := by
  obtain ⟨u,le,peak,_⟩ := witness lo valid n k
  obtain ⟨xs,b,cover⟩ := limit
  let ys := (List.range n).filter fun i => decide (lo i ≤ u ∧ u ≤ i)
  have mem (i) : i ∈ ys ↔ i < n ∧ lo i ≤ u ∧ u ≤ i := by simp [ys]
  have unique : (ys.map a).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ List.pairwise_lt_range)
    intro i j s t lt
    have x := (mem i).mp s
    have y := (mem j).mp t
    exact safe i j (by omega) lt y.1 (by omega)
  have sub : ys.map a ⊆ xs := by
    intro x h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    have hi := (mem i).mp m
    exact cover i ⟨by omega,hi.1⟩
  have sz := unique.length_le_of_subset sub
  rw [List.length_map] at sz
  exact Nat.le_trans peak (Nat.le_trans sz b)

theorem every (k n : Nat) :
    Valid lo k n (pick lo) ∧ Fits (pick lo) k n (tail lo n k) :=
  ⟨fun i j _ => separates lo n i j, palette lo n k, Nat.le_refl _, used lo n k⟩

theorem index {xs : List Nat} {i j : Nat} (a : i ∈ xs) (b : j ∈ xs)
    (eq : xs.idxOf i = xs.idxOf j) : i = j := by
  have v : xs[xs.idxOf i]? = some i := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem a),List.getElem_idxOf]
  rw [eq,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem b),List.getElem_idxOf] at v
  exact (Option.some.inj v).symm

/-- Number the cells actually used after k, dropping any holes left
by the earlier waves. Further renamings are applied only at binding. -/
def dense (k n : Nat) (i : Nat) := (palette lo n k).idxOf (pick lo i)

theorem compact (k n : Nat) :
    Valid lo k n (dense lo k n) ∧ Inside (dense lo k n) k n (tail lo n k) := by
  refine ⟨?_,fun i m => List.idxOf_lt_length_of_mem (used lo n k i m)⟩
  intro i j l lt m b h
  exact separates _ n i j lt m b (index (used lo n k i ⟨l,by omega⟩)
    (used lo n k j ⟨by omega,m⟩) h)

/-- A change of names preserves the simultaneous upper bounds. -/
theorem renamed (f : Code) (k n : Nat) :
    Fits (f ∘ pick lo) k n (tail lo n k) := by
  refine ⟨(palette lo n k).map f,?_,fun i h => List.mem_map.mpr ⟨_,used lo n k i h,rfl⟩⟩
  rw [List.length_map]
  exact Nat.le_refl _

def AllWindows (k n : Nat) (a : Code) :=
  ∀ i j, k ≤ i → j ≤ n → Fits a i j (tail lo j i)

end Koto.WeirWindow
