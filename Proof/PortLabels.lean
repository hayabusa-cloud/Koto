import Proof.PortInterleaving

/-! Synthesize a minimum report for a finite population of histories.
    Depths depend only on the local word and inputs. Reuse them with
    different loan inventories, workers and completion assumptions. -/
namespace Koto.Port.Cut.Handoff

variable {X R : Type}

private def pair (s : CutData X) (x y : X) : CutData Bool :=
  ⟨s.base, fun right => s.history (if right then y else x)⟩

def depth (s : CutData X) (x y : X) :=
  firstGap (pair s x y) (fun _ => ()) [false,true]

def compatible (l : Lifetime.Loans) (b : Cursor) (ops : List Op)
    (done : List Lifetime.Key) : Option Nat → Bool
  | none => true
  | some k => !(required l b ops k).all (done.contains ·)

private def view (s : CutData X) (l : Lifetime.Loans) (b : Cursor)
    (done : List Lifetime.Key) (x : X) :=
  answer l (rebind (localAt s x) (afterCompletions b done))

private theorem compatible_iff (s : CutData X) (x y : X) (l b done) :
    compatible l b s.base.rest done (depth s x y) ↔ view s l b done x = view s l b done y := by
  have iffPair : Sufficient (pair s x y) (fun _ => ()) l (afterCompletions b done) ↔
      view s l b done x = view s l b done y := by
    constructor
    · exact fun ok => funext (ok false true rfl)
    · intro eq i j _ vs
      cases i <;> cases j
      · rfl
      · exact congrFun eq vs
      · exact congrFun eq.symm vs
      · rfl
  have h := exposes_iff (pair s x y) (fun _ => ()) (xs := [false,true])
    (by intro i; cases i <;> simp) l b done
  rw [iffPair] at h
  unfold depth
  unfold exposes at h
  cases k : firstGap (pair s x y) (fun _ => ()) [false,true] <;>
    simp [k, compatible, List.subset_def] at h ⊢ <;> grind [pair]

def row (s : CutData X) (xs : List X) (l b done) (x : X) :=
  xs.map fun y => compatible l b s.base.rest done (depth s x y)

private theorem row_iff (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) (x y) :
    row s xs l b done x = row s xs l b done y ↔ view s l b done x = view s l b done y := by
  rw [row, row, List.map_inj_left]
  constructor
  · intro h
    apply (compatible_iff ..).mp
    rw [h y (all y)]
    exact (compatible_iff ..).mpr rfl
  · intro h z _
    rw [Bool.eq_iff_iff, compatible_iff, compatible_iff, h]

def table (s : CutData X) (xs : List X) (l b done) :=
  (xs.map (row s xs l b done)).eraseDups

private theorem listed (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) (x) :
    row s xs l b done x ∈ table s xs l b done :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem (all x))

/-- Only the index travels to the worker. -/
def label (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) (x : X) :
    Fin (table s xs l b done).length :=
  ⟨_,List.idxOf_lt_length_of_mem (listed s all l b done x)⟩

/-- Compute one depth per ordered pair, independent of completion order. -/
def depths (s : CutData X) (xs : List X) := xs.map fun x => xs.map (depth s x)

def classify (matrix : List (List (Option Nat))) (ops : List Op) (l b done) :=
  let rows := matrix.map fun ds => ds.map (compatible l b ops done)
  let classes := rows.eraseDups
  rows.map fun r => classes.idxOf r

theorem classify_eq (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) :
    classify (depths s xs) s.base.rest l b done =
      xs.map (fun x => (label s all l b done x).val) := by
  simp [classify,depths,List.map_map,Function.comp_def,label,row,table]
  intro _ _
  rfl

private theorem label_iff (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) (x y) :
    label s all l b done x = label s all l b done y ↔ row s xs l b done x = row s xs l b done y := by
  constructor
  · intro eq
    have get (u) : (table s xs l b done)[label s all l b done u] = row s xs l b done u :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem (listed s all l b done u))
    exact (get x).symm.trans ((congrArg (fun i : Fin (table s xs l b done).length =>
      (table s xs l b done)[i]) eq).trans (get y))
  · intro eq
    apply Fin.ext
    simp [label, eq]

/-- A report answers all interleavings exactly when it determines the
    generated label. In particular, the label itself is sufficient. -/
theorem least (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) (f : X → R) :
    Robust s f l b done ↔
      ∀ x y, f x = f y → label s all l b done x = label s all l b done y := by
  rw [robust_iff]
  simp only [label_iff, row_iff s all, view, funext_iff, Sufficient]

theorem distinguished (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) (x y) :
    label s all l b done x ≠ label s all l b done y ↔
      ∃ k, depth s x y = some k ∧ required l b s.base.rest k ⊆ done := by
  rw [ne_eq,label_iff,row_iff s all,← compatible_iff]
  cases depth s x y <;> simp [compatible,List.subset_def]

theorem distinct {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons x rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun y => !(y == x)) rest
  simp only [List.length_cons]
  omega

theorem optimal (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs) (l b done) :
    Robust s (label s all l b done) l b done ∧
    ∀ n (f : X → Fin n), Robust s f l b done → (table s xs l b done).length ≤ n := by
  refine ⟨(least s all l b done _).mpr (fun _ _ h => h),?_⟩
  intro n f ok
  let read := fun i => ((xs.find? fun x => decide (f x = i)).map (row s xs l b done)).getD []
  have covered : table s xs l b done ⊆ (List.finRange n).map read := by
    intro a mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    refine List.mem_map.mpr ⟨f x,List.mem_finRange _,?_⟩
    unfold read
    cases h : xs.find? fun y => decide (f y = f x) with
    | none => exact False.elim ((List.find?_eq_none.mp h x (all x)) (by simp))
    | some y =>
      have found := List.find?_some h
      exact (label_iff s all l b done y x).mp
        ((least s all l b done f).mp ok y x (of_decide_eq_true found))
  simpa [table] using (distinct (xs.map (row s xs l b done))).length_le_of_subset covered

end Koto.Port.Cut.Handoff
