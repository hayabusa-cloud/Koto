import Proof.Core

/-! A staged selection tree becomes a fixed list of cell copies. Each
copy reads and writes the same index. Source banks may include the
destination. There is no run-time interpretation of the tree. -/
namespace Koto.Canopy

inductive Tree (R M : Type) where
  | source (r : R)
  | branch (m : M) (a b : Tree R M)

variable {I V R M E : Type}

abbrev Bank (R I V : Type) := R → I → V

def choose (mask : M → I → Bool) (t : Tree R M) (i : I) : R :=
  match t with
  | .source r => r
  | .branch m a b => if mask m i then choose mask a i else choose mask b i

def eval (mask : M → I → Bool) (x : Bank R I V) (t : Tree R M) (i : I) : V :=
  match t with
  | .source r => x r i
  | .branch m a b => if mask m i then eval mask x a i else eval mask x b i

theorem resolve (mask : M → I → Bool) (x : Bank R I V) (t : Tree R M) (i : I) :
    eval mask x t i = x (choose mask t i) i := by
  induction t with
  | source => rfl
  | branch m a b ha hb => simp [eval,choose,ha,hb]; split <;> rfl

structure Copy (R I : Type) where
  src : R
  pos : I

def code (src : I → R) (xs : List I) := xs.map fun i => Copy.mk (src i) i

variable [DecidableEq I] [DecidableEq R]

def store (d : R) (x : Bank R I V) (a : Copy R I) : Bank R I V :=
  fun r i => if r = d ∧ i = a.pos then x a.src i else x r i

def exec (d : R) (x : Bank R I V) (ops : List (Copy R I)) := ops.foldl (store d) x

theorem frame (d : R) (x : Bank R I V) (ops : List (Copy R I)) (r : R)
    (ne : r ≠ d) (i : I) : exec d x ops r i = x r i := by
  induction ops generalizing x with
  | nil => rfl
  | cons a ops ih =>
    change exec d (store d x a) ops r i = _
    rw [ih]
    simp [store,ne]

theorem install (src : I → R) (d : R) (x : Bank R I V) (xs : List I) (i : I) :
    exec d x (code src xs) d i = if i ∈ xs then x (src i) i else x d i := by
  induction xs generalizing x with
  | nil => simp [code,exec]
  | cons j xs ih =>
    change exec d (store d x ⟨src j,j⟩) (code src xs) d i = _
    rw [ih]
    by_cases h : i = j
    · subst j
      by_cases same : src i = d <;> simp [store,same]
    · simp [store,h]

def needed (src : I → R) (d : R) (order : List I) := order.filter fun i => decide (src i ≠ d)

def compile (mask : M → I → Bool) (t : Tree R M) (d : R) (order : List I) :=
  code (choose mask t) (needed (choose mask t) d order)

theorem direct (mask : M → I → Bool) (t : Tree R M) (d : R) (order : List I)
    (all : ∀ i, i ∈ order) (x : Bank R I V) :
    let ops := compile mask t d order
    exec d x ops d = eval mask x t ∧
    (∀ r, r ≠ d → exec d x ops r = x r) ∧
    ops.length = (needed (choose mask t) d order).length := by
  refine ⟨?_,fun r h => funext (frame _ _ _ _ h),by simp [compile,code]⟩
  funext i
  unfold compile
  rw [install,resolve]
  by_cases same : choose mask t i = d <;> simp [needed,all,same]

/-- Even a data-dependent competitor with arbitrary computation and
scratch space must touch every changed cell on one common input. -/
def stress (d : R) : Bank R I Bool := fun r _ => decide (r ≠ d)

omit [DecidableEq I] in
theorem least (mask : M → I → Bool) (t : Tree R M) (d : R) (order : List I)
    (unique : order.Nodup) (touch : List I)
    (stable : ∀ i, i ∉ touch → eval mask (stress d) t i = stress d d i) :
    (compile mask t d order).length ≤ touch.length := by
  rw [compile,code,List.length_map]
  have nd : (needed (choose mask t) d order).Nodup := unique.filter _
  apply nd.length_le_of_subset
  intro i hi
  have ne := of_decide_eq_true (List.mem_filter.mp hi).2
  apply Classical.byContradiction
  intro miss
  have h := stable i miss
  simp [resolve,stress,ne] at h

variable [DecidableEq E]

/-- Only a current ticket for an unpaid index authorizes installation. -/
def accept (e : E) (debt : List I) : List (E × I) → List I
  | [] => []
  | (k,i)::xs =>
    if k = e ∧ i ∈ debt then i :: accept e (debt.erase i) xs else accept e debt xs

omit [DecidableEq R] in
theorem occurs (e : E) (debt : List I) (xs : List (E × I)) (i : I) :
    i ∈ accept e debt xs ↔ i ∈ debt ∧ (e,i) ∈ xs := by
  induction xs generalizing debt with
  | nil => simp [accept]
  | cons a xs ih =>
    obtain ⟨k,j⟩ := a
    rw [accept]
    split
    · rename_i ok
      rcases ok with ⟨rfl,hj⟩
      by_cases same : i = j
      · subst j; simp [hj]
      · simp [ih,List.mem_erase_of_ne same,same]
    · rename_i no
      simp only [ih,List.mem_cons,Prod.mk.injEq]
      grind

omit [DecidableEq R] in
theorem once (e : E) (debt : List I) (xs : List (E × I)) (unique : debt.Nodup) :
    (accept e debt xs).Nodup := by
  induction xs generalizing debt with
  | nil => simp [accept]
  | cons a xs ih =>
    obtain ⟨k,j⟩ := a
    rw [accept]
    split
    · exact List.nodup_cons.mpr ⟨fun h => unique.not_mem_erase ((occurs _ _ _ _).mp h).1,
        ih _ (unique.erase _)⟩
    · exact ih _ unique

def paid (e : E) (debt : List I) (xs : List (E × I)) := ∀ i ∈ debt, (e,i) ∈ xs

omit [DecidableEq R] in
theorem release (e : E) (debt : List I) (xs : List (E × I)) (unique : debt.Nodup) :
    paid e debt xs ↔ (accept e debt xs).length = debt.length := by
  have nd := once e debt xs unique
  have sub : accept e debt xs ⊆ debt := fun i hi => ((occurs _ _ _ _).mp hi).1
  constructor
  · intro all
    exact Nat.le_antisymm (nd.length_le_of_subset sub)
      (unique.length_le_of_subset fun i hi => (occurs _ _ _ _).mpr ⟨hi,all i hi⟩)
  · intro eq i hi
    apply Classical.byContradiction
    intro missing
    have fresh : i ∉ accept e debt xs := fun h => missing ((occurs _ _ _ _).mp h).2
    have too := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset
      (l₂:=debt) (List.cons_subset.mpr ⟨hi,sub⟩)
    simp only [List.length_cons,eq] at too
    omega

omit [DecidableEq R] [DecidableEq I] [DecidableEq E] in
theorem eventual (e : E) (debt : List I) (history : Nat → List (E × I))
    (mono : ∀ n m, n ≤ m → history n ⊆ history m)
    (fair : ∀ i ∈ debt, ∃ n, (e,i) ∈ history n) :
    ∃ n, ∀ m, n ≤ m → paid e debt (history m) := by
  induction debt with
  | nil => exact ⟨0,fun _ _ _ h => by simp at h⟩
  | cons a ds ih =>
    obtain ⟨n,h⟩ := fair a (by simp)
    obtain ⟨k,all⟩ := ih fun i hi => fair i (List.mem_cons_of_mem _ hi)
    refine ⟨max n k,fun m le i mem => ?_⟩
    rcases List.mem_cons.mp mem with eq | rest
    · subst i; exact mono n m (by omega) h
    · exact all m (by omega) i rest

theorem delivered (mask : M → I → Bool) (t : Tree R M) (d : R) (order : List I)
    (unique : order.Nodup) (all : ∀ i, i ∈ order) (x : Bank R I V) (e : E)
    (xs : List (E × I)) (done : paid e (needed (choose mask t) d order) xs) :
    let ops := code (choose mask t) (accept e (needed (choose mask t) d order) xs)
    exec d x ops d = eval mask x t ∧ ops.length = (compile mask t d order).length := by
  have nd : (needed (choose mask t) d order).Nodup := unique.filter _
  constructor
  · funext i
    rw [install,resolve]
    split
    · rfl
    · rename_i bad
      have self : choose mask t i = d := Classical.byContradiction fun ne => by
        have mem : i ∈ needed (choose mask t) d order := by simp [needed,all,ne]
        exact bad ((occurs _ _ _ _).mpr ⟨mem,done i mem⟩)
      rw [self]
  · simpa only [compile,code,List.length_map] using (release _ _ _ nd).mp done

end Koto.Canopy
