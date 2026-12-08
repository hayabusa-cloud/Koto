import Std

/-! Bounds on accepted retries of one pending operation across worker changes.
    A policy edge counts the retries it emits. A grant can have weight zero.
    The finite table is computed offline from the admitted host transitions. -/
namespace Koto.RetryPolicy

abbrev Policy (S : Type u) := S → Nat → S → Prop

inductive Path (moves : Policy S) : S → Nat → Nat → S → Prop where
  | stop : Path moves x 0 0 x
  | next : moves x charge y → Path moves y len cost z →
      Path moves x (len+1) (charge+cost) z

def Respects (moves : Policy S) (height : S → Nat) : Prop :=
  ∀ ⦃x c y⦄, moves x c y → c + height y ≤ height x

structure Exact (moves : Policy S) (height : S → Nat) : Prop where
  bound : ∀ ⦃x len cost y⦄, Path moves x len cost y → cost ≤ height x
  attainable : ∀ x, ∃ len y, Path moves x len (height x) y

theorem Path.budget (p : Path moves x len cost y) (h : Respects moves height) :
    cost + height y ≤ height x := by
  induction p with
  | stop => simp
  | next e _ ih => have := h e; omega

theorem Path.include (p : Path old x len cost y)
    (inc : ∀ ⦃s c t⦄, old s c t → revised s c t) : Path revised x len cost y := by
  induction p with
  | stop => exact .stop
  | next e _ ih => exact .next (inc e) ih

theorem Exact.respects (h : Exact moves height) : Respects moves height := by
  intro x c y edge
  obtain ⟨_,_,run⟩ := h.attainable y
  exact h.bound (.next edge run)

theorem Exact.least {moves : Policy S} (h : Exact moves height) (other : Respects moves rank) (x : S) :
    height x ≤ rank x := by
  obtain ⟨_,_,run⟩ := h.attainable x
  have := run.budget other
  omega

private theorem of_attained (localBound : Respects moves h)
    (reaches : ∀ x, ∃ len y, Path moves x len (h x) y) : Exact moves h :=
  ⟨fun {_ _ _ _} path => Nat.le_trans (Nat.le_add_right _ _) (path.budget localBound),reaches⟩

/-- Preserve the whole family of pointwise sharp promises after arbitrary
    interleavings of any of the proposed routes. The old paths remain available. -/
theorem additions_iff {old : Policy S} (base : Exact old h) (edits : ι → Policy S) :
    Exact (fun x c y => old x c y ∨ ∃ i, edits i x c y) h ↔ ∀ i, Respects (edits i) h := by
  constructor
  · exact fun revised i _ _ _ e => revised.respects (Or.inr ⟨i,e⟩)
  · intro each
    apply of_attained
    · rintro x c y (e | ⟨i,e⟩)
      · exact base.respects e
      · exact each i e
    · intro x
      obtain ⟨len,y,path⟩ := base.attainable x
      exact ⟨len,y,path.include (fun {_ _ _} e => Or.inl e)⟩

/-- A tight path witnesses each positive height. The distance only needs
    to decrease on its selected edges, including selected silent moves. -/
def Witness (moves : Policy S) (h distance : S → Nat) : Prop :=
  ∀ x, 0 < h x → ∃ c y, moves x c y ∧ c + h y = h x ∧ distance y < distance x

private theorem least_length {P : Nat → Prop} (some : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨n,p⟩ := some
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    by_cases before : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,good⟩ := before
      exact smaller k lt good
    · exact ⟨n,p,fun k good => Nat.le_of_not_gt (fun lt => before ⟨k,lt,good⟩)⟩

private theorem Path.first (p : Path moves x len cost z) (positive : 0 < cost) :
    ∃ y c l k, moves x c y ∧ Path moves y l k z ∧ cost = c+k ∧ len = l+1 := by
  cases p with
  | stop => contradiction
  | next edge tail => exact ⟨_,_,_,_,edge,tail,rfl,rfl⟩

theorem Exact.witness (exactHeight : Exact moves h) : ∃ d, Witness moves h d := by
  classical
  have shortest (x) := least_length (exactHeight.attainable x)
  let d (x) := (shortest x).choose
  refine ⟨d,?_⟩
  intro x positive
  obtain ⟨z,run⟩ := (shortest x).choose_spec.1
  obtain ⟨y,c,l,k,edge,rest,cost,len⟩ := run.first positive
  have bound := exactHeight.bound rest
  have localBound := exactHeight.respects edge
  have equal : k = h y := by omega
  have shorter : d y ≤ l := (shortest y).choose_spec.2 l ⟨z,equal ▸ rest⟩
  have distance : d x = l+1 := len
  exact ⟨c,y,edge,by omega,by omega⟩

private theorem witness_path {moves : Policy S} (witness : Witness moves h d) (x : S) :
    ∃ (tail : List S) (y : S), (x :: tail).Nodup ∧ (∀ v ∈ tail, d v < d x) ∧
      Path moves x tail.length (h x) y := by
  apply (measure d).wf.induction x
  intro x smaller
  by_cases zero : h x = 0
  · exact ⟨[],x,by simp,by simp,zero ▸ Path.stop⟩
  · obtain ⟨c,y,edge,tight,lt⟩ := witness x (by omega)
    obtain ⟨tail,z,unique,lower,run⟩ := smaller y lt
    have all : ∀ v ∈ y :: tail, d v < d x := by
      intro v mem
      rcases List.mem_cons.mp mem with rfl | inside
      · exact lt
      · exact Nat.lt_trans (lower v inside) lt
    refine ⟨y::tail,z,List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl _ (all x mem),unique⟩,all,?_⟩
    exact tight ▸ Path.next edge run

theorem exact_iff (moves : Policy S) (h : S → Nat) :
    Exact moves h ↔ Respects moves h ∧ ∃ d, Witness moves h d := by
  constructor
  · exact fun e => ⟨e.respects,e.witness⟩
  · rintro ⟨bound,d,w⟩
    apply of_attained bound
    intro x
    obtain ⟨tail,y,_,_,run⟩ := witness_path w x
    exact ⟨tail.length,y,run⟩

abbrev Graph (n : Nat) := Fin n → List (Nat × Fin n)

def edges (g : Graph n) : Policy (Fin n) := fun x c y => (c,y) ∈ g x

private def maximum (xs : List Nat) := xs.foldr max 0

private theorem maximum_spec (xs : List Nat) :
    (maximum xs = 0 ∨ maximum xs ∈ xs) ∧ ∀ k ∈ xs, k ≤ maximum xs := by
  induction xs with
  | nil => exact ⟨.inl rfl,by simp⟩
  | cons a xs ih =>
    change (max a (maximum xs) = 0 ∨ max a (maximum xs) ∈ a :: xs) ∧ _
    constructor
    · by_cases le : maximum xs ≤ a
      · rw [Nat.max_eq_left le]; exact .inr List.mem_cons_self
      · rw [Nat.max_eq_right (by omega)]
        exact ih.1.imp_right (List.mem_cons_of_mem a)
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih.2 _ tail) (Nat.le_max_right _ _)

/-- One vector per round shares suffix computations between all predecessors. -/
def bounds (g : Graph n) : Nat → Vector Nat n
  | 0 => Vector.replicate n 0
  | k+1 =>
    let prev := bounds g k
    Vector.ofFn fun x => maximum ((g x).map (fun (c,y) => c + prev[y]))

private theorem round_spec (g : Graph n) (k : Nat) :
    (∀ x, ∃ len y, len ≤ k ∧ Path (edges g) x len (bounds g k)[x] y) ∧
    ∀ {x len c y}, Path (edges g) x len c y → len ≤ k → c ≤ (bounds g k)[x] := by
  induction k with
  | zero =>
    constructor
    · intro x
      exact ⟨0,x,Nat.le_refl _,by simpa [bounds] using (Path.stop (moves := edges g) (x := x))⟩
    · intro x len c y p le
      cases p with
      | stop => exact Nat.zero_le _
      | next => omega
  | succ k ih =>
    have atNext (x : Fin n) : (bounds g (k+1))[x] =
        maximum ((g x).map (fun (c,y) => c + (bounds g k)[y])) := by simp [bounds]
    constructor
    · intro x
      rw [atNext]
      rcases (maximum_spec ((g x).map (fun (c,y) => c + (bounds g k)[y]))).1 with zero | member
      · rw [zero]; exact ⟨0,x,Nat.zero_le _,Path.stop⟩
      · obtain ⟨⟨c,y⟩,edge,eq⟩ := List.mem_map.mp member
        obtain ⟨len,z,le,p⟩ := ih.1 y
        exact ⟨len+1,z,by omega,eq ▸ Path.next edge p⟩
    · intro x len c y p le
      rw [atNext]
      cases p with
      | stop => exact Nat.zero_le _
      | @next x weight u len cost y edge tail =>
        have sub := ih.2 tail (by omega)
        have mem := List.mem_map_of_mem (f := fun (e : Nat × Fin n) => e.1 + (bounds g k)[e.2]) edge
        exact Nat.le_trans (Nat.add_le_add_left sub weight) ((maximum_spec _).2 _ mem)

private theorem short_attainment {g : Graph n} (h : Exact (edges g) rank) (x : Fin n) :
    ∃ len y, len ≤ n-1 ∧ Path (edges g) x len (rank x) y := by
  obtain ⟨_,w⟩ := h.witness
  obtain ⟨tail,y,unique,_,run⟩ := witness_path w x
  have size := unique.length_le_of_subset (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)
  simp only [List.length_cons,List.length_finRange] at size
  exact ⟨_,y,by omega,run⟩

/-- The calculated profile is exactly the maximum cost from every state if
    all its outgoing edges pass. A positive-cost cycle prevents certification. -/
def infer (g : Graph n) : Option (Vector Nat n) :=
  let h := bounds g (n-1)
  if (List.finRange n).all (fun x => (g x).all fun (c,y) => c + h[y] ≤ h[x]) then some h else none

private theorem passes (g : Graph n) (h : Vector Nat n) :
    (List.finRange n).all (fun x => (g x).all fun (c,y) => c + h[y] ≤ h[x]) = true ↔
      Respects (edges g) (fun x => h[x]) := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  exact ⟨fun p x c y mem => p x (c,y) mem,fun p x ⟨_,_⟩ mem => p mem⟩

theorem infer_iff (g : Graph n) (h : Vector Nat n) :
    infer g = some h ↔ Exact (edges g) (fun x => h[x]) := by
  constructor
  · intro hit
    simp only [infer] at hit
    split at hit
    next yes =>
      cases hit
      apply of_attained ((passes _ _).mp yes)
      intro x
      obtain ⟨len,y,_,run⟩ := (round_spec g (n-1)).1 x
      exact ⟨len,y,run⟩
    next => contradiction
  · intro exactHeight
    have equal : bounds g (n-1) = h := by
      apply Vector.ext
      intro i inside
      let x : Fin n := ⟨i,inside⟩
      obtain ⟨_,_,_,run⟩ := (round_spec g (n-1)).1 x
      obtain ⟨_,_,short,optimal⟩ := short_attainment exactHeight x
      exact Nat.le_antisymm (exactHeight.bound run) ((round_spec g (n-1)).2 optimal short)
    simp only [infer,equal,ite_eq_left ((passes _ _).mpr exactHeight.respects)]

private theorem highest {P : Nat → Prop} (existsCost : ∃ c, P c) (upper : ∀ c, P c → c ≤ b) :
    ∃ h, P h ∧ ∀ c, P c → c ≤ h := by
  induction b with
  | zero => obtain ⟨c,yes⟩ := existsCost; exact ⟨0,Nat.le_zero.mp (upper c yes) ▸ yes,upper⟩
  | succ b ih =>
    by_cases top : P (b+1)
    · exact ⟨_,top,upper⟩
    · apply ih
      intro c yes
      have := upper c yes
      have ne : c ≠ b+1 := fun same => top (same ▸ yes)
      omega

theorem unbounded_iff (g : Graph n) : infer g = none ↔
    ∃ x, ∀ bound, ∃ len cost y, Path (edges g) x len cost y ∧ bound < cost := by
  classical
  constructor
  · intro failed
    apply Classical.byContradiction
    intro absent
    have maxAt (x : Fin n) : ∃ h, (∃ len y, Path (edges g) x len h y) ∧
        ∀ cost, (∃ len y, Path (edges g) x len cost y) → cost ≤ h := by
      have finite : ∃ bound, ∀ len cost y, Path (edges g) x len cost y → cost ≤ bound := by
        apply Classical.byContradiction
        intro no
        apply absent
        refine ⟨x,fun bound => ?_⟩
        apply Classical.byContradiction
        intro small
        apply no
        exact ⟨bound,fun len c y p => Nat.le_of_not_gt (fun gt => small ⟨len,c,y,p,gt⟩)⟩
      obtain ⟨b,h⟩ := finite
      exact highest ⟨0,0,x,.stop⟩ (fun c ⟨l,y,p⟩ => h l c y p)
    let table := Vector.ofFn fun x => (maxAt x).choose
    have e : Exact (edges g) (fun x => table[x]) := by
      refine ⟨fun {x l c y} p => ?_,fun x => ?_⟩
      · simpa [table] using (maxAt x).choose_spec.2 c ⟨l,y,p⟩
      · simpa [table] using (maxAt x).choose_spec.1
    rw [(infer_iff _ _).mpr e] at failed
    contradiction
  · rintro ⟨x,large⟩
    cases hit : infer g with
    | none => rfl
    | some h =>
      obtain ⟨_,_,_,run,tooLong⟩ := large h[x]
      exact (Nat.not_lt_of_ge (((infer_iff _ _).mp hit).bound run) tooLong).elim

end Koto.RetryPolicy
