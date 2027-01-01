import GroveDirected

/-! A bound on the number of classes is a positive constraint. Every
oversized sample must identify at least two positions, even on infinite X. -/
namespace Koto.Ridge
open Grove
variable {X U : Type} {r : X → X → Prop} {k : Nat}

def Small (r : X → X → Prop) (k : Nat) :=
  ∀ xs : List X, xs.Pairwise (fun x y => ¬ r x y) → xs.length ≤ k

def Names (r : X → X → Prop) (k : Nat) :=
  ∃ f : X → Fin k, ∀ x y, f x = f y ↔ r x y

theorem bounded (a : Names r k) : Small r k := by
  obtain ⟨f,e⟩ := a
  intro xs h
  have nd : (xs.map f).Nodup :=
    List.pairwise_map.mpr (h.imp (fun {x y} b t => b ((e x y).mp t)))
  simpa using nd.length_le_of_subset (l₂ := List.finRange k)
    (fun x _ => List.mem_finRange x)

theorem spanning (b : Small r k) :
    ∃ xs : List X, xs.length ≤ k ∧ ∀ x, ∃ y ∈ xs, r x y := by
  suffices h : ∃ xs : List X, xs.Pairwise (fun x y => ¬ r x y) ∧
      ∀ ys : List X, ys.Pairwise (fun x y => ¬ r x y) → ys.length ≤ xs.length by
    obtain ⟨xs,a,m⟩ := h
    refine ⟨xs,b xs a,fun x => ?_⟩
    refine Classical.byContradiction fun bad => ?_
    have t := m (x::xs) (List.pairwise_cons.mpr
      ⟨fun y hy h => bad ⟨y,hy,h⟩,a⟩)
    simp at t
    omega
  induction k with
  | zero => exact ⟨[],List.Pairwise.nil,b⟩
  | succ n ih =>
    by_cases h : Small r n
    · exact ih h
    unfold Small at h
    obtain ⟨xs,h⟩ := Classical.not_forall.mp h
    have w := Classical.not_imp.mp h
    exact ⟨xs,w.1,fun ys a => Nat.le_trans (b ys a) (Nat.lt_of_not_ge w.2)⟩

/-- Including zero capacity. The names need only cover reachable labels. -/
theorem width (e : Equivalence r) : Names r k ↔ Small r k := by
  classical
  refine ⟨bounded,fun b => ?_⟩
  obtain ⟨xs,le,cov⟩ := spanning b
  let keys := xs.map r
  have row : ∀ x y, r x = r y ↔ r x y := by
    intro x y
    exact ⟨fun h => h.symm ▸ e.refl y,fun h => funext fun _ =>
      propext ⟨e.trans (e.symm h),e.trans h⟩⟩
  have hit (x : X) : keys.idxOf (r x) < keys.length := by
    obtain ⟨y,m,t⟩ := cov x
    exact List.idxOf_lt_length_iff.mpr (List.mem_map.mpr ⟨y,m,((row x y).mpr t).symm⟩)
  refine ⟨fun x => ⟨_,Nat.lt_of_lt_of_le (hit x) (by simpa [keys] using le)⟩,?_⟩
  intro x y
  rw [← row]
  constructor
  · intro h
    have d : keys.idxOf (r x) = keys.idxOf (r y) := congrArg Fin.val h
    exact (List.getElem_idxOf (hit x)).symm.trans
      (by simp only [d]; exact List.getElem_idxOf (hit y))
  intro h
  exact Fin.ext (congrArg keys.idxOf h)

/-- Ordered pairs of positions, with no diagonal unless a value repeats. -/
def collisions : List X → List (X × X)
  | [] => []
  | x :: xs => (xs.map (fun y => (x,y))) ++ collisions xs

theorem apart (xs : List X) :
    (∀ a ∈ collisions xs, ¬ r a.1 a.2) ↔ xs.Pairwise (fun x y => ¬ r x y) := by
  induction xs with
  | nil => simp [collisions]
  | cons x xs ih =>
    simp only [collisions,List.forall_mem_append,List.forall_mem_map,ih,List.pairwise_cons]

theorem pigeon :
    Small r k ↔ ∀ xs : List X, xs.length = k+1 → ∃ a ∈ collisions xs, r a.1 a.2 := by
  constructor
  · intro h xs len
    refine Classical.byContradiction fun no => ?_
    have w := h xs ((apart xs).mp fun a m b => no ⟨a,m,b⟩)
    omega
  intro h xs pw
  refine Classical.byContradiction fun large => ?_
  obtain ⟨a,m,b⟩ := h (xs.take (k+1)) (by rw [List.length_take,Nat.min_eq_left (by omega)])
  exact (apart _).mpr (pw.sublist (List.take_sublist _ _)) a m b

end Koto.Ridge
