import Proof.RolePublishers

/-! The set of reachable bounded FIFO cuts above lower reports has a least
member. The predicate being decided need only be increasing. -/
namespace Koto.Link.Buffered.LeastCut
open Koto.Lifetime.Causal (Below)
open RoleGuard (Point pos)
open RolePublishers (At)
variable {n : Nat}

private theorem take_min {α β : Type} (f : α → Option β) (xs : List α) (a b : Nat) :
    ((xs.take (min a b)).filterMap f).length =
      min ((xs.take a).filterMap f).length ((xs.take b).filterMap f).length := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left
      (List.IsPrefix.filterMap f (List.take_prefix_take_left (l := xs) h)).length_le]
  · rw [Nat.min_eq_right h, Nat.min_eq_right
      (List.IsPrefix.filterMap f (List.take_prefix_take_left (l := xs) h)).length_le]

/-- Taking both minima preserves the receive bound and the reverse
dependency of a send on space made by an earlier receive. -/
theorem fits_min {cap q h x y} (left : CutFits cap q h x) (right : CutFits cap q h y) :
    CutFits cap q h (fun i => min (x i) (y i)) := by
  intro r
  have a := left r
  have b := right r
  simp only [sentAt, receivedAt, outgoing, incoming, take_min] at a b ⊢
  omega

private def countAt (w : List Turn) : Positions := fun i => (localWord i w).length

private theorem feasible {cap} {s f u : Room n} {ref w} (run : Run cap s w u)
    (reference : Run cap s ref f) (stop : Stopped cap f) (fit : Fits cap s.queues) :
    CutFits cap s.queues ref (countAt w) := by
  apply (cut_iff reference fit _).mp
  refine ⟨w,u,run,?_⟩
  intro i
  have pre : (localWord i w).IsPrefix (localWord i ref) := by
    by_cases small : i < n
    · exact ((prefix_iff reference stop w).mp ⟨u,run⟩).2.2 ⟨i,small⟩
    · have absent : localWord i w = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro e mem
        have legal := e.actor_lt (List.all_eq_true.mp ((run_iff ..).mp run).1 e mem)
        simp [Turn.view,show i ≠ e.actor by omega]
      simp [absent]
  obtain ⟨tail,eq⟩ := pre
  simp [countAt,← eq]

variable {cap : Capacity} {s f : Room n} {ref : List Turn} {lo hi : Point n}

theorem meet (reference : Run cap s ref f) (stop : Stopped cap f) (fit : Fits cap s.queues)
    {x y} (left : At cap s lo hi x) (right : At cap s lo hi y) :
    At cap s lo hi (fun i => min (x i) (y i)) := by
  obtain ⟨w,u,l,rfl,low,high⟩ := left
  obtain ⟨z,v,r,rfl,low',_⟩ := right
  obtain ⟨_,_,path,words⟩ := (cut_iff reference fit _).mpr
    (fits_min (feasible l reference stop fit) (feasible r reference stop fit))
  refine ⟨_,_,path,funext fun i => ?_,fun i => Nat.le_min.mpr ⟨low i,low' i⟩,
    fun i => Nat.le_trans (Nat.min_le_left _ _) (high i)⟩
  have limit := (((prefix_iff reference stop w).mp ⟨u,l⟩).2.2 i).length_le
  exact (congrArg List.length (words i.val)).trans
    ((List.length_take).trans (Nat.min_eq_left (Nat.le_trans (Nat.min_le_left _ _) limit)))

private theorem smallest (P : Point n → Prop) (i : Fin n) (x : Point n) (ok : P x) :
    ∃ y, P y ∧ ∀ z, P z → y i ≤ z i := by
  by_cases good : ∀ z, P z → x i ≤ z i
  · exact ⟨x,ok,good⟩
  · obtain ⟨y,bad⟩ := Classical.not_forall.mp good
    have py := Classical.byContradiction (fun no => bad fun h => False.elim (no h))
    have lt : y i < x i := Nat.lt_of_not_ge (fun le => bad fun _ => le)
    exact smallest P i y py
termination_by x i

/-- A reachable floor can contain commitments nobody reported. -/
theorem least (reference : Run cap s ref f) (stop : Stopped cap f) (fit : Fits cap s.queues)
    (possible : ∃ x, At cap s lo hi x) :
    ∃ m, At cap s lo hi m ∧ ∀ x, At cap s lo hi x → Below m x := by
  obtain ⟨x,ok⟩ := possible
  suffices ∀ is : List (Fin n), ∃ m, At cap s lo hi m ∧
      ∀ y, At cap s lo hi y → ∀ i ∈ is, m i ≤ y i by
    obtain ⟨m,hit,low⟩ := this (List.finRange n)
    exact ⟨m,hit,fun y h i => low y h i (List.mem_finRange i)⟩
  intro is
  induction is with
  | nil => exact ⟨x,ok,by simp⟩
  | cons i is ih =>
    obtain ⟨m,hit,a⟩ := ih
    obtain ⟨z,ok',b⟩ := smallest _ i x ok
    refine ⟨_,meet reference stop fit hit ok',?_⟩
    intro y valid j mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_trans (Nat.min_le_right _ _) (b y valid)
    · exact Nat.le_trans (Nat.min_le_left _ _) (a y valid j rest)

/-- The least cut is also necessary for uniform choice over all
increasing families. Use the possible cuts themselves as alternatives. -/
theorem uniform_iff (possible : Point n → Prop) :
    (∀ (ι : Type) (P : ι → Point n → Prop),
      (∀ i x y, Below x y → P i x → P i y) →
      (∀ x, possible x → ∃ i, P i x) → ∃ i, ∀ x, possible x → P i x) ↔
      ∃ m, possible m ∧ ∀ x, possible x → Below m x := by
  constructor
  · intro choose
    obtain ⟨i,low⟩ := choose {x // possible x} (fun i x => Below i.val x)
      (fun _ _ _ le h j => Nat.le_trans (h j) (le j))
      (fun x ok => ⟨⟨x,ok⟩,fun _ => Nat.le_refl _⟩)
    exact ⟨i.val,i.property,low⟩
  · rintro ⟨m,ok,low⟩ ι P stable someAt
    obtain ⟨i,yes⟩ := someAt m ok
    exact ⟨i,fun x seen => stable i m x (low x seen) yes⟩

/-- Every possible hidden cut admits some alternative iff a single
alternative is justified by the observations alone. -/
theorem uniform {ι : Type} (reference : Run cap s ref f) (stop : Stopped cap f)
    (fit : Fits cap s.queues) (possible : ∃ x, At cap s lo hi x) (P : ι → Point n → Prop)
    (stable : ∀ i x y, Below x y → P i x → P i y) :
    (∀ x, At cap s lo hi x → ∃ i, P i x) ↔ ∃ i, ∀ x, At cap s lo hi x → P i x := by
  constructor
  · exact (uniform_iff _).mpr (least reference stop fit possible) ι P stable
  · rintro ⟨i,all⟩ x seen
    exact ⟨i,all x seen⟩

end Koto.Link.Buffered.LeastCut
