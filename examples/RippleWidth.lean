import RippleBank

/-! A matching cut for the greedy bank. The dual invariant applies to
every suffix of the last-use timestamps, so future continuations can
reuse the entire earlier allocation. -/
namespace Koto.RippleWidth
open RippleClock RippleBank

def total (n : Nat) (p : Nat → Bool) := ((List.range n).filter p).length

theorem successor (n : Nat) (p : Nat → Bool) :
    total (n+1) p = total n p + (p n).toNat := by
  cases h : p n <;> simp [total,List.range_succ,h]

theorem same (n : Nat) {p q : Nat → Bool} (h : ∀ i < n, p i = q i) :
    total n p = total n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [successor,successor,h _ (by omega),ih (fun _ e => h _ (by omega))]

theorem change (n i : Nat) (p q : Nat → Bool) (on : q i = true)
    (h : ∀ j, j ≠ i → p j = q j) :
    total n q = total n p + if i < n ∧ p i = false then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [successor,successor,ih]
    by_cases e : n = i
    · subst n
      cases p i <;> simp [on]
    simp only [show i < n+1 ↔ i < n by omega,h n e]
    rw [Nat.add_right_comm]

variable (lo : Nat → Nat)

def tail (n k : Nat) := total n fun i => decide (k < stamp lo n i)
def demand (n k : Nat) := total n fun i => decide (lo i ≤ k ∧ k ≤ i)

theorem grow (n k : Nat) :
    demand lo (n+1) k = demand lo n k + if lo n ≤ k ∧ k ≤ n then 1 else 0 := by
  simp only [demand,successor]
  split <;> simp_all

theorem step (n k : Nat) (h : k ≤ n) :
    tail lo (n+1) k = tail lo n k + if stamp lo n (pick lo n) ≤ k then 1 else 0 := by
  let p := fun i => decide (k < stamp lo n i)
  let q := fun i => decide (k < stamp lo (n+1) i)
  have diff (i) (e : i ≠ pick lo n) : p i = q i := by simp [p,q,update,e]
  have win : q (pick lo n) = true := by simp [q,update,Nat.lt_succ_of_le h]
  have z : total (n+1) p = total n p := by
    rw [successor]
    simp [p,fresh lo n n (Nat.le_refl _)]
  have lt := (chosen lo n).1
  have a := change (n+1) (pick lo n) p q win diff
  rw [z] at a
  simpa only [tail,p,q,Nat.lt_succ_of_le lt,true_and,decide_eq_false_iff_not,Nat.not_lt] using a


theorem small (n k : Nat) (high : n ≤ k) : tail lo n k = 0 := by
  have lim (m i) : stamp lo m i ≤ m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => rw [update]; split <;> omega
  have f : (fun i => decide (k < stamp lo n i)) = (fun _ : Nat => false) := by
    funext i
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_trans (lim n i) high))
  simp [tail,f,total]

/-- Whenever an allocation increases a suffix count there was no
last use strictly inside the gap from that suffix to the new left
endpoint. This is where latest-compatible selection matters. -/
theorem gap (n k : Nat) (freed : stamp lo n (pick lo n) ≤ k) :
    tail lo n k = tail lo n (max k (lo n)) := by
  apply same
  intro j h
  have fact : stamp lo n j ≤ lo n → stamp lo n j ≤ k :=
    fun ok => Nat.le_trans ((chosen lo n).2.2 _ (Nat.le_of_lt h) ok).1 freed
  exact decide_eq_decide.mpr (by omega)

theorem witness (valid : ∀ r, lo r ≤ r) (n k : Nat) :
    ∃ u, k ≤ u ∧ tail lo n k ≤ demand lo n u ∧ (0 < tail lo n k → u < n) := by
  induction n generalizing k with
  | zero => exact ⟨k,Nat.le_refl _,Nat.zero_le _,by simp [tail,total]⟩
  | succ n ih =>
    by_cases high : n < k
    · rw [small _ _ _ high]
      exact ⟨k,Nat.le_refl _,Nat.zero_le _,by omega⟩
    rw [step _ _ _ (by omega)]
    split
    next free =>
      let j := max k (lo n)
      have bound := valid n
      have le : j ≤ n := by unfold j; omega
      rw [gap lo n k free]
      obtain ⟨u,low,enough,inRange⟩ := ih j
      by_cases pos : 0 < tail lo n j
      · have upper := inRange pos
        refine ⟨u,Nat.le_trans (Nat.le_max_left _ _) low,?_,fun _ => by omega⟩
        rw [grow,ite_eq_left ⟨Nat.le_trans (Nat.le_max_right _ _) low,Nat.le_of_lt upper⟩]
        exact Nat.add_le_add_right enough _
      refine ⟨j,Nat.le_max_left _ _,?_,fun _ => by omega⟩
      rw [grow,ite_eq_left ⟨Nat.le_max_right _ _,le⟩]
      change tail lo n j + 1 ≤ _
      omega
    obtain ⟨u,low,enough,inRange⟩ := ih k
    refine ⟨u,low,?_,by omega⟩
    rw [grow]
    omega

theorem lower (n : Nat) (code : Nat → Nat) (sep : Separate lo n code)
    (q : Nat) (bound : ∀ i < n, code i < q) (k : Nat) : demand lo n k ≤ q := by
  let xs := (List.range n).filter (fun i => decide (lo i ≤ k ∧ k ≤ i))
  have spec (i) : i ∈ xs ↔ i < n ∧ lo i ≤ k ∧ k ≤ i := by simp [xs]
  have unique : (xs.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ List.pairwise_lt_range)
    intro i j a b lt
    have ai := (spec i).mp a
    have bj := (spec j).mp b
    exact sep _ _ lt bj.1 (by omega)
  have sub : xs.map code ⊆ List.range q := by
    intro a h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (bound _ ((spec i).mp m).1)
  simpa [demand,total,xs] using unique.length_le_of_subset sub

theorem address (n i : Nat) (h : i < n) : pick lo i < tail lo n 0 := by
  let xs := (List.range n).filter (fun j => decide (0 < stamp lo n j))
  have sub : List.range (pick lo i+1) ⊆ xs := by
    intro j m
    have b := (chosen lo i).1
    have le := List.mem_range.mp m
    have used := past lo h
    have live : 0 < stamp lo n j := by
      by_cases e : j = pick lo i
      · rw [e]; omega
      exact packed lo n j (pick lo i) (by omega) (by omega)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true live⟩
  have a := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at a
  exact a


/-- Prefix-optimality. The same address function works simultaneously
for every stopping point. Every competitor has a concrete bad cut if
it uses fewer cells. -/
theorem optimum {A : Type} [DecidableEq A] (src : Nat → A → A) (d : A)
    (xs : List A) (all : ∀ i, i ∈ xs) (n q : Nat) :
    (∃ code, Safe src d n code ∧ ∀ i < n, code i < q) ↔ tail (left src d) n 0 ≤ q := by
  let low := left src d
  constructor
  · rintro ⟨code,safe,limit⟩
    obtain ⟨u,_,peak,_⟩ := witness low (fun m => bounded src d m _) n 0
    exact Nat.le_trans peak (lower low n code ((criterion src d xs all n _).mp safe) _ limit u)
  intro h
  exact ⟨pick low,(criterion src d xs all _ _).mpr (separates _ _),
    fun i m => Nat.lt_of_lt_of_le (address low n i m) h⟩

theorem tight (valid : ∀ r, lo r ≤ r) (n : Nat) :
    ∃ k, demand lo n k = tail lo n 0 := by
  obtain ⟨k,_,peak,_⟩ := witness lo valid n 0
  exact ⟨k,Nat.le_antisymm (lower lo n _ (separates _ _) _ (address lo n) k) peak⟩

end Koto.RippleWidth
