import Proof.RoleGrowth

/-! A growing word admits a finite observation exactly when the two
    *named* blocks commute. No injectivity of the naming map is required. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth

theorem copies_front (u : List α) (i : Nat) : copies u (i+1) = u ++ copies u i := by
  rw [Nat.add_comm, copies_add]
  simp [copies]

private theorem long {u : List α} (ne : u ≠ []) (k : Nat) : k ≤ (copies u k).length := by
  rw [copies_length]
  exact Nat.le_mul_of_pos_right _ (by cases u <;> simp_all)

private theorem first {x y w : List α} (a : x <+: w) (b : y <+: w)
    (le : x.length ≤ y.length) : x <+: y := by
  rcases List.prefix_or_prefix_of_prefix a b with yes | rev
  · exact yes
  · rw [rev.eq_of_length_le le]; exact List.prefix_rfl

private theorem commute_cat {x y z : List α} (a : x ++ z = z ++ x) (b : y ++ z = z ++ y) :
    (x ++ y) ++ z = z ++ (x ++ y) := by rw [List.append_assoc,b,← List.append_assoc,a,List.append_assoc]

private theorem commute_many {x y : List α} (h : x ++ y = y ++ x) (k : Nat) :
    copies x k ++ y = y ++ copies x k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => exact commute_cat ih h

variable (g : Growth α)

/-- Equality is literal, including multiplicity and order within each block. -/
def commutes := g.increment ++ g.finish = g.finish ++ g.increment

instance [DecidableEq α] : Decidable g.commutes := by unfold commutes; infer_instance

def period := g.increment ++ g.finish

private theorem word_commutes (h : g.commutes) (k : Nat) :
    g.word k ++ g.period = g.period ++ g.word k := by
  have a : g.increment ++ g.period = g.period ++ g.increment :=
    (commute_cat rfl (Eq.symm h)).symm
  have b : g.finish ++ g.period = g.period ++ g.finish := (commute_cat h rfl).symm
  induction k with
  | zero => simp [word]
  | succ k ih => exact commute_cat ih (commute_cat (commute_many a k) b)

private theorem word_length (k : Nat) : (copies g.period k).length ≤ (g.word (k+1)).length := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,List.length_append,word,List.length_append,round,List.length_append,copies,
      List.length_append,period,List.length_append]
    unfold period at ih
    omega

/-- Any nonsilent program has a real cut at every number of replies. -/
theorem at_age (p : Growth (Fin n)) (active : p.period ≠ []) (i : Nat) :
    ∃ r : Residual n p.program, r.word.length = i := by
  have le := Nat.le_trans (long active i) (p.word_length i)
  have hit := (p.exact _).mp ⟨i+1,List.take_prefix i (p.word (i+1))⟩
  obtain ⟨a,z,path⟩ := hit
  exact ⟨⟨a,_,z,path⟩,by simp only [List.length_take,Nat.min_eq_left le]⟩

/-- At the observation boundary a commuting program can run just round
    one repeatedly. This includes the silent case when both lists are empty. -/
theorem period_exact (h : g.commutes) (w : List α) :
    g.covers w ↔ ∃ k, w <+: copies g.period k := by
  have swap (k j : Nat) := commute_many (g.word_commutes h k).symm j
  constructor
  · rintro ⟨k,p⟩
    by_cases empty : g.period = []
    · obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp empty
      have trivial (i : Nat) : copies g.increment i = [] := by induction i <;> simp_all [copies]
      have zero (i : Nat) : g.word i = [] := by induction i <;> simp_all [word,round]
      exact ⟨0,p.trans (by simp [zero])⟩
    · let j := (g.word k).length
      refine ⟨j,p.trans (first (List.prefix_append _ (copies g.period j)) ?_ (long empty j))⟩
      rw [← swap]
      exact List.prefix_append _ _
  · rintro ⟨k,p⟩
    refine ⟨k+1,p.trans (first (List.prefix_append _ (g.word (k+1))) ?_ (g.word_length k))⟩
    rw [swap]
    exact List.prefix_append _ _

theorem extend (i j : Nat) (le : i ≤ j) : g.word i <+: g.word j := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private theorem compare (a : g.covers x) (b : g.covers y)
    (le : x.length ≤ y.length) : x <+: y := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  rcases Nat.le_total i j with lt | lt
  · exact first (p.trans (g.extend _ _ lt)) q le
  · exact first p (q.trans (g.extend _ _ lt)) le

/-- Separate two rounds without choosing a distinguished delimiter. The
    later round has enough extra increments to cover finish ++ increment. -/
theorem separate {i j : Nat} (far : i + g.finish.length + 1 ≤ j)
    (same : ∀ w, g.covers (g.word i ++ w) → g.covers (g.word j ++ w)) :
    g.commutes := by
  by_cases empty : g.increment = []
  · simp [commutes,empty]
  let u := g.increment
  let v := g.finish
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have early : g.covers (g.word i ++ (copies u i ++ (v ++ u))) := by
    refine ⟨i+2,?_⟩
    rw [word,word,round,round,copies_front]
    simp [u,v,List.append_assoc]
  have late : g.covers (g.word (i+k) ++ copies u (i+k)) := by
    exact ⟨i+k+1,g.finish,by simp [word,round,u]⟩
  have enough : (v ++ u).length ≤ (copies u k).length := by
    cases k with
    | zero => omega
    | succ k =>
      rw [copies,List.length_append,List.length_append]
      have bound := long empty k
      change v.length + u.length ≤ (copies u k).length + u.length
      exact Nat.add_le_add_right (Nat.le_trans (by unfold v; omega) bound) _
  have hit : v ++ u <+: copies u k := by
    have p := g.compare (same _ early) late (by
      rw [copies_add]
      simp only [List.length_append] at *
      omega)
    rw [List.prefix_append_right_inj,copies_add,List.prefix_append_right_inj] at p
    exact p
  have a : v ++ u <+: copies u (k+1) := hit.trans (List.prefix_append _ _)
  have b : u ++ v <+: copies u (k+1) := by
    rw [copies_front,List.prefix_append_right_inj]
    exact (List.prefix_append _ u).trans hit
  exact (first b a (by simp [Nat.add_comm])).eq_of_length (by simp [Nat.add_comm])

end Koto.RecursiveFunctions.Usage.Roles.Growth
