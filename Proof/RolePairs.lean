import Proof.RoleBranches

/-! In the report language, a disjunction of independent pairs needs
exponentially many flat clauses but only two branches per pair. -/
namespace Koto.Link.Buffered.RolePairs
open RoleGuard (Point)
open RoleBranches (lower size)
open RoleFormula (Test eval)
open Resize.Reports (Clause permits)

variable {k : Nat}

private def left (i : Fin k) : Fin (k+k) := ⟨i,by omega⟩
private def right (i : Fin k) : Fin (k+k) := ⟨k+i.val,by omega⟩

private def pairs : List (Fin k) → Test (k+k)
  | [] => .const false
  | i :: tail => .either (.both (.ge (left i) 1) (.ge (right i) 1)) (pairs tail)

def wins (k : Nat) := pairs (List.finRange k)

theorem wins_iff (x : Point (k+k)) :
    eval x (wins k) = true ↔ ∃ i : Fin k, 1 ≤ x (left i) ∧ 1 ≤ x (right i) := by
  suffices ∀ is : List (Fin k), eval x (pairs is) = true ↔
      ∃ i ∈ is, 1 ≤ x (left i) ∧ 1 ≤ x (right i) by
    simpa [wins] using this (List.finRange k)
  intro is
  induction is with
  | nil => simp [pairs,eval]
  | cons i is ih => simp [pairs,eval,ih]

theorem linear (k : Nat) : (lower (wins k)).rows.length = 2*k := by
  have aux (is : List (Fin k)) : size (pairs is) = 2*is.length := by
    induction is with
    | nil => rfl
    | cons _ _ ih => simp only [pairs,size,List.length_cons,ih]; omega
  simp [lower,RoleBranches.length,wins,aux]

/-- Exactly one member of each pair has committed. -/
private def half (f : Fin k → Bool) : Point (k+k) := fun i =>
  if h : i.val < k then if f ⟨i,h⟩ then 1 else 0
  else if f ⟨i.val-k,by omega⟩ then 0 else 1

private theorem halves (f : Fin k → Bool) (i : Fin k) :
    half f (left i) = (if f i then 1 else 0) ∧
    half f (right i) = (if f i then 0 else 1) := by
  simp [half,left,right,i.isLt,Nat.not_lt_of_ge (Nat.le_add_right k i.val)]
  rfl

private theorem loses (f : Fin k → Bool) : eval (half f) (wins k) ≠ true := by
  intro yes
  obtain ⟨i,l,r⟩ := (wins_iff _).mp yes
  rw [(halves f i).1] at l
  rw [(halves f i).2] at r
  cases e : f i <;> simp [e] at l r

private theorem sameReads {x y : Point n} {rows pc b log}
    (run : RoleBranches.Runs x rows pc b log)
    (agree : ∀ i ∈ rows.map RoleBranches.Row.role, x i = y i) :
    RoleBranches.Runs y rows pc b log := by
  induction run with
  | accept => exact .accept
  | reject => exact .reject
  | @branch j row a u read _ ih =>
    have mem := List.mem_of_getElem? read
    apply RoleBranches.Runs.branch read
    rwa [← agree row.role (List.mem_map.mpr ⟨row,mem,rfl⟩)]

/-- Every exact branch program needs a row for each role.
This lower bound permits arbitrary thresholds and shared continuations. -/
theorem optimal (p : RoleBranches.Program (k+k))
    (correct : ∀ x : Point (k+k), (∀ i, x i ≤ 1) →
      ∃ log, RoleBranches.Runs x p.rows p.entry (eval x (wins k)) log) :
    2*k ≤ p.rows.length := by
  let support := p.rows.map RoleBranches.Row.role
  have need (i : Fin k) (j : Fin (k+k)) (b : Bool)
      (member : if b then j = right i else j = left i) : j ∈ support := by
    let x := half (fun _ : Fin k => b)
    let y := fun m => if m = j then 1 else x m
    have small (m) : x m ≤ 1 := by
      unfold x half
      split <;> split <;> decide
    have yes : eval y (wins k) = true := by
      apply (wins_iff _).mpr
      refine ⟨i,?_,?_⟩
      all_goals
        unfold y
        split
        · exact Nat.le_refl _
        · unfold x
          first | rw [(halves _ i).1] | rw [(halves _ i).2]
          cases b <;> simp_all
    apply Classical.byContradiction
    intro missed
    obtain ⟨_,rx⟩ := correct x small
    obtain ⟨_,ry⟩ := correct y (by intro m; unfold y; split; exact Nat.le_refl _; exact small m)
    have other := sameReads (y := y) rx (by
      intro m used
      exact (ite_eq_right (show m ≠ j from fun eq => missed (eq ▸ used))).symm)
    exact loses (fun _ : Fin k => b) ((RoleBranches.deterministic other ry).1.trans yes)
  have all : List.finRange (k+k) ⊆ support := by
    intro j _
    by_cases h : j.val < k
    · exact need ⟨j.val,h⟩ j false rfl
    · apply need ⟨j.val-k,by omega⟩ j true
      apply Fin.ext
      simp [right,Nat.add_sub_of_le (Nat.le_of_not_gt h)]
  simpa [support,Nat.two_mul] using (List.nodup_finRange (k+k)).length_le_of_subset all

private theorem combine {f g : Fin k → Bool} (diff : f ≠ g) :
    eval (fun i => max (half f i) (half g i)) (wins k) = true := by
  obtain ⟨i,ne⟩ := Classical.not_forall.mp (fun eq => diff (funext eq))
  apply (wins_iff _).mpr
  refine ⟨i,?_⟩
  rw [(halves f i).1,(halves g i).1,(halves f i).2,(halves g i).2]
  cases ef : f i <;> cases eg : g i <;> simp_all

private def push (b : Bool) (f : Fin k → Bool) : Fin (k+1) → Bool :=
  Fin.cases b f

private theorem distinct {α : Type} (f : (Fin k → Bool) → α)
    (inj : ∀ a b, f a = f b → a = b) :
    ∃ xs : List α, xs.Nodup ∧ xs.length = 2^k ∧ ∀ x ∈ xs, ∃ a, f a = x := by
  induction k with
  | zero =>
    exact ⟨[f (fun _ => false)],by simp,by simp,by simp⟩
  | succ k ih =>
    have side (b : Bool) := ih (fun a => f (push b a)) (by
      intro a c eq
      have same := inj _ _ eq
      exact funext (fun i => congrFun same i.succ))
    obtain ⟨ls,l,ll,hl⟩ := side false
    obtain ⟨rs,r,lr,hr⟩ := side true
    refine ⟨ls ++ rs,List.nodup_append.mpr ⟨l,r,?_⟩,?_,?_⟩
    · intro x hx y hy eq
      obtain ⟨a,rfl⟩ := hl x hx
      obtain ⟨b,rfl⟩ := hr y hy
      have bad : false = true := congrFun (inj _ _ eq) 0
      contradiction
    · rw [List.length_append,ll,lr,Nat.pow_succ]; omega
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨a,rfl⟩ := hl _ h
        exact ⟨_,rfl⟩
      · obtain ⟨a,rfl⟩ := hr _ h
        exact ⟨_,rfl⟩

private def misses (c : Clause n) (x : Point n) :=
  ∀ t ∈ c, x t.1 < t.2

private theorem failed {cs : List (Clause n)} {x : Point n} :
    permits cs x ≠ true ↔ ∃ c ∈ cs, misses c x := by
  simp [permits,misses,List.all_eq_true,List.any_eq_true,Prod.exists]

/-- Even allowing arbitrary thresholds, correctness on just the Boolean
reports forces a different clause for each choice of one member per pair. -/
theorem exponential (cs : List (Clause (k+k)))
    (correct : ∀ x : Point (k+k), (∀ i, x i ≤ 1) → permits cs x = eval x (wins k)) :
    2^k ≤ cs.length := by
  have small (f : Fin k → Bool) (i) : half f i ≤ 1 := by
    unfold half
    split <;> split <;> decide
  have reject (f : Fin k → Bool) : ∃ c ∈ cs, misses c (half f) :=
    failed.mp (by rw [correct _ (small f)]; exact loses f)
  let clause := fun f => (reject f).choose
  have unique (f g : Fin k → Bool) (eq : clause f = clause g) : f = g := by
    apply Classical.byContradiction
    intro ne
    have l : misses (clause f) (half f) := (reject f).choose_spec.2
    have r : misses (clause f) (half g) := eq.symm ▸ (reject g).choose_spec.2
    have no : permits cs (fun i => max (half f i) (half g i)) ≠ true :=
      failed.mpr ⟨clause f,(reject f).choose_spec.1,fun t mem =>
        Nat.max_lt.mpr ⟨l t mem,r t mem⟩⟩
    exact no ((correct _ (fun i => Nat.max_le.mpr ⟨small f i,small g i⟩)).trans (combine ne))
  obtain ⟨xs,apart,count,cover⟩ := distinct clause unique
  rw [← count]
  apply apart.length_le_of_subset
  intro c mem
  obtain ⟨a,rfl⟩ := cover c mem
  exact (reject a).choose_spec.1

end Koto.Link.Buffered.RolePairs
