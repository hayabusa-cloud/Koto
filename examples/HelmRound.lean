import HelmPair

/-! The list is used to construct a witness. No worker executes the
list or waits for a round barrier. -/
namespace Koto.HelmRound
open HelmHead HelmTrace HelmSolve HelmCell HelmContract HelmPair

variable {I X Y R : Type} [DecidableEq I] (p : Program I X Y R) (n : Nat)
  (z : I → R) (cap : Wire I Unit → Nat)

def demand (i : I) : Act I Unit X Y :=
  if p.sends n i then .send (p.peer n i) () (token p n z i)
  else .read (p.peer n i) () (token p n z i)

theorem localPair {i} (h : Linked p n i) (k : I) :
    view k (pair p n z i) = if k = i ∨ k = p.peer n i then
      [demand p n z k,.give (result p n z k).1] else [] := by
  have ne := separate _ _ h
  by_cases l : k = i
  · subst k; simp [view,pair,ne,demand,h.1,token,source]
  by_cases m : k = p.peer n i
  · subst k; simp [view,pair,Ne.symm ne,demand,h.2.1,h.2.2,token,source]
  simp [view,pair,l,m]

theorem project {xs} (ok : Valid p n cap xs) (k) :
    view k (epoch p n z xs) = if k ∈ seats p n xs then
      [demand p n z k,.give (result p n z k).1] else [] := by
  induction xs with
  | nil => simp [view,epoch,seats]
  | cons i xs ih =>
    have d := ok.1
    rw [seats,List.nodup_cons,List.nodup_cons] at d
    have tail := ih ⟨d.2.2,fun j h => ok.2 _ (by simp [h])⟩
    have v : view k (epoch p n z (i::xs)) = view k (pair p n z i) ++ view k (epoch p n z xs) :=
      List.filterMap_append
    rw [v,localPair _ _ _ (ok.2 i (by simp)).1,tail]
    simp only [seats,List.mem_cons]
    by_cases l : k = i
    · subst k
      simp [show i ∉ seats p n xs from fun z => d.1 (by simp [z])]
    by_cases m : k = p.peer n i
    · subst k; simp [d.2.1]
    simp [l,m]

omit [DecidableEq I] in
theorem price (xs : List I) : (epoch p n z xs).length = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [epoch,List.flatMap_cons,List.length_append,show (pair p n z i).length = 4 from rfl]
    unfold epoch at ih
    rw [ih,List.length_cons]; omega

theorem response {xs} (ok : Valid p n cap xs) (full : ∀ i, i ∈ seats p n xs) (i) :
    out reveal i (epoch p n z xs) = [(result p n z i).1] := by
  simp only [out,project _ _ _ _ ok,full,ite_true]
  unfold demand
  split <;> rfl

theorem fulfilled {xs} (ok : Valid p n cap xs) (full : ∀ i, i ∈ seats p n xs) :
    Covers (compile cap (lower p)) (marks reveal) (beginAt n z)
      (seats p n xs) (epoch p n z xs) (beginAt (n+1) (advance p n z)) := by
  refine ⟨wave _ _ _ _ _ ok full,?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i
  rw [← List.count_eq_zero,counts,ok.1.count,ite_eq_left (full _),response _ _ _ _ ok full]
  rfl

/-- If every site was requested, every wire action in the canonical
wave is necessary. In particular, there is no speculative send. -/
theorem minimal {xs} (ok : Valid p n cap xs) (full : ∀ i, i ∈ seats p n xs) :
    ∃ ys, solve (compile cap (lower p)) (marks reveal) (4*xs.length)
      (beginAt n z) (seats p n xs) = some (ys,beginAt (n+1) (advance p n z)) ∧
      Shuffle (epoch p n z xs) ys ∧ ys.length = 4*xs.length := by
  have law := laws cap (lower p)
  have w := fulfilled _ _ z _ ok full
  obtain ⟨ys,t,h⟩ := complete law w (Nat.le_of_eq (price _ _ _ _))
  obtain ⟨rs,e,sh⟩ := (least law h).2.2 _ _ w
  have none : rs = [] := by
    cases rs with
    | nil => rfl
    | cons b rs =>
      obtain ⟨i,a⟩ := b
      have included := HelmContract.enough _ (least law h).1.2 i
      rw [ok.1.count,ite_eq_left (full i)] at included
      have atSite := same sh i
      rw [project _ _ _ _ ok,ite_eq_left (full i)] at atSite
      have m : [demand p n z i,.give (result p n z i).1] = view i ys ++ a::view i rs := by
        simpa [view] using atSite
      have size := congrArg List.length m
      simp only [List.length_cons,List.length_append,List.length_nil] at size
      cases l : view i ys with
      | nil => simp [out,l] at included
      | cons c cs =>
        rw [l,List.length_cons] at size
        have nil : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst cs
        rw [l,List.cons_append,List.cons.injEq] at m
        simp only [out,l,← m.1] at included
        unfold demand at included
        split at included <;> exact False.elim (Nat.not_succ_le_zero 0 included)
  subst rs
  rw [List.append_nil] at sh
  cases e
  exact ⟨ys,h,sh,(perm sh).length_eq.symm.trans (price _ _ _ _)⟩

end Koto.HelmRound
