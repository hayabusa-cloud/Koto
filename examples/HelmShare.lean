import HelmSeries

/-! Independent demand analyses compose by maximum, including
private traffic. Counts alone suffice for pricing because the
shorter local execution is a prefix of the longer one. -/
namespace Koto.HelmShare
open HelmHead HelmTrace HelmSolve HelmJoin HelmContract

variable {I O S V : Type} [DecidableEq I] {f : Code I O S} {s t u : S}
  {xs ys : List (I × O)}

def work (xs : List (I × O)) (i : I) := (view i xs).length

theorem add (xs ys : List (I × O)) (i : I) : work (xs ++ ys) i = work xs i + work ys i := by
  simp [work,view]

theorem cons (i j : I) (a : O) (xs : List (I × O)) :
    work ((j,a)::xs) i = work xs i + if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [work,view,h]

theorem absent {i} (m : ¬ Hits i xs) : work xs i = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨j,b⟩ := e
    rw [cons,ih (fun h => m (hit.mpr (.inr h))),ite_eq_right (fun h => m (hit.mpr (.inl h)))]

theorem union (law : Laws f) (x : Run f s xs t) (y : Run f s ys u) :
    ∃ rs qs v, Run f u rs v ∧ Run f t qs v ∧
      Shuffle (ys ++ rs) (xs ++ qs) ∧
      rs.length ≤ xs.length ∧ ∀ i, work (ys ++ rs) i = max (work xs i) (work ys i) := by
  induction y generalizing xs t with
  | nil =>
    exact ⟨xs,[],_,x,.nil _,by simp; exact .refl _,Nat.le_refl _,fun i => by
      rw [List.nil_append,show work ([] : List (I × O)) i = 0 from rfl,Nat.max_zero]⟩
  | @cons s j b w ys u h _ ih =>
    by_cases m : Hits j xs
    · obtain ⟨ps,r,q⟩ := front law h x m
      obtain ⟨rs,qs,v,p,a,z,len,l⟩ := ih r
      refine ⟨rs,qs,v,p,a,.trans (.cons _ z) (right (reverse q) qs),by have z := (perm q).length_eq; simp only [List.length_cons] at z; omega,?_⟩
      intro i
      have eq : work xs i = work ((j,b)::ps) i := congrArg List.length (same q i)
      rw [eq,List.cons_append,cons,cons,cons,l]
      omega
    obtain ⟨_,r,g⟩ := skip law h x m
    obtain ⟨rs,qs,v,p,a,z,len,l⟩ := ih r
    refine ⟨rs,(j,b)::qs,v,p,.cons g a,.trans (.cons _ z) (postpone m qs),len,?_⟩
    intro i
    rw [List.cons_append,cons,cons,l]
    by_cases e : i = j
    · subst i; rw [absent m]; omega
    simp [e]

variable (see : O → Option V)

theorem paidOff {g : List I} : due (marks see) g xs = [] ↔
    ∀ i, g.count i ≤ (out see i xs).length := by
  refine ⟨fun p => HelmContract.enough see p,?_⟩
  intro h
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i
  rw [← List.count_eq_zero,counts,Nat.sub_eq_zero_of_le (h i)]

theorem merge (law : Laws f) {g h k : List I} {m n}
    (unionGoal : ∀ i, k.count i = max (g.count i) (h.count i))
    (x : solve f (marks see) m s g = some (xs,t))
    (y : solve f (marks see) n s h = some (ys,u)) :
    ∃ zs v, solve f (marks see) (m+n) s k = some (zs,v) ∧
      ∀ i, work zs i = max (work xs i) (work ys i) := by
  obtain ⟨a,l,_⟩ := least law x
  obtain ⟨b,r,_⟩ := least law y
  obtain ⟨rs,qs,v,p,_,sh,len,price⟩ := union law a.1 b.1
  have cover : Covers f (marks see) s k (ys ++ rs) v := by
    refine ⟨append b.1 p,(paidOff see).mpr ?_⟩
    intro i
    rw [unionGoal,Nat.max_le]
    constructor
    · have size := (paidOff see).mp a.2 i
      rw [out,same sh i]
      simp only [out,view,List.filterMap_append,List.length_append] at size ⊢
      omega
    have size := (paidOff see).mp b.2 i
    simp only [out,view,List.filterMap_append,List.length_append] at size ⊢
    omega
  obtain ⟨zs,u',e⟩ := complete law cover (n:=m+n) (by rw [List.length_append]; omega)
  have small {j : List I} {ls t' k'} (ok : solve f (marks see) k' s j = some (ls,t'))
      (le : ∀ i, j.count i ≤ k.count i) (i) : work ls i ≤ work zs i := by
    have cc := (least law e).1
    obtain ⟨ps,_,_,eq⟩ := factor law ok (u:=u') (ys:=zs)
      ⟨cc.1,(paidOff see).mpr fun i => Nat.le_trans (le i) ((paidOff see).mp cc.2 i)⟩
    rw [work,work,eq,List.length_append]; omega
  obtain ⟨ps,_,_,eq⟩ := factor law e cover
  refine ⟨_,_,e,fun i => Nat.le_antisymm ?_ (Nat.max_le.mpr
    ⟨small x (fun j => by rw [unionGoal]; omega) i,small y (fun j => by rw [unionGoal]; omega) i⟩)⟩
  rw [← price,work,work,eq,List.length_append]; omega

end Koto.HelmShare
