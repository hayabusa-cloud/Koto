import HelmSolve

/-! Join two schedules without losing observations or adding a
barrier. Every action charged on the shorter residual already
belonged to the requested execution. -/
namespace Koto.HelmJoin
open HelmHead HelmTrace
variable {I O S : Type} {f : Code I O S} {s t u : S}
  {xs ys zs : List (I × O)}

theorem right (h : Shuffle xs ys) (zs) : Shuffle (xs ++ zs) (ys ++ zs) := by
  induction h with
  | refl => exact .refl _
  | cons _ _ ih => exact .cons _ ih
  | swap ne => exact .swap ne
  | trans _ _ l r => exact .trans l r

theorem left (xs) (h : Shuffle ys zs) : Shuffle (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact .cons _ ih

theorem postpone {i : I} {a : O} (m : ¬ Hits i xs) (ys : List (I × O)) :
    Shuffle ((i,a)::(xs ++ ys)) (xs ++ (i,a)::ys) := by
  induction xs with
  | nil => exact .refl _
  | cons e xs ih =>
    obtain ⟨j,b⟩ := e
    exact .trans (.swap (fun eq => m (hit.mpr (.inl eq))))
      (.cons _ (ih (fun g => m (hit.mpr (.inr g)))))

theorem reverse (h : Shuffle xs ys) : Shuffle ys xs := by
  induction h with
  | refl => exact .refl _
  | cons _ _ ih => exact .cons _ ih
  | swap ne => exact .swap (Ne.symm ne)
  | trans _ _ l r => exact .trans r l

theorem join (law : Laws f) (target : Run f s xs t) (actual : Run f s ys u) :
    ∃ rs qs v, Run f u rs v ∧ Run f t qs v ∧
      Shuffle (ys ++ rs) (xs ++ qs) ∧ rs.length ≤ xs.length := by
  induction actual generalizing xs t with
  | nil => exact ⟨xs,[],_,target,.nil _,by simp; exact .refl _,Nat.le_refl _⟩
  | @cons s j b w ys u h _ ih =>
    by_cases m : Hits j xs
    · obtain ⟨ps,r,q⟩ := front law h target m
      obtain ⟨rs,qs,v,p,a,z,l⟩ := ih r
      have len := (perm q).length_eq
      simp only [List.length_cons] at len
      exact ⟨rs,qs,v,p,a,.trans (.cons _ z) (right (reverse q) qs),by omega⟩
    obtain ⟨_,r,g⟩ := skip law h target m
    obtain ⟨rs,qs,v,p,a,z,l⟩ := ih r
    exact ⟨rs,(j,b)::qs,v,p,.cons g a,.trans (.cons _ z) (postpone m qs),l⟩

/-- An interval containing any outstanding first head discharges
at least one unit of remaining work. -/
theorem shrink (law : Laws f) {i a w} (step : f s i = .fire a w)
    (tail : Run f w xs t) (actual : Run f s ys u) (m : Hits i ys) :
    ∃ rs qs v, Run f u rs v ∧ Run f t qs v ∧
      Shuffle (ys ++ rs) ((i,a)::(xs ++ qs)) ∧ rs.length ≤ xs.length := by
  obtain ⟨ps,r,q⟩ := front law step actual m
  obtain ⟨rs,qs,v,p,b,z,l⟩ := join law tail r
  exact ⟨rs,qs,v,p,b,.trans (right q _) (.cons _ z),l⟩

end Koto.HelmJoin
