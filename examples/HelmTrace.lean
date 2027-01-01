import HelmHead

/-! Trace comparison preserves the full ordered labels at each site,
including internal communications and continuation-dependent outputs. -/
namespace Koto.HelmTrace
open HelmHead
variable {I O S : Type}

inductive Shuffle : List (I × O) → List (I × O) → Prop where
  | refl (xs) : Shuffle xs xs
  | cons {xs ys} (x) : Shuffle xs ys → Shuffle (x::xs) (x::ys)
  | swap {i j : I} {a b : O} {xs} : i ≠ j → Shuffle ((i,a)::(j,b)::xs) ((j,b)::(i,a)::xs)
  | trans {xs ys zs} : Shuffle xs ys → Shuffle ys zs → Shuffle xs zs

variable {f : Code I O S} {s t u : S} {i : I} {a : O} {xs ys : List (I × O)}

theorem perm (e : Shuffle xs ys) : xs.Perm ys := by
  induction e with
  | refl => exact .refl _
  | cons x _ ih => exact .cons x ih
  | swap => exact .swap _ _ _
  | trans _ _ l r => exact l.trans r

/-- The other schedule need not be fair or maximal. -/
theorem front (law : Laws f) (g : f s i = .fire a t) (e : Run f s xs u) (m : Hits i xs) :
    ∃ ys, Run f t ys u ∧ Shuffle xs ((i,a)::ys) := by
  induction e generalizing t with
  | nil => simp [Hits] at m
  | @cons s j b v xs w h r ih =>
    by_cases eq : i = j
    · subst j
      rw [g] at h
      cases h
      exact ⟨xs,r,.refl _⟩
    obtain ⟨z,p,q⟩ := law.square eq g h
    obtain ⟨ys,k,bub⟩ := ih p ((hit.mp m).resolve_left eq)
    exact ⟨(j,b)::ys,.cons q k,.trans (.cons _ bub) (.swap (Ne.symm eq))⟩

theorem skip (law : Laws f) (g : f s i = .fire a t) (e : Run f s xs u) (m : ¬ Hits i xs) :
    ∃ v, Run f t xs v ∧ f u i = .fire a v := by
  induction e generalizing t with
  | nil => exact ⟨_,.nil _,g⟩
  | cons h _ ih =>
    obtain ⟨_,p,q⟩ := law.square (fun e => m (hit.mpr (.inl e))) g h
    obtain ⟨_,r,k⟩ := ih p (fun z => m (hit.mpr (.inr z)))
    exact ⟨_,.cons q r,k⟩

variable [DecidableEq I]

def view (i : I) (xs : List (I × O)) := xs.filterMap fun e => if i = e.1 then some e.2 else none

theorem same (e : Shuffle xs ys) (i : I) : view i xs = view i ys := by
  induction e with
  | refl => rfl
  | cons _ _ ih => simp only [view,List.filterMap_cons] at *; rw [ih]
  | @swap j k a b xs ne =>
    by_cases h : i = j
    · subst i
      simp [view,ne]
    by_cases p : i = k <;> simp [view,h,p,Ne.symm ne]
  | trans _ _ l r => exact l.trans r

def pay (mark : O → Bool) (g : List I) (e : I × O) :=
  if mark e.2 then g.erase e.1 else g

def due (mark : O → Bool) (g : List I) (xs : List (I × O)) := xs.foldl (pay mark) g

variable {mark : O → Bool} {g : List I}

theorem paid (e : Shuffle xs ys) : due mark g xs = due mark g ys := by
  induction e generalizing g with
  | refl => rfl
  | cons _ _ ih => exact ih
  | @swap i j a b xs _ =>
    cases ha : mark a <;> cases hb : mark b <;> simp [due,pay,ha,hb,List.erase_comm i j]
  | trans _ _ l r => exact l.trans r

theorem keep (i : I) (xs : List (I × O)) (m : i ∈ g) (h : ¬ Hits i xs) :
    i ∈ due mark g xs := by
  induction xs generalizing g with
  | nil => exact m
  | cons e xs ih =>
    obtain ⟨j,b⟩ := e
    have ne : i ≠ j := fun eq => h (hit.mpr (.inl eq))
    apply ih (g:=pay mark g (j,b)) _ (fun e => h (hit.mpr (.inr e)))
    simp [pay]
    split
    · exact (List.mem_erase_of_ne ne).mpr m
    exact m

theorem must (d : due mark g xs = []) (m : i ∈ g) : Hits i xs := by
  apply Classical.byContradiction
  intro h
  have := keep (mark:=mark) i xs m h
  rw [d] at this
  contradiction

end Koto.HelmTrace
