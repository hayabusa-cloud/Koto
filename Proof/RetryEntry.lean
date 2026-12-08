import Proof.RetryPolicy

/-! A worker inherits the guarantee at its entry state. Other components of
    the supplied policy may admit unbounded retries. -/
namespace Koto.RetryPolicy

theorem Path.append (first : Path moves x len cost y) (tail : Path moves y n k z) :
    Path moves x (len+n) (cost+k) z := by
  induction first with
  | stop => simpa using tail
  | next edge _ ih => simpa [Nat.succ_add,Nat.add_assoc] using Path.next edge (ih tail)

private def Reached (g : Graph n) (x y : Fin n) := ∃ len cost, Path (edges g) x len cost y

private def Closed (g : Graph n) (seen : List (Fin n)) :=
  ∀ ⦃x c y⦄, x ∈ seen → edges g x c y → y ∈ seen

private def nextState (g : Graph n) (seen : List (Fin n)) : Option (Fin n) :=
  seen.findSome? fun x => ((g x).find? fun e => e.2 ∉ seen).map Prod.snd

private theorem new_state (picked : nextState g seen = some y) :
    ∃ x ∈ seen, ∃ c, edges g x c y ∧ y ∉ seen := by
  obtain ⟨x,inside,found⟩ := List.exists_of_findSome?_eq_some picked
  obtain ⟨⟨c,y⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  have fresh := List.find?_some (p := fun e : Nat × Fin _ => decide (e.2 ∉ seen)) hit
  exact ⟨x,inside,c,List.mem_of_find?_eq_some hit,of_decide_eq_true fresh⟩

private theorem all_seen (done : nextState g seen = none) : Closed g seen := by
  intro x c y inside edge
  have atX := (List.findSome?_eq_none_iff.mp done) x inside
  have found := (List.find?_eq_none.mp (Option.map_eq_none_iff.mp atX)) (c,y) edge
  simpa using found

private def visit (g : Graph n) : Nat → List (Fin n) → List (Fin n)
  | 0, seen => seen
  | k+1, seen => match nextState g seen with
    | none => seen
    | some y => visit g k (y::seen)

private theorem visit_spec (g : Graph n) (entry : Fin n) (k : Nat) (seen : List (Fin n))
    (unique : seen.Nodup) (room : n ≤ k + seen.length) (known : ∀ x ∈ seen, Reached g entry x) :
    seen ⊆ visit g k seen ∧ (∀ x ∈ visit g k seen, Reached g entry x) ∧ Closed g (visit g k seen) := by
  induction k generalizing seen with
  | zero =>
    simp only [visit]
    refine ⟨fun _ h => h,known,?_⟩
    intro x c y _ _
    apply Classical.byContradiction
    intro missing
    have distinct := List.nodup_cons.mpr ⟨missing,unique⟩
    have size := distinct.length_le_of_subset (l₂ := List.finRange n) (fun v _ => List.mem_finRange v)
    simp only [List.length_finRange,List.length_cons] at size
    omega
  | succ k ih =>
    cases picked : nextState g seen with
    | none => simpa [visit,picked] using And.intro (List.Subset.refl seen) ⟨known,all_seen picked⟩
    | some y =>
      obtain ⟨x,inside,c,edge,fresh⟩ := new_state picked
      obtain ⟨_,_,pre⟩ := known x inside
      have reached : Reached g entry y := ⟨_,_,pre.append (.next edge .stop)⟩
      have extended : ∀ v ∈ y::seen, Reached g entry v := by
        intro v mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact reached
        · exact known _ old
      obtain ⟨sub,reach,closed⟩ := ih (y::seen) (List.nodup_cons.mpr ⟨fresh,unique⟩)
        (by simp only [List.length_cons]; omega) extended
      simpa only [visit,picked] using And.intro ((List.subset_cons_self y seen).trans sub) ⟨reach,closed⟩

private def restrictTo (g : Graph n) (seen : List (Fin n)) : Graph n :=
  fun x => if x ∈ seen then g x else []

private theorem original {g : Graph n} {seen : List (Fin n)} :
    ∀ ⦃x c y⦄, edges (restrictTo g seen) x c y → edges g x c y := by
  intro x c y edge
  by_cases inside : x ∈ seen <;> simp_all [edges,restrictTo]

private theorem restrict_path (closed : Closed g seen) (p : Path (edges g) x len cost y)
    (inside : x ∈ seen) : Path (edges (restrictTo g seen)) x len cost y := by
  induction p with
  | stop => exact .stop
  | next edge _ ih =>
    exact .next (by simpa [edges,restrictTo,inside] using edge) (ih (closed inside edge))

/-- Greatest possible charge from this entry. An unbounded reachable
    component yields none. Unreachable components do not affect the result. -/
def allowance? (g : Graph n) (entry : Fin n) : Option Nat :=
  let seen := visit g n [entry]
  (infer (restrictTo g seen)).map fun h => h[entry]

theorem within_iff (g : Graph n) (entry : Fin n) (credit : Nat) :
    (allowance? g entry).any (· ≤ credit) = true ↔
      ∀ ⦃len cost y⦄, Path (edges g) entry len cost y → cost ≤ credit := by
  let seen := visit g n [entry]
  obtain ⟨sub,known,closed⟩ := visit_spec g entry n [entry] (by simp) (by simp) (by
    intro x mem
    have eq := List.mem_singleton.mp mem
    subst x
    exact ⟨0,0,.stop⟩)
  have start : entry ∈ seen := sub List.mem_cons_self
  change ((infer (restrictTo g seen)).map (fun h => h[entry])).any _ = true ↔ _
  cases solved : infer (restrictTo g seen) with
  | some h =>
    simp only [Option.map_some,Option.any_some,decide_eq_true_eq]
    have e := (infer_iff _ _).mp solved
    obtain ⟨_,_,best⟩ := e.attainable entry
    exact ⟨fun enough _ _ _ path => Nat.le_trans (e.bound (restrict_path closed path start)) enough,
      fun bound => bound (best.include original)⟩
  | none =>
    constructor
    · intro bad; contradiction
    intro bound
    obtain ⟨x,unbounded⟩ := (unbounded_iff _).mp solved
    obtain ⟨len,cost,y,path,large⟩ := unbounded credit
    by_cases inside : x ∈ seen
    · obtain ⟨_,_,pre⟩ := known x inside
      have costBound := bound (pre.append (path.include original))
      omega
    · cases path with
      | stop => omega
      | next edge _ => simp [edges,restrictTo,inside] at edge

end Koto.RetryPolicy
