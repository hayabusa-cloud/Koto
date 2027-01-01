import MastCover

/-! Sharp arity. A nullable one-hot probe admits all smaller fibers.
The forbidden sets need not be detected by a pairwise conflict graph. -/
namespace Koto.MastLimit
open MastCover MastCut

variable (d : Nat)

def probe (d : Nat) : Task (Fin d) (Option (Fin d)) Bool Unit :=
  ⟨fun _ _ => (),fun x e => decide (some x = e)⟩

theorem allRows :
    Shortage (probe d) (fun _ => ()) d () := by
  let l := List.finRange d
  let es := none :: l.map some
  have nd : es.Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, List.pairwise_map.mpr ?_⟩
    exact List.Pairwise.imp (fun ne eq => ne (Option.some.inj eq)) (List.nodup_finRange d)
  refine ⟨l,es,by simp [l],by simp [l,es],fun _ _ => rfl,?_⟩
  refine List.Pairwise.imp ?_ nd
  intro i j ne eq
  have same (a : Fin d) := List.map_inj_left.mp eq a (List.mem_finRange _)
  cases i with
  | some a =>
    have h := same a
    simp [probe] at h
    exact ne h
  | none =>
    cases j with
    | none => exact ne rfl
    | some b =>
      have h := same b
      simp [probe] at h

theorem fewer (xs : List (Fin d)) (es : List (Option (Fin d)))
    (p : Apart (probe d).here xs es) : es.length ≤ xs.length + 1 := by
  let col := column (probe d).here xs
  have nd : (es.map col).Nodup := List.pairwise_map.mpr p
  have sub : es.map col ⊆ (none::xs.map some).map col := by
    intro y m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    cases e with
    | none => exact List.mem_map.mpr ⟨none,.head _,rfl⟩
    | some i =>
      by_cases b : i ∈ xs
      · exact List.mem_map.mpr ⟨some i,by simp [b],rfl⟩
      refine List.mem_map.mpr ⟨none,.head _,List.map_inj_left.mpr ?_⟩
      intro j mj
      have n : j ≠ i := fun eq => b (eq ▸ mj)
      simp [probe,n]
  simpa using nd.length_le_of_subset sub

theorem tight :
    ¬ Fits (probe d) (fun _ => ()) (Fin d) ∧
      ∀ xs es, es.length = d+1 → Apart (probe d).here xs es → d ≤ xs.length := by
  refine ⟨fun h => excludes _ _ d _ (allRows d) h.2,?_⟩
  intro xs es n p
  have := fewer d xs es p
  omega

end Koto.MastLimit
