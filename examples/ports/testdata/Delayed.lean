import Changed
import Overlap

/-! The issued table for both rules, with both old symbols still in flight. -/
namespace Delayed
open Koto.Port.Cut.Handoff
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

/-- The last four rows cover old deliveries. Preserve wire names 0
    and 1 for Blue and Scout, whatever names the search assigned. -/
def old (g : Fin 8 → Nat) (i : Nat) := if i = 0 then g 4 else g 6
def restore (g : Fin 8 → Nat) := Overlap.rename (old g) 2 ∘ g

theorem restored {k g} (ok : views.Fits k g) :
    views.Fits k (restore g) ∧
    restore g 4 = 0 ∧ restore g 5 = 0 ∧ restore g 6 = 1 ∧ restore g 7 = 1 := by
  have distinct : g 4 ≠ g 6 := by
    intro same
    have eq := ok.2.2 4 6 (by decide +kernel) same
    exact (by decide +kernel : views.target 4 ≠ views.target 6) eq
  have bound : ∀ i < 2, old g i < k := by
    intro i _
    unfold old
    split <;> exact ok.1 _
  have separate : ∀ i < 2, ∀ j < 2, old g i = old g j → i = j := by
    unfold old
    grind
  obtain ⟨fit,inj,fix⟩ := Overlap.aligned (old g) bound separate
  have valid : views.Fits k (restore g) :=
    ⟨fun x => fit _ (ok.1 _),fun x y h => congrArg (Overlap.rename (old g) 2) (ok.2.1 x y h),
      fun x y h eq => ok.2.2 _ _ h (inj _ _ eq)⟩
  have l : restore g 4 = 0 := fix 0 (by decide)
  have r : restore g 6 = 1 := fix 1 (by decide)
  exact ⟨valid,l,(valid.2.1 5 4 (by decide +kernel)).trans l,
    r,(valid.2.1 7 6 (by decide +kernel)).trans r⟩

theorem capacity : (Transfer.solution sites).map Prod.fst = some 4 := by decide +kernel

/-- Every minimum found by the solver can keep the old names and
    decode all eight turns directly from the local machines. -/
theorem delivery : ∃ g, Transfer.solution sites = some (4,g) ∧
    (∀ m f, views.Fits m f → 4 ≤ m) ∧
    (∀ x, Transfer.deliver sites (restore g) (fun s => (s.machine x).bank) =
      some (views.target x)) := by
  have total := capacity
  cases eq : Transfer.solution sites with
  | none => simp [eq] at total
  | some pair =>
    obtain ⟨k,g⟩ := pair
    simp [eq] at total
    subst k
    obtain ⟨fit,least,_⟩ := optimalMessage eq
    refine ⟨g,rfl,least,fun x => ?_⟩
    unfold Transfer.deliver
    rw [Transfer.captured sites population]
    exact views.deliver List.mem_finRange (restored fit).1.2 x

#print axioms capacity
#print axioms restored
#print axioms delivery
end Delayed
