import Joint

/-! The issued handoff between the two scoreboards. Each receiver record
    is compatible with only two answers, yet the sender needs three symbols. -/
namespace Triangle
open Koto.Port.Cut.Handoff
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem width : views.lower (List.finRange _) = 2 := by decide +kernel

theorem capacity : (Transfer.solution sites).map Prod.fst = some 3 := by decide +kernel

theorem necessary (g : Fin 6 → Nat) : ¬ views.Fits 2 g := by
  intro two
  have h := capacity
  cases e : Transfer.solution sites with
  | none => simp [e] at h
  | some entry =>
    have bound := (optimalMessage e).2.1 2 g two
    simp [e] at h
    omega

/-- Before either worker needs a message, the owner can discard its
    report scratch space after recording the local lookup result. -/
theorem sufficient : ∃ f, views.Fits 3 f ∧ views.Coarsest f ∧
    ∀ x, Transfer.deliver sites f (fun s => (s.machine x).bank) = some (views.target x) := by
  have h : (Transfer.solution sites).map (fun (k,f) =>
      (k,views.least (List.finRange _) f)) = some (3,true) := by decide +kernel
  cases e : Transfer.solution sites with
  | none => simp [e] at h
  | some entry =>
    obtain ⟨k,f⟩ := entry
    simp [e] at h
    obtain ⟨rfl,small⟩ := h
    have ok := (optimalMessage e).1
    exact ⟨f,ok,(views.least_iff List.mem_finRange ok.2).mp small,delivered e⟩

#print axioms width
#print axioms capacity
#print axioms necessary
#print axioms sufficient
end Triangle
