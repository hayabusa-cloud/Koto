import Reports

/-! Storage and packet costs need not be jointly attainable. The original
    move is public, but the later sender may have retained only the lane. -/
open Koto Koto.Port Koto.Port.Cut Koto.Port.Cut.Handoff

namespace Scoreboard

def waiting := afterCompletions score.base [a,b]

theorem waiting_reachable : ∀ x, run loans (start endpoint)
    (startTurn x ++ [.host (.cqe a false), .host (.cqe b false)]) =
    some (rebind (localAt score x) waiting) := by decide +kernel

def ready (x : Fin 6) : Fin 2 := ⟨x.val % 2,by omega⟩
def lane (x : Fin 6) : Fin 3 := move x + ⟨(ready x).val, Nat.lt_succ_of_lt (ready x).isLt⟩

def view (done) := label score (xs := List.finRange 6) List.mem_finRange loans waiting done

set_option maxHeartbeats 8000000 in
theorem visible : ∀ x, (view [] x).val = (move x).val ∧ (view [c] x).val = x.val :=
  by decide +kernel

def Late {R : Type} (f : Fin 6 → R) :=
  Update.Works score (xs := List.finRange 6) List.mem_finRange loans waiting [c] [c] f

theorem late_iff {R : Type} (f : Fin 6 → R) :
    Late f ↔ ∀ x y, move x = move y → f x = f y → x = y := by
  rw [Late, ← Archive.full_iff, Archive.final_iff]
  change (∀ x y, view [] x = view [] y → f x = f y → view [c] x = view [c] y) ↔ _
  simp only [Fin.ext_iff, (visible _).1, (visible _).2]

theorem encodings : Late lane ∧ Late ready := by
  rw [late_iff, late_iff]
  decide

/-- No extra tag is needed if a packet can name the lane. -/
theorem no_tag : Archive.cost score (xs := List.finRange 6) List.mem_finRange loans waiting [c] lane = 1 := by
  obtain ⟨_,low⟩ := Archive.minimum score (xs := List.finRange 6) List.mem_finRange loans waiting [c] lane
  have one := low 1 silent ((Archive.full_iff ..).mpr <| (late_iff _).mpr fun x y moveEq same =>
    (late_iff lane).mp encodings.1 x y moveEq (congrArg Prod.fst same))
  have positive := (Archive.tag score (xs := List.finRange 6) List.mem_finRange loans waiting [c] lane 0).isLt
  omega

/-- With no tag, each of the three moves requires a different pair
    of lanes to have different symbols. All three symbols are needed. -/
theorem lane_bound {n} (encode : Fin 3 → Fin n) (ok : Late (encode ∘ lane)) : 3 ≤ n := by
  have sep := (late_iff _).mp ok
  have ab : encode 0 ≠ encode 1 := fun eq => absurd (sep 0 1 rfl eq) (by decide)
  have bc : encode 1 ≠ encode 2 := fun eq => absurd (sep 2 3 rfl eq) (by decide)
  have ca : encode 2 ≠ encode 0 := fun eq => absurd (sep 4 5 rfl eq) (by decide)
  have distinct : [encode 0,encode 1,encode 2].Nodup := by
    simp [ab,bc,Ne.symm ca]
  simpa using distinct.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)

/-- Keeping the ready bit allows two symbols, the absolute minimum
    even if the sender still has the whole turn. -/
theorem bit_bound {n} (f : Fin 6 → Fin n) (ok : Late f) : 2 ≤ n := by
  have ne : f 0 ≠ f 1 := fun eq => absurd ((late_iff _).mp ok 0 1 rfl eq) (by decide)
  have distinct : [f 0,f 1].Nodup := by simp [ne]
  simpa using distinct.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)

/-- Exact joint costs. The sender loses the original turn and retains
    the lane plus a tag. Only the packet goes to the worker. -/
theorem frontier (tags packets : Nat) :
    (∃ save : Fin 6 → Fin tags, ∃ emit : Fin 3 × Fin tags → Fin packets,
      Late (fun x => emit (lane x,save x))) ↔
    1 ≤ tags ∧ 2 ≤ packets ∧ (2 ≤ tags ∨ 3 ≤ packets) := by
  constructor
  · rintro ⟨save,emit,ok⟩
    have pos := (save 0).isLt
    refine ⟨by omega,bit_bound _ ok,?_⟩
    by_cases h : 2 ≤ tags
    · exact .inl h
    · right
      have unique (x) : save x = save 0 := Fin.ext (by have := (save x).isLt; omega)
      apply lane_bound (fun k => emit (k,save 0))
      simpa only [Function.comp_def,unique] using ok
  · rintro ⟨pos,two,tag | packet⟩
    · refine ⟨fun x => (ready x).castLE tag,
        fun pair => ⟨pair.2.val % 2,by omega⟩,(late_iff _).mpr ?_⟩
      intro x y same eq
      apply (late_iff ready).mp encodings.2 x y same
      simpa [Fin.ext_iff, Nat.mod_eq_of_lt (ready x).isLt,
        Nat.mod_eq_of_lt (ready y).isLt] using eq
    · refine ⟨fun _ => ⟨0,pos⟩,fun pair => pair.1.castLE packet,(late_iff _).mpr ?_⟩
      intro x y same eq
      exact (late_iff lane).mp encodings.1 x y same (by simpa [Fin.ext_iff] using eq)

#print axioms waiting_reachable
#print axioms visible
#print axioms encodings
#print axioms no_tag
#print axioms lane_bound
#print axioms bit_bound
#print axioms frontier

end Scoreboard
