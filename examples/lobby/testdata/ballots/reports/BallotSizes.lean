import Lanes
import Ballot

/-! Report sizes for the compiled eight-desk ballot. -/
namespace Koto.BallotReportSizes

open Link Link.Buffered Link.Buffered.Resize Link.Buffered.Resize.Reports
open BallotReports ResizeCertificate

def sender (receiver : Fin 8) : Fin 8 := ⟨(receiver.val + 7) % 8, by omega⟩

private def asks (widths : List Nat) : List (Fin 8 × Fin 8 × Nat) :=
  (List.finRange 8).flatMap fun b => widths.map fun k => (sender b,b,k)

def table (widths : List Nat) : List (Entry 8) :=
  (asks widths).map fun (a,b,k) => requirement (published (a,b)) (old (a,b)) k

theorem wellFormed (widths : List Nat) : WellFormed (table widths) (fun i => ceiling[i]) := by
  simpa only [table,questions,monitorMatches] using
    generated_wellFormed old base (fun i => ceiling[i]) cut history (asks widths)

theorem lane (b : Fin 8) (k : Nat) (lower : Fin 8 → Nat) (credible : ∀ i, lower i ≤ ceiling[i]) :
    Authorized old (onRoute old (sender b,b) k) cut base lower ↔ 5 ≤ k ∨ 10-k ≤ lower b := by
  have data : ∀ b : Fin 8, old (sender b,b) = 5 ∧ published (sender b,b) =
      ⟨(List.range 5).map (fun w => some [(b,10-w)]),none⟩ := by decide
  rw [oneWidth lower credible, (data b).1,(data b).2]
  by_cases small : k < 5
  · have hit : (List.range 5)[k]? = some k := by simp [small]
    simp [Monitor.accepts,Monitor.pending,permits,hit,Nat.le_of_lt small,Nat.not_le_of_gt small]
  · simp [Monitor.accepts,Monitor.pending,permits,Nat.le_of_not_gt small]

/-- Every larger width has the same unconditional answer as five slots. -/
def allWidths := table [0,1,2,3,4,5]
def oneSlot := table [1]

theorem five_thresholds : ∀ i : Fin 8, levels allWidths i = [10,9,8,7,6] := by decide
theorem one_threshold : ∀ i : Fin 8, levels oneSlot i = [9] := by decide

theorem read_count (i : Fin 8) (x : Nat) :
    ordinal (levels allWidths i).reverse x = min 5 (x-5) ∧
    ordinal (levels oneSlot i) x = (if 9 ≤ x then 1 else 0) := by
  rw [five_thresholds,one_threshold]
  exact ⟨ordinal_interval 5 5 x,by simp [ordinal]⟩

theorem fixed_layout (lower : Fin 8 → Nat) (credible : ∀ i, lower i ≤ ceiling[i]) :
    Authorized old proposed cut base lower ↔ ∀ i : Fin 8, 9 ≤ lower i := by
  have rows : requirements = (List.finRange 8).map (fun i => [(i,9)]) := by decide
  rw [everyAuthorization lower credible,rows]
  simp [permits]

/-- These are the actual commitment counts attained by the canonical message. -/
theorem wire_classes (i : Fin 8) (k : Nat) :
    ((∃ x, x ≤ ceiling[i] ∧ phase (levels allWidths i) x = k) ↔ k = 0 ∨ (6 ≤ k ∧ k ≤ 10)) ∧
    ((∃ x, x ≤ ceiling[i] ∧ phase (levels oneSlot i) x = k) ↔ k = 0 ∨ k = 9) := by
  have cap : ∀ j : Fin 8, ceiling[j] = 12 := by decide
  rw [cap i,five_thresholds,one_threshold]
  constructor <;> constructor
  · rintro ⟨x,_,rfl⟩
    have h := phase_value [10,9,8,7,6] x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · intro symbol
    refine ⟨k,by omega,phase_fixed ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · rintro ⟨x,_,rfl⟩
    simpa using phase_value [9] x
  · intro symbol
    exact ⟨k,by omega,phase_fixed (by simpa using symbol)⟩

theorem local_memory (i : Fin 8) (x y : Nat) (hx : x ≤ 12) (hy : y ≤ 12) :
    ((∀ d, x+d ≤ 12 → y+d ≤ 12 → phase (levels allWidths i) (x+d) = phase (levels allWidths i) (y+d))
      ↔ min x 10 = min y 10) ∧
    ((∀ d, x+d ≤ 12 → y+d ≤ 12 → phase (levels oneSlot i) (x+d) = phase (levels oneSlot i) (y+d))
      ↔ min x 9 = min y 9) := by
  rw [five_thresholds,one_threshold]
  exact ⟨future_iff _ 10 12 x y (by decide) (by intro t h; simp at h; omega) (by decide) hx hy,
    future_iff [9] 9 12 x y (by decide) (by intro t h; simp at h; omega)
      (by decide) hx hy⟩

/-- One desk and the seven others can each be too little evidence for the
    proposed layout. Their merged reports allow all eight changes. -/
theorem divided_layout :
    let x := solo (0 : Fin 8) 9
    let y (i : Fin 8) := if i = 0 then 0 else 9
    ¬ Authorized old proposed cut base x ∧ ¬ Authorized old proposed cut base y ∧
      Authorized old proposed cut base (merge x y) := by
  dsimp only
  rw [everyAuthorization _ (by decide),everyAuthorization _ (by decide),everyAuthorization _ (by decide)]
  decide

theorem attainable (lower : Fin 8 → Nat) (credible : ∀ i, lower i ≤ ceiling[i]) :
    ∀ i : Fin 8, ∃ p : List Turn, p.IsPrefix (history 0) ∧ (localWord i p).length = lower i := by
  obtain ⟨_,late⟩ := checked_schedule (replay 0)
  apply reports_on_one_run late.path late.stopped history replay
  intro i
  have zero : ∀ i : Fin 8, base i = 0 := by decide
  have eq := maximumChecked i
  simp only [Reports.positions, zero, Nat.zero_add] at eq
  exact eq ▸ credible i

#print axioms lane
#print axioms wire_classes
#print axioms wellFormed
#print axioms local_memory
#print axioms fixed_layout
#print axioms read_count
#print axioms divided_layout
#print axioms attainable

end Koto.BallotReportSizes
