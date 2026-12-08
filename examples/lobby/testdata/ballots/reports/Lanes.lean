import Alphabet

namespace Koto.BallotReports

open Link Link.Buffered Link.Buffered.Resize Link.Buffered.Resize.Reports
open Lifetime.Causal (Below)

private theorem sparse_member {row ceiling : Fin n → Nat} {i k} :
    (i,k) ∈ sparse ceiling row → row i < ceiling i ∧ k = row i + 1 := by
  intro mem
  obtain ⟨j,_,hit⟩ := List.mem_filterMap.mp mem
  split at hit
  next small => cases hit; exact ⟨small,rfl⟩
  next => contradiction

private theorem generated_entry (old : Capacity) (base ceiling : Fin n → Nat) (s : Room n)
    (w : List Turn) (a b : Fin n) (k : Nat) :
    ∃ row : Option (Fin n → Nat), requirement (buildMonitor old base ceiling s w a b) (old (a,b)) k =
      row.map (sparse ceiling) := by
  let depth := (limits old a b (visits old s w)).minimum
  let bad (k : Nat) := lastWhere old base s w fun z => decide (k < (z.queues (a,b)).length)
  by_cases small : k ≤ old (a,b)
  · by_cases inside : k < depth
    · refine ⟨bad k,?_⟩
      have hit : (List.range depth)[k]? = some k := by simp [inside]
      simp only [requirement,small,↓reduceIte]
      change (((List.range depth).map (fun j => (bad j).map (sparse ceiling)))[k]?).join = _
      simp [hit]
    · refine ⟨none,?_⟩
      simp only [requirement,small,↓reduceIte]
      have outside : (buildMonitor old base ceiling s w a b).depths[k]? = none := by
        apply List.getElem?_eq_none
        simpa [depth,buildMonitor] using Nat.le_of_not_gt inside
      simp [outside]
  · exact ⟨lastWhere old base s w (fun z => waitingAt old z a b),by simp [requirement,small]; rfl⟩

/-- Any finite subscription may repeat a question or select just one width. -/
def questions (old : Capacity) (base ceiling : Fin n → Nat) (s : Room n)
    (history : Fin n → List Turn) (asks : List (Fin n × Fin n × Nat)) : List (Entry n) :=
  asks.map fun (a,b,k) => requirement (buildMonitor old base ceiling s (history b) a b) (old (a,b)) k

theorem generated_wellFormed (old : Capacity) (base ceiling : Fin n → Nat) (s : Room n)
    (history : Fin n → List Turn) (asks : List (Fin n × Fin n × Nat)) :
    WellFormed (questions old base ceiling s history asks) ceiling := by
  intro c member i t hit
  obtain ⟨⟨a,b,k⟩,_,eq⟩ := List.mem_map.mp member
  obtain ⟨row,form⟩ := generated_entry old base ceiling s (history b) a b k
  change requirement _ _ _ = some c at eq
  rw [form] at eq
  cases row with
  | none => contradiction
  | some row =>
    obtain rfl : sparse ceiling row = c := Option.some.inj eq
    obtain ⟨bounded,rfl⟩ := sparse_member hit
    exact ⟨by omega,bounded,fun u mem => (sparse_member mem).2⟩

theorem one_answer {old} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base ceiling lower : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (credible : Below lower ceiling) (a b : Fin n) (k : Nat) :
    Authorized old (onRoute old (a,b) k) s base lower ↔
      answer (requirement (buildMonitor old base ceiling s (history b) a b) (old (a,b)) k) lower = true := by
  obtain ⟨_,late⟩ := checked_schedule (ok b)
  have fits := run_fits reached (fun _ => Nat.zero_le _)
  rw [← answer_width _ (monitor_size late.path fits base ceiling a b).2]
  exact (one_width reached base ceiling lower history ok credible a b k).trans
    (accepts_iff late.path base ceiling lower credible a b k).symm

/-- At a single width, one of the reports suffices. At a whole layout,
    a different report may suffice for each directed lane. -/
theorem layout_merge {old} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base ceiling x y : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (hx : Below x ceiling) (hy : Below y ceiling) (next : Capacity) :
    Authorized old next s base (merge x y) ↔ ∀ a b : Fin n,
      Authorized old (onRoute old (a,b) (next (a,b))) s base x ∨
      Authorized old (onRoute old (a,b) (next (a,b))) s base y := by
  have both : Below (merge x y) ceiling := fun i => Nat.max_le.mpr ⟨hx i,hy i⟩
  rw [all_widths reached base ceiling (merge x y) history ok both next]
  apply forall_congr'; intro a
  apply forall_congr'; intro b
  rw [← one_width reached base ceiling _ history ok both a b]
  rw [one_answer reached base ceiling _ history ok both,one_answer reached base ceiling _ history ok hx,
    one_answer reached base ceiling _ history ok hy,answer_merge,Bool.or_eq_true]

/-- The worker may decode by route and width directly. Any exact such
    decoder separates the same local counts as the compiled subscription. -/
theorem source_separates {old} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base ceiling : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (asks : List (Fin n × Fin n × Nat)) {Message : Fin n → Type}
    (encode : (i : Fin n) → Nat → Message i)
    (decoder : (Fin n × Fin n × Nat) → ((i : Fin n) → Message i) → Prop)
    (correct : ∀ x, Below x ceiling → ∀ q ∈ asks,
      (decoder q (fun i => encode i (x i)) ↔ Authorized old (onRoute old (q.1,q.2.1) q.2.2) s base x))
    (i : Fin n) {x y : Nat} (hx : x ≤ ceiling i) (hy : y ≤ ceiling i) (eq : encode i x = encode i y) :
    phase (levels (questions old base ceiling s history asks) i) x =
      phase (levels (questions old base ceiling s history asks) i) y := by
  classical
  let entry (q : Fin n × Fin n × Nat) :=
    requirement (buildMonitor old base ceiling s (history q.2.1) q.1 q.2.1) (old (q.1,q.2.1)) q.2.2
  let read (e : Entry n) (m : (j : Fin n) → Message j) := decide (∃ q ∈ asks, entry q = e ∧ decoder q m)
  apply separates (generated_wellFormed old base ceiling s history asks) (encode := encode) (decode := read) _ i hx hy eq
  intro lower credible e mem
  apply Bool.eq_iff_iff.mpr
  simp only [read,decide_eq_true_eq]
  change e ∈ asks.map entry at mem
  have denotes (q) (h : q ∈ asks) := (correct lower credible q h).trans
    (one_answer reached base ceiling lower history ok credible q.1 q.2.1 q.2.2)
  constructor
  · rintro ⟨q,h,rfl,yes⟩; exact (denotes q h).mp yes
  · intro yes
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨q,h,rfl,(denotes q h).mpr yes⟩

private theorem count_prefix (f : α → Option β) (w : List α) (k : Nat)
    (h : k ≤ (w.filterMap f).length) : ∃ p : List α, p.IsPrefix w ∧ (p.filterMap f).length = k := by
  induction w generalizing k with
  | nil => exact ⟨[],⟨[],rfl⟩,by simpa using Nat.eq_zero_of_le_zero h |>.symm⟩
  | cons a w ih =>
    cases k with
    | zero => exact ⟨[],by simp,rfl⟩
    | succ k =>
      cases eq : f a with
      | none =>
        obtain ⟨p,⟨tail,word⟩,len⟩ := ih (k+1) (by simpa [eq] using h)
        exact ⟨a::p,⟨tail,by simp [word]⟩,by simpa [eq] using len⟩
      | some v =>
        obtain ⟨p,⟨tail,word⟩,len⟩ := ih k (by simpa [eq] using h)
        exact ⟨a::p,⟨tail,by simp [word]⟩,by simp [eq,len]⟩

/-- Desk reports can be sampled at different prefixes of one actual execution.
    At entry, every vector up to the certified per-desk maxima is attainable
    when each desk's delivery may be delayed independently. -/
theorem reports_on_one_run {old} {s done_ : Room n} (run : Run old s w done_) (stop : Stopped old done_)
    (history : Fin n → List Turn) (ok : ∀ i : Fin n, checks old i s (history i) = true)
    (lower : Fin n → Nat) (credible : ∀ i, lower i ≤ (localWord i (history i)).length) :
    ∀ i : Fin n, ∃ p : List Turn, p.IsPrefix w ∧ (localWord i p).length = lower i := by
  intro i
  obtain ⟨_,late⟩ := checked_schedule (ok i)
  have agree := (maximal_result run stop late.path late.stopped).2 i
  apply count_prefix (Turn.view i) w (lower i)
  change lower i ≤ (localWord i w).length
  simpa only [agree] using credible i

#print axioms generated_wellFormed
#print axioms source_separates
#print axioms one_answer
#print axioms layout_merge
#print axioms reports_on_one_run

end Koto.BallotReports
