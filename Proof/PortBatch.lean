import Proof.PortMonitor

/-! Apply a positive number of identical events with one read of the
    original table. Reports in an uninterrupted block can be grouped
    when only the final state matters. -/
namespace Koto.Port.Cut.Handoff.Receipts

private def many (r : Capacity) (e : TrafficEvent) (n : Nat) :=
  (List.replicate n e).foldl Capacity.step r

private theorem more (r : Capacity) (e : TrafficEvent) (n : Nat) :
    many r e (n + 1) = many (r.step e) e n := by
  simp [many,List.replicate_succ]

private theorem send_ok (r : Capacity) (i n : Nat) :
    (many r (.send i) n).ok = r.ok := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [more,ih]; rfl

private theorem send_row {r : Capacity} (law : r.Lawful) (i n : Nat) (a : Mask) :
    (many r (.send i) (n+1)).row a =
      if a i then ⟨(r.row a).count + (n+1),union (r.row a).bits (single i)⟩ else r.row a := by
  induction n generalizing r with
  | zero => exact Capacity.row_add law i a
  | succ n ih =>
    rw [more,Capacity.step,ih (r.add_lawful law _),Capacity.row_add law]
    have fixed (b : Mask) : union (union b (single i)) (single i) = union b (single i) := by
      funext j; simp [union]
    cases eq : a i <;> simp [Cell.issue,fixed] <;> omega

private theorem report_ok (r : Capacity) (ms : Region) (n : Nat) :
    (many r (.retire ms) n).ok = true ↔ r.ok = true ∧ n ≤ r.atSet (group ms) := by
  induction n generalizing r with
  | zero => simp [many]
  | succ n ih =>
    have fixed : union (group ms) (group ms) = group ms := by funext i; simp [union]
    rw [more,ih]
    simp only [Capacity.step,Capacity.take,Bool.and_eq_true,decide_eq_true_eq,fixed,and_assoc]
    exact and_congr Iff.rfl (by omega)

/-- The smaller region is unchanged throughout the run. On reaching
    its count we must also use its support, including at equality. -/
def Cell.retireN (p q : Cell) (n : Nat) : Cell :=
  if q.count + n < p.count then ⟨p.count - n,p.bits⟩ else q

private theorem retire_more (p q : Cell) (n : Nat) :
    (p.retire q).retireN q n = p.retireN q (n+1) := by
  unfold Cell.retire
  split
  · simp only [Cell.retireN]
    split <;> split <;> first | rfl | omega | (congr 1; omega)
  · simp only [Cell.retireN]
    split <;> split <;> first | rfl | omega

private theorem report_row {r : Capacity} (law : r.Lawful) (ms : Region) (n : Nat)
    (ok : (many r (.retire ms) (n+1)).ok = true) (a : Mask) :
    (many r (.retire ms) (n+1)).row a =
      (r.row a).retireN (r.row (minus a (group ms))) (n+1) := by
  induction n generalizing r with
  | zero =>
    have pos := ((report_ok r ms 1).mp ok).2
    exact Capacity.row_take law pos a
  | succ n ih =>
    have pos : 0 < r.atSet (group ms) := by
      have := ((report_ok ..).mp ok).2
      omega
    have fixed : minus (minus a (group ms)) (group ms) = minus a (group ms) := by
      funext i; simp [minus,inter]
    rw [more,Capacity.step] at ok ⊢
    rw [ih (r.take_lawful law _ pos) ok,Capacity.row_take law pos,
      Capacity.row_take law pos,fixed]
    have stop (q : Cell) : q.retire q = q := by
      unfold Cell.retire
      split <;> first | rfl | omega
    rw [stop,retire_more]

namespace Layout

variable {l : Layout} {h : History} {t : Table}

/-- Take n identical events without reading an intermediate table. -/
def stepN (l : Layout) (t : Table) (e : TrafficEvent) (n : Nat) : Table :=
  if n = 0 then t else
  match e with
  | .send i => l.build t.ok fun j =>
    let p := t.read j
    if (l.region j).contains i then ⟨p.count + n,union p.bits (single i)⟩ else p
  | .retire ms =>
    match l.select ms with
    | none => ⟨false,[]⟩
    | some r =>
      let other := fun j => t.gather (r.inputs[j]?.getD [])
      l.build (t.ok && decide (n ≤ (t.read 0).count - (other 0).count))
        fun j => (t.read j).retireN (other j) n

/-- A retirement reads only regions disjoint from the report. -/
theorem inputs_apart (checked : l.checked = true) {r : Rule} (inMenu : r ∈ l.rules)
    {j} (mem : j ∈ l.slots) {k} (read : k ∈ r.inputs[j]?.getD []) :
    apart (l.region k) r.mask = true := by
  have check := (Bool.and_eq_true_iff.mp checked).2
  have spec := List.all_eq_true.mp (List.all_eq_true.mp check _ inMenu) j mem
  have eq := same_eq (Bool.and_eq_true_iff.mp spec).2
  apply List.all_eq_true.mpr
  intro i hi
  have inside : i ∈ l.flatten (r.inputs[j]?.getD []) :=
    List.mem_flatMap.mpr ⟨k,read,hi⟩
  have incl : group (l.flatten (r.inputs[j]?.getD [])) i = true := List.contains_iff_mem.mpr inside
  rw [eq] at incl
  exact (List.mem_filter.mp (List.contains_iff_mem.mp incl)).2

/-- Skipping disjoint rows leaves all inputs available for later assignments. -/
theorem skip_apart (checked : l.checked = true) (past : h.all l.admits = true)
    (rep : l.Represents h t) (ok : t.ok = true)
    {ms r} (s : l.select ms = some r) {j} (mem : j ∈ l.slots)
    (skip : apart (l.region j) r.mask = true) (n : Nat) :
    (l.stepN t (.retire ms) n).read j = t.read j := by
  have v := rep.1.symm.trans ok
  have sameMask := same_eq (show same r.mask ms = true from
    List.find?_some (p := fun r : Rule => same r.mask ms) s)
  have fixed : minus (group (l.region j)) (group ms) = group (l.region j) := by
    rw [← sameMask]
    funext i
    by_cases hi : i ∈ l.region j
    · have miss := List.all_eq_true.mp skip i hi
      simpa [minus,inter,outside,group,hi] using miss
    · simp [minus,inter,group,hi]
  by_cases z : n = 0
  · simp [stepN,z]
  simp only [stepN,z,↓reduceIte,s]
  rw [read_build _ _ mem,gather checked past rep v s j mem,fixed,rep.2 v j mem]
  unfold Cell.retireN
  split <;> first | rfl | omega

/-- The target may subtract the gathered count without underflow and
    check addition against the root alone. -/
theorem count_bounds (checked : l.checked = true) (past : h.all l.admits = true)
    (rep : l.Represents h t) (ok : t.ok = true) {ms r}
    (s : l.select ms = some r) {j} (mem : j ∈ l.slots) :
    (t.gather (r.inputs[j]?.getD [])).count ≤ (t.read j).count ∧
      (t.read j).count ≤ (t.read 0).count := by
  have v := rep.1.symm.trans ok
  have law := (capacity_complete h v).1
  obtain ⟨root,region⟩ := top checked
  rw [gather checked past rep v s j mem,rep.2 v j mem,rep.2 v 0 root,region]
  refine ⟨Capacity.floor_mono law (Capacity.minus_sub _ _),?_⟩
  have eq := within_sets (within past) (a := outside (group (List.range l.size))) (b := empty)
    (by intro i hi; simp [outside,group,hi,empty])
  simp [Capacity.row,Capacity.floor,eq,law.zero]

theorem updateN (checked : l.checked = true) (past : h.all l.admits = true)
    (rep : l.Represents h t) {e : TrafficEvent} (known : l.admits e = true) (n : Nat) :
    l.Represents (h ++ List.replicate n e) (l.stepN t e n) := by
  cases n with
  | zero => simpa [stepN]
  | succ n =>
    have eq : capacity (h ++ List.replicate (n+1) e) = many (capacity h) e (n+1) := by
      simp [capacity,many]
    unfold Represents
    rw [eq]
    cases e with
    | send i =>
      simp only [stepN,Nat.succ_ne_zero,↓reduceIte,send_ok]
      refine ⟨rep.1,fun ok j mem => ?_⟩
      rw [read_build _ _ mem,rep.2 ok j mem,send_row (capacity_complete h ok).1]
      rfl
    | retire ms =>
      obtain ⟨r,s⟩ := Option.isSome_iff_exists.mp (show (l.select ms).isSome = true from known)
      simp only [stepN,Nat.succ_ne_zero,↓reduceIte,s]
      constructor
      · apply Bool.eq_iff_iff.mpr
        simp only [build,Bool.and_eq_true,decide_eq_true_eq,report_ok,rep.1]
        apply and_congr_right
        intro ok
        obtain ⟨mem,topEq⟩ := top checked
        rw [gather checked past rep ok s 0 mem,rep.2 ok 0 mem,topEq]
        simp only [Capacity.row,top_gap (within past) ok]
      · intro ok j mem
        have prev := ((report_ok ..).mp ok).1
        rw [read_build _ _ mem,rep.2 prev j mem,gather checked past rep prev s j mem,
          report_row (capacity_complete h prev).1 _ _ ok]

/-- Every later step sees the same valid cells or the same failure. -/
theorem continuesN (checked : l.checked = true) (past : h.all l.admits = true)
    {e : TrafficEvent} (known : l.admits e = true) (n : Nat)
    {s : History} (future : s.all l.admits = true) :
    l.Represents (h ++ List.replicate n e ++ s)
      (s.foldl l.step (l.stepN (l.run h) e n)) := by
  induction s using snoc_induction with
  | base => simpa using updateN checked past (represents checked past) known n
  | step s f ih =>
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at future
    have valid : (h ++ List.replicate n e ++ s).all l.admits = true := by
      simp [past,future.1,known]
    simpa using update checked valid (ih future.1) future.2

private theorem commute (r : Capacity) (c d : Mask) : (r.take c).take d = (r.take d).take c := by
  have swap : union d c = union c d := by funext i; simp [union,Bool.or_comm]
  simp only [Capacity.take,swap]
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.lt_min,and_assoc,and_left_comm]
  · funext a
    have e : union (union a d) c = union (union a c) d := by
      funext i
      simp only [union,Bool.or_assoc]; rw [Bool.or_comm (d i)]
    simp only [e,← Nat.sub_min_sub_right,Nat.min_assoc,Nat.min_left_comm]

private theorem reports_eq {cs ds : List Region} (perm : cs.Perm ds) (r : Capacity) :
    (cs.map TrafficEvent.retire).foldl Capacity.step r =
      (ds.map TrafficEvent.retire).foldl Capacity.step r := by
  induction perm generalizing r with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap => simp only [List.map_cons,List.foldl_cons,Capacity.step]; rw [commute]
  | trans _ _ a b => exact (a r).trans (b r)

/-- A block containing only reports may be regrouped before processing.
    This compares its final state and all continuations. Intermediate cuts may differ. -/
theorem report_permutation {cs ds : List Region} (perm : cs.Perm ds)
    (checked : l.checked = true) {s : History}
    (valid : (h ++ ds.map TrafficEvent.retire ++ s).all l.admits = true) :
    l.Represents (h ++ cs.map TrafficEvent.retire ++ s)
      (l.run (h ++ ds.map TrafficEvent.retire ++ s)) := by
  have eq : capacity (h ++ cs.map TrafficEvent.retire ++ s) =
      capacity (h ++ ds.map TrafficEvent.retire ++ s) := by
    simp only [capacity,List.foldl_append,reports_eq perm]
  unfold Represents
  rw [eq]
  exact represents checked valid

end Layout
end Koto.Port.Cut.Handoff.Receipts
