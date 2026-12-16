import Proof.PortSurvivor

/-! When can a worker promise to convert at every cut? A conversion
    sees only the current old table, even if the checkpoint is fixed. -/

namespace Koto.Port.Cut.Handoff.Receipts

namespace Layout

variable {l : Layout} {i j : Nat}

/-- Two classes occupy the same rows. The root can still name both
    classes in its support without recording their individual counts. -/
def Together (l : Layout) (i j : Nat) : Prop :=
  ∀ k ∈ l.slots, i ∈ l.region k ↔ j ∈ l.region k

def three (i j k : Nat) : History := [.send i,.send j,.send k]

private theorem two_bits (p : Cell) (i j : Nat) :
    ((p.issue i).issue j).issue i = ((p.issue i).issue j).issue j := by
  refine Cell.ext rfl fun k => ?_
  simp only [Cell.issue,union]
  cases p.bits k <;> cases single i k <;> cases single j k <;> rfl

/-- Send each class once. Repeating either one changes the same
    counts and cannot add a bit to any old row. -/
theorem three_sends (same : l.Together i j) (h : History) :
    l.run (h ++ three i j i) = l.run (h ++ three i j j) := by
  simp only [run,three,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
  refine congrArg (Table.mk _) (List.map_congr_left fun k m => ?_)
  simp only [read_build _ _ m,List.contains_iff_mem]
  by_cases hi : i ∈ l.region k
  · simp [hi,(same k m).mp hi]
    exact two_bits _ _ _
  · simp [hi,mt (same k m).mpr hi]

theorem three_distinct {k} (m : k ∈ l.slots) (hi : i ∈ l.region k) (hj : j ∉ l.region k)
    (h : History) : l.run (h ++ three i j i) ≠ l.run (h ++ three i j j) := by
  intro e
  have neq := congrArg (fun t => (t.read k).count) e
  simp [run,three,step,read_build _ _ m,hi,hj,Cell.issue] at neq

/-- A group can be read in full, but no stored row separates its members. -/
def grouped (l : Layout) (g : Region) :=
  (l.source g).isSome && g.all (fun i => decide (i < l.size)) &&
    l.slots.all (fun k => apart g (l.region k) || g.all (l.region k).contains)

private theorem together {g} (good : l.grouped g = true) (hi : i ∈ g) (hj : j ∈ g) :
    i < l.size ∧ j < l.size ∧ l.Together i j := by
  simp only [grouped,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  refine ⟨good.1.2 i hi,good.1.2 j hj,fun k m => ?_⟩
  have test := good.2 k m
  simp [apart,List.all_eq_true] at test
  grind

private theorem source_same {x y : Region} (eq : ∀ i, i ∈ x ↔ i ∈ y) :
    l.source x = l.source y := by
  have ap : apart x = apart y := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [apart,List.all_eq_true,eq]
  have sameLeft (z a : Region) : same (x ++ a) z = same (y ++ a) z := by
    apply Bool.eq_iff_iff.mpr
    simp [same,List.all_eq_true,eq]
  have sameRight (z : Region) : same z x = same z y := by
    apply Bool.eq_iff_iff.mpr
    simp [same,List.all_eq_true,eq]
  simp only [source,existing,ap,sameLeft,sameRight]

/-- Two members of one old report cannot occupy different pieces
    of the same target row. -/
theorem split_separates {xs : List Region} {x : Region} {r : Rule}
    (split : l.independent xs = true) (part : x ∈ xs) (mem : r ∈ l.rules)
    (a : i ∈ r.mask) (b : j ∈ r.mask) (one : i ∈ x) (two : j ∉ x) :
    i ∈ xs.flatten ∧ j ∉ xs.flatten := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [independent,Bool.and_eq_true] at split
    have clear := Bool.or_eq_true_iff.mp (List.all_eq_true.mp split.1.2 r mem)
    simp only [apart,List.all_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not] at clear
    simp only [List.flatten_cons,List.mem_append]
    rcases List.mem_cons.mp part with e|m
    · subst y
      grind
    · have := ih split.2 m
      grind

end Layout

namespace Extension

open Layout

/-- Each requested piece is either a stored row or a nonempty subset
    of one old group. This check depends only on the two schedules. -/
def grouped (u : Extension) (l : Layout) :=
  u.layout.slots.all fun k => (u.pieces k).all fun x =>
    (l.existing x).isSome || (!x.isEmpty && l.rules.any fun d =>
      x.all d.mask.contains && l.grouped d.mask)

variable {l : Layout} {u : Extension} {h : History}

/-- A missing piece separates two members of the same old group.
    Independence prevents the rest of the row from reuniting them. -/
theorem split_group (check : u.checked l = true) (groups : u.grouped l = true)
    (missing : u.staticReads l = false) :
    ∃ i < l.size, ∃ j < l.size, l.Together i j ∧
      ∃ k ∈ u.layout.slots, i ∈ u.layout.region k ∧ j ∉ u.layout.region k := by
  obtain ⟨k,m,miss⟩ := List.all_eq_false.mp missing
  have fail : ((u.pieces k).all fun x => (l.source x).isSome) = false := by simpa using miss
  obtain ⟨x,part,absentX⟩ := List.all_eq_false.mp fail
  have no : l.source x = none := by simpa using absentX
  have group := List.all_eq_true.mp (List.all_eq_true.mp groups k m) x part
  have absent : l.existing x = none := by
    cases e : l.existing x with
    | none => rfl
    | some s => simp [source,e] at no
  simp [absent,List.any_eq_true,List.all_eq_true] at group
  obtain ⟨nonempty,d,mem,sub,good⟩ := group
  obtain ⟨i,one⟩ := List.exists_mem_of_ne_nil _ nonempty
  have miss : ∃ j ∈ d.mask, j ∉ x := by
    apply Classical.byContradiction
    intro contra
    have same : ∀ j, j ∈ x ↔ j ∈ d.mask := fun j =>
      ⟨sub j,fun hit => Classical.byContradiction fun out => contra ⟨j,hit,out⟩⟩
    rw [source_same same] at no
    simp [Layout.grouped,no] at good
  obtain ⟨j,hit,two⟩ := miss
  obtain ⟨a,b,together⟩ := Layout.together good (sub i one) hit
  refine ⟨i,a,j,b,together,k,m,?_⟩
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 k m
  obtain ⟨split,eq⟩ := Bool.and_eq_true_iff.mp checked
  have visible := Layout.split_separates split part mem (sub i one) hit one two
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at eq
  exact ⟨eq.1 i visible.1,mt (eq.2 j) visible.2⟩

/-- Even after fixing any checkpoint, three more sends suffice to
    disprove totality if a new row distinguishes old twins. -/
theorem obstruction (valid : h.all l.admits = true) (ok : (l.run h).ok = true)
    {i j k} (a : i < l.size) (b : j < l.size) (together : l.Together i j)
    (mem : k ∈ u.layout.slots) (one : i ∈ u.layout.region k) (two : j ∉ u.layout.region k) :
    ¬u.Total l h := by
  rintro ⟨f,exact⟩
  have both (p) (lt : p < l.size) := exact (three i j p)
    (by simp [valid,three,admits,a,b,lt])
    (by simpa [run,three,step,build] using ok)
  have same := congrArg f (three_sends together h)
  rw [both i a,both j b] at same
  exact three_distinct mem one two h same

private theorem total_of_static (check : u.checked l = true) (verified : l.checked = true)
    (fixed : u.staticReads l = true) : u.Total l h := by
  refine ⟨fun t => (u.restore l t).getD l.start,fun _ known live => ?_⟩
  simp only [static_restore check fixed verified known live,Option.getD_some]

theorem total_iff (check : u.checked l = true) (groups : u.grouped l = true)
    (verified : l.checked = true) (valid : h.all l.admits = true) (ok : (l.run h).ok = true) :
    u.Total l h ↔ u.staticReads l = true := by
  constructor
  · intro total
    cases e : u.staticReads l with
    | true => rfl
    | false =>
      obtain ⟨_,a,_,b,together,_,mem,one,two⟩ := split_group check groups e
      exact (obstruction valid ok a b together mem one two total).elim
  · exact total_of_static check verified

/-- Check an information loss at the boundary of a new row. A pair
    may already be indistinguishable, or a whole connected piece may
    force an additional member in every old row containing it. -/
def conflict (u : Extension) (l : Layout) :=
  u.layout.slots.any fun k =>
    let row := u.layout.region k
    (u.pieces k).any fun x =>
      (l.source x).isNone && x.all row.contains &&
        match x with
        | [] => false
        | i :: xs =>
          let linked := l.connected (i :: xs)
          (List.range l.size).any fun j =>
            !row.contains j &&
              ((decide (i < l.size) && l.slots.all fun r =>
                (l.region r).contains i == (l.region r).contains j) ||
                (linked && l.joined (i :: xs) j && l.implies (i :: xs) j))

theorem conflict_sound (check : u.checked l = true) (verified : l.checked = true)
    (valid : h.all l.admits = true) (ok : (l.run h).ok = true)
    (test : u.conflict l = true) : ¬ u.Total l h := by
  obtain ⟨k,mem,parts⟩ := List.any_eq_true.mp test
  obtain ⟨x,_,found⟩ := List.any_eq_true.mp parts
  obtain ⟨pre,witness⟩ := Bool.and_eq_true_iff.mp found
  have inside := (Bool.and_eq_true_iff.mp pre).2
  cases x with
  | nil => contradiction
  | cons i xs =>
    obtain ⟨j,b,out⟩ := List.any_eq_true.mp witness
    obtain ⟨absent,kind⟩ := Bool.and_eq_true_iff.mp out
    have miss : j ∉ u.layout.region k := by simpa using absent
    rcases Bool.or_eq_true_iff.mp kind with twins | growth
    · obtain ⟨a,all⟩ := Bool.and_eq_true_iff.mp twins
      have together : l.Together i j := by
        intro r mr
        have eq := beq_iff_eq.mp (List.all_eq_true.mp all r mr)
        simpa using Bool.eq_iff_iff.mp eq
      have hit := List.contains_iff_mem.mp (List.all_eq_true.mp inside i (by simp))
      exact obstruction valid ok (of_decide_eq_true a) (List.mem_range.mp b) together mem hit miss
    · obtain ⟨both,cover⟩ := Bool.and_eq_true_iff.mp growth
      obtain ⟨linked,link⟩ := Bool.and_eq_true_iff.mp both
      exact hidden check verified valid ok mem (by simp) (connected_sound linked) link cover inside miss

/-- A negative answer certifies information loss. An undecided change
    may still succeed at a particular cut. -/
def total? (u : Extension) (l : Layout) : Option Bool :=
  if u.staticReads l then some true else if u.grouped l || u.conflict l then some false else none

theorem total_answer (check : u.checked l = true) (verified : l.checked = true)
    (valid : h.all l.admits = true) (ok : (l.run h).ok = true)
    {answer} (result : u.total? l = some answer) :
    u.Total l h ↔ answer = true := by
  unfold total? at result
  split at result
  · next ready =>
      cases result
      exact iff_of_true (total_of_static check verified ready) rfl
  · next missing =>
      split at result
      · next loss =>
          cases result
          rcases Bool.or_eq_true_iff.mp loss with groups | witness
          · rw [total_iff check groups verified valid ok]
            simp [missing]
          · exact iff_of_false (conflict_sound check verified valid ok witness) (by decide)
      · contradiction

end Extension

end Koto.Port.Cut.Handoff.Receipts
