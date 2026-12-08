import Alphabet

/-! Which reports are necessary when the worker asks about one entire layout? -/
namespace Koto.BallotReports

open Link Link.Buffered Link.Buffered.Resize Link.Buffered.Resize.Reports
open Lifetime.Causal (Below)

/-- Compare the desk against each maximal unsafe report that it can cross. -/
def layoutLevels (rows : List (Fin n → Nat)) (ceiling : Fin n → Nat) (i : Fin n) :=
  rows.filterMap fun r => if r i < ceiling i then some (r i + 1) else none

private theorem in_layout {rows : List (Fin n → Nat)} {ceiling i t} :
    t ∈ layoutLevels rows ceiling i ↔ ∃ r ∈ rows, r i < ceiling i ∧ t = r i + 1 := by
  constructor
  · intro h
    obtain ⟨r,member,hit⟩ := List.mem_filterMap.mp h
    split at hit
    next lt => cases hit; exact ⟨r,member,lt,rfl⟩
    next => contradiction
  · rintro ⟨r,h,lt,rfl⟩
    exact List.mem_filterMap.mpr ⟨r,h,by simp [lt]⟩

/-- The serialized guard and its maximal rows name exactly the same thresholds. -/
theorem guard_levels (rows : List (Fin n → Nat)) (ceiling : Fin n → Nat) (i : Fin n) (k : Nat) :
    k ∈ levels (rows.map (fun r => some (sparse ceiling r))) i ↔ k ∈ layoutLevels rows ceiling i := by
  rw [mem_levels,in_layout]
  constructor
  · rintro ⟨c,found,hit⟩
    obtain ⟨r,member,equal⟩ := List.mem_map.mp found
    obtain rfl : sparse ceiling r = c := Option.some.inj equal
    obtain ⟨j,_,entry⟩ := List.mem_filterMap.mp hit
    split at entry
    next small => cases entry; exact ⟨r,member,small,rfl⟩
    next => contradiction
  · rintro ⟨r,member,small,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨r,member,rfl⟩,List.mem_filterMap.mpr ⟨i,by simp,by simp [small]⟩⟩

theorem layout_reads (rows : List (Fin n → Nat)) (ceiling x : Fin n → Nat) (ok : Below x ceiling) :
    Passes rows (fun i => phase (layoutLevels rows ceiling i) (x i)) ↔ Passes rows x := by
  constructor
  · intro pass r h below
    exact pass r h (fun i => Nat.le_trans (phase_le ..) (below i))
  · intro pass r h below
    apply pass r h
    intro i
    by_cases le : x i ≤ r i
    · exact le
    · have lt : r i < ceiling i := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge le) (ok i)
      have member := in_layout.mpr (show ∃ t ∈ rows, t i < ceiling i ∧ r i+1 = t i+1 from ⟨r,h,lt,rfl⟩)
      have cross := (threshold _ member (x i)).2 (Nat.lt_of_not_ge le)
      have upper : phase (layoutLevels rows ceiling i) (x i) ≤ r i := below i
      omega

def changeDesk (r : Fin n → Nat) (i : Fin n) (x : Nat) (j : Fin n) := if j = i then x else r j

/-- Hold every other desk at one maximal unsafe report. Changing this desk
    alone now decides the entire layout at exactly its next commitment. -/
theorem pivotal {rows : List (Fin n → Nat)} (apart : Incomparable rows) (mem : r ∈ rows) (i : Fin n) (x : Nat) :
    Passes rows (changeDesk r i x) ↔ r i < x := by
  constructor
  · intro ok
    apply Nat.lt_of_not_ge
    intro le
    exact ok r mem (fun j => by by_cases h : j = i <;> simp_all [changeDesk])
  · intro cross t member covered
    have equal := apart r mem t member (fun j => by
      by_cases h : j = i
      · subst j; exact Nat.le_trans (Nat.le_of_lt cross) (by simpa [changeDesk] using covered i)
      · simpa [changeDesk,h] using covered j)
    subst t
    have upper : x ≤ r i := by simpa [changeDesk] using covered i
    omega

theorem layout_separates {rows : List (Fin n → Nat)} {ceiling : Fin n → Nat}
    (apart : Incomparable rows) (bounded : ∀ r ∈ rows, Below r ceiling)
    {Message : Fin n → Type} (encode : (i : Fin n) → Nat → Message i)
    (decodes : ((i : Fin n) → Message i) → Prop)
    (correct : ∀ x, Below x ceiling → (decodes (fun i => encode i (x i)) ↔ Passes rows x))
    (i : Fin n) {x y : Nat} (hx : x ≤ ceiling i) (hy : y ≤ ceiling i) (eq : encode i x = encode i y) :
    phase (layoutLevels rows ceiling i) x = phase (layoutLevels rows ceiling i) y := by
  apply (phase_eq ..).2
  intro t h
  obtain ⟨r,member,_,rfl⟩ := in_layout.mp h
  have fits (k : Nat) (hk : k ≤ ceiling i) : Below (changeDesk r i k) ceiling := by
    intro j
    by_cases same : j = i
    · subst j; simpa [changeDesk] using hk
    · simpa [changeDesk,same] using bounded r member j
  have messages : (fun j => encode j (changeDesk r i x j)) = fun j => encode j (changeDesk r i y j) := by
    funext j
    by_cases same : j = i
    · subst j; simpa [changeDesk] using eq
    · simp [changeDesk,same]
  change r i < x ↔ r i < y
  rw [← pivotal apart member i x,← correct _ (fits x hx),messages,correct _ (fits y hy),pivotal apart member i y]

private theorem incomparable_pairwise {rows : List (Fin n → Nat)}
    (apart : rows.Pairwise (fun a b => ¬Below a b ∧ ¬Below b a)) : Incomparable rows := by
  induction rows with
  | nil => simp [Incomparable]
  | cons r rows ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp apart
    intro a ha b hb ab
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact ((fresh _ mb).1 ab).elim
    · exact ((fresh _ ma).2 ab).elim
    · exact ih tail a ma b mb ab

/-- The actual maxima for a proposed installation meet both premises of
    the lower bound. Their coordinates are witnessed by checked executions. -/
theorem checked_frontier {old next} {initial : Network n} {s : Room n}
    (reached : Run old ⟨initial,empty⟩ startWord s) (base : Fin n → Nat)
    (history : Fin n → List Turn) (ok : ∀ b : Fin n, checks old b s (history b) = true) :
    let ceiling := fun i => positions base (history i) i
    let rows := maxima (receiverRows old next base s history)
    Incomparable rows ∧ (∀ r ∈ rows, Below r ceiling) ∧
      ∀ x, Below x ceiling → (Authorized old next s base x ↔ Passes rows x) := by
  dsimp only
  refine ⟨incomparable_pairwise (maxima_pairwise _),?_,?_⟩
  · intro r mem
    have denied : ¬ Passes (receiverRows old next base s history) r := fun pass =>
      (passes_maxima _ r).mpr pass r mem (fun _ => Nat.le_refl _)
    obtain ⟨t,member,rt⟩ : ∃ t ∈ receiverRows old next base s history, Below r t := by
      simpa [Passes] using denied
    obtain ⟨b,_,found⟩ := List.mem_filterMap.mp member
    obtain ⟨_,late⟩ := checked_schedule (ok b)
    obtain ⟨_,⟨_,_,run,covered⟩,_⟩ :=
      (lastWhere_iff late.path base r (fun v => atRisk old next v b)).mp ⟨t,found,rt⟩
    exact fun i => Nat.le_trans (covered i) (position_bound run base history ok i)
  · intro x fits
    exact (guard_iff reached base _ x history ok fits).trans (permits_sparse _ fits)

/-- A whole-layout decision can always use one of two report batches
    exactly when it has at most one distinct maximal unsafe report. -/
theorem either_batch {rows : List (Fin n → Nat)} {ceiling : Fin n → Nat}
    (apart : Incomparable rows) (bounded : ∀ r ∈ rows, Below r ceiling) :
    (∀ x y, Below x ceiling → Below y ceiling →
      (Passes rows (merge x y) ↔ Passes rows x ∨ Passes rows y)) ↔
    ∀ r ∈ rows, ∀ t ∈ rows, r = t := by
  classical
  constructor
  · intro law r mr t mt
    apply Classical.byContradiction
    intro ne
    have passes : Passes rows (merge r t) := by
      intro s ms covers
      have rs := apart r mr s ms fun i => Nat.le_trans (Nat.le_max_left ..) (covers i)
      have ts := apart t mt s ms fun i => Nat.le_trans (Nat.le_max_right ..) (covers i)
      exact ne (rs.trans ts.symm)
    rcases (law r t (bounded r mr) (bounded t mt)).mp passes with h | h
    · exact h r mr (fun _ => Nat.le_refl _)
    · exact h t mt (fun _ => Nat.le_refl _)
  · intro single x y _ _
    constructor
    · intro pass
      by_cases one : Passes rows x
      · exact Or.inl one
      · right
        obtain ⟨r,mr,xr⟩ : ∃ r ∈ rows, Below x r := by simpa [Passes] using one
        intro t mt yt
        obtain rfl := single r mr t mt
        exact pass r mr (fun i => Nat.max_le.mpr ⟨xr i,yt i⟩)
    · rintro (left | right) r mem cover
      · exact left r mem (fun i => Nat.le_trans (Nat.le_max_left ..) (cover i))
      · exact right r mem (fun i => Nat.le_trans (Nat.le_max_right ..) (cover i))

#print axioms guard_levels
#print axioms either_batch
#print axioms layout_reads
#print axioms pivotal
#print axioms layout_separates
#print axioms checked_frontier
end Koto.BallotReports
