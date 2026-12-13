import Proof.DiscoveryHandoff

/-! A publisher observes withdrawal notices for one checked batch.
    Each matching notice must describe a visible withdrawal. Other
    notices, duplicates and ordering may differ between publishers. -/
namespace Koto.Gallery

open Discovery Discovery.Batch

/-- The gallery residual drops one exact event on each report. -/
def waiting (need seen : List Event) := seen.foldl List.erase need

theorem missing {need : List Event} (distinct : need.Nodup) (seen : List Event) (e : Event) :
    e ∈ waiting need seen ↔ e ∈ need ∧ e ∉ seen := by
  induction seen generalizing need with
  | nil => simp [waiting]
  | cons x xs ih =>
    change e ∈ waiting (need.erase x) xs ↔ _
    rw [ih (distinct.erase _), distinct.mem_erase_iff]
    simp only [List.mem_cons, not_or]
    exact ⟨fun ⟨⟨ne, h⟩, rest⟩ => ⟨h, ne, rest⟩, fun ⟨h, ne, rest⟩ => ⟨⟨ne, h⟩, rest⟩⟩

theorem ready {need : List Event} (distinct : need.Nodup) (seen : List Event) :
    (waiting need seen).isEmpty = true ↔ ∀ e ∈ need, e ∈ seen := by
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, missing distinct,
    not_and, Classical.not_not]

/-- For every held publication in this prefix there is a local history
    justifying it. Only the matching notices carry a truth obligation. -/
def Admitted (need held log : List Event) :=
  ∀ z ∈ log, z ∈ held → ∃ seen : List Event,
    (∀ a ∈ need, a ∈ seen → a ∈ log) ∧ (waiting need seen).isEmpty = true

private theorem sameEvent {es : List Event} (ids : (es.map Event.id).Nodup)
    (x y : Event) (hx : x ∈ es) (hy : y ∈ es) (eq : x.id = y.id) : x = y := by
  induction es with
  | nil => cases hx
  | cons e es ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, inY, eq.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, inX, eq⟩))
    · exact ih rest inX inY

/-- A host enforcing the plan at every prefix admits exactly those orders
    possible with truthful local reports. No eventual delivery is assumed. -/
theorem local_iff {b : Batch} {p : Policy} {es log need held}
    (valid : b.Checked p es) (sub : PrefixOfBatch es log)
    (selected : ∀ e ∈ need ++ held, e ∈ es) (distinct : need.Nodup)
    (d : Batch.Subset (need.map Event.id) b.withdrawals)
    (u : Batch.Subset (held.map Event.id) b.publications) :
    Admitted need held log ↔ b.Respects (barrier (need.map Event.id) (held.map Event.id)) log := by
  constructor
  · intro admit a _ z _ wait posted
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp wait.1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp wait.2
    obtain ⟨y', hy', eq⟩ := List.mem_map.mp posted
    have same := sameEvent valid.1 y' y (sub.2 _ hy') (selected _ (List.mem_append_right _ hy)) eq
    subst y'
    obtain ⟨seen, truth, gate⟩ := admit _ hy' hy
    exact List.mem_map.mpr ⟨x, truth _ hx ((ready distinct seen).mp gate _ hx), rfl⟩
  · intro order y hy hold
    have posted : y.id ∈ held.map Event.id := List.mem_map.mpr ⟨_, hold, rfl⟩
    refine ⟨need, ?_, (ready distinct _).mpr fun _ h => h⟩
    intro x hx _
    have req : x.id ∈ need.map Event.id := List.mem_map.mpr ⟨_, hx, rfl⟩
    obtain ⟨x', hx', eq⟩ := List.mem_map.mp (order _ (d _ req) _ (u _ posted) ⟨req, posted⟩
      (List.mem_map.mpr ⟨_, hy, rfl⟩))
    exact sameEvent valid.1 x' x (sub.2 _ hx') (selected _ (List.mem_append_left _ hx)) eq ▸ hx'

theorem commit {b : Batch} {p : Policy} {es log start need held} {plan : Plan}
    (before : replay p start = some b.before)
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (selected : ∀ e ∈ need ++ held, e ∈ es) (distinct : need.Nodup)
    (drop : need.map Event.id = plan.drop) (hold : held.map Event.id = plan.hold)
    (sub : PrefixOfBatch es log) (admit : Admitted need held log) :
    ∃ state, replay p (start ++ log) = some state ∧ Valid p state ∧ Forced p (slots state) := by
  apply Batch.commit before valid proof sub
  rw [← drop, ← hold]
  exact (local_iff valid sub selected distinct (drop.symm ▸ proof.2.1)
    (hold.symm ▸ proof.2.2.1)).mp admit

/-- Replaying every required report except x tests precisely whether
    the publisher has seen x. Equal counts do not suffice. -/
theorem distinguishes {need : List Event} (distinct : need.Nodup) (a b : List Event) :
    (∀ more, (waiting need (a ++ more)).isEmpty = (waiting need (b ++ more)).isEmpty) ↔
      ∀ e ∈ need, (e ∈ a ↔ e ∈ b) := by
  have probe {xs : List Event} {e} (he : e ∈ need) :
      (waiting need (xs ++ need.erase e)).isEmpty = true ↔ e ∈ xs := by
    rw [ready distinct]
    refine ⟨fun all => (List.mem_append.mp (all _ he)).resolve_right (distinct.not_mem_erase),
      fun h y hy => List.mem_append.mpr ?_⟩
    by_cases eq : y = e
    · exact .inl (eq.symm ▸ h)
    · exact .inr (distinct.mem_erase_iff.mpr ⟨eq, hy⟩)
  constructor
  · intro same e he
    rw [← probe (xs := a) he, ← probe (xs := b) he, same]
  · intro agree more
    apply Bool.eq_iff_iff.mpr
    rw [ready distinct, ready distinct]
    exact forall_congr' fun e => forall_congr' fun he => by
      rw [List.mem_append, List.mem_append, agree e he]

/-- A bit per required event realizes every possible history class. -/
def reports (need : List Event) (mask : {e // e ∈ need} → Bool) :=
  (need.attach.filter mask).map Subtype.val

private theorem reported (need : List Event) (mask : {e // e ∈ need} → Bool) (e : {e // e ∈ need}) :
    e.val ∈ reports need mask ↔ mask e = true := by
  constructor
  · intro seen
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp seen
    cases Subtype.ext eq
    exact (List.mem_filter.mp hx).2
  · exact fun seen => List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_attach _ _, seen⟩, rfl⟩

/-- Any deterministic monitor with exactly these decisions must distinguish
    every subset, even when observers may receive the same report twice. -/
theorem lower {need : List Event} (distinct : need.Nodup)
    {S : Type} (init : S) (step : S → Event → S) (read : S → Bool)
    (exact_ : ∀ log, read (log.foldl step init) = (waiting need log).isEmpty) :
    Function.Injective (fun mask => (reports need mask).foldl step init) := by
  intro a b same
  change (reports need a).foldl step init = (reports need b).foldl step init at same
  have agree := (distinguishes distinct (reports need a) (reports need b)).mp (by
    intro more
    rw [← exact_, ← exact_, List.foldl_append, List.foldl_append, same])
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [← reported, ← reported]
  exact agree _ e.property

/-- One word for the example, indexed by the immutable wait list. -/
def startWord (need : List Event) : BitVec 64 :=
  ~~~(BitVec.allOnes 64 <<< need.length)

def clear (need : List Event) (word : BitVec 64) (e : Event) :=
  if e ∈ need then word &&& ~~~(BitVec.twoPow 64 (need.idxOf e)) else word

private theorem retained {need : List Event} (fits : need.length ≤ 64)
    (i : Nat) (hi : i < 64) (seen : List Event) (word : BitVec 64) :
    (seen.foldl (clear need) word).getLsbD i = true ↔
      word.getLsbD i = true ∧ ∀ e ∈ seen, e ∈ need → need.idxOf e ≠ i := by
  induction seen generalizing word with
  | nil => simp
  | cons e seen ih =>
    rw [List.foldl_cons, ih]
    by_cases present : e ∈ need
    · have small := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr present) fits
      simp only [clear, ite_eq_left present, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_twoPow]
      simp [hi, small, and_assoc, present]
    · simp [clear, present]

theorem word_exact {need : List Event} (distinct : need.Nodup)
    (fits : need.length ≤ 64) (seen : List Event) :
    seen.foldl (clear need) (startWord need) = 0#64 ↔ (waiting need seen).isEmpty = true := by
  rw [ready distinct]
  have bit (i) (hi : i < 64) :
      (seen.foldl (clear need) (startWord need)).getLsbD i = true ↔
        i < need.length ∧ ∀ e ∈ seen, e ∈ need → need.idxOf e ≠ i := by
    rw [retained fits i hi]
    have sub : i - need.length < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
    simp only [startWord, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_allOnes]
    simp [hi, sub]
  constructor
  · intro zero e required
    have index := List.idxOf_lt_length_iff.mpr required
    apply Classical.byContradiction
    intro absent
    have remains := (bit _ (Nat.lt_of_lt_of_le index fits)).mpr
      ⟨index, fun a ha req eq => absent (by
        have aEq : a = e := by
          have first := List.idxOf_lt_length_iff.mpr req
          exact (List.getElem_idxOf first).symm.trans
            ((congrArg need.get (Fin.ext (a := ⟨_, first⟩) (b := ⟨_, index⟩) eq)).trans
              (List.getElem_idxOf index))
        exact aEq ▸ ha)⟩
    simp [zero] at remains
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_zero, Bool.eq_false_iff]
    intro set
    obtain ⟨bound, unseen⟩ := (bit _ hi).mp set
    have member := List.getElem_mem bound
    exact unseen _ (all _ member) member (distinct.idxOf_getElem i bound)

theorem word_commit {b : Batch} {p : Policy} {es log start need held} {plan : Plan}
    (before : replay p start = some b.before)
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (selected : ∀ e ∈ need ++ held, e ∈ es) (distinct : need.Nodup)
    (drop : need.map Event.id = plan.drop) (hold : held.map Event.id = plan.hold)
    (fits : need.length ≤ 64) (sub : PrefixOfBatch es log)
    (local_ : ∀ z ∈ log, z ∈ held → ∃ seen : List Event,
      (∀ a ∈ need, a ∈ seen → a ∈ log) ∧
      seen.foldl (clear need) (startWord need) = 0#64) :
    ∃ state, replay p (start ++ log) = some state ∧ Valid p state ∧ Forced p (slots state) := by
  apply commit before valid proof selected distinct drop hold sub
  intro z hz h
  obtain ⟨seen, honest, enabled⟩ := local_ z hz h
  exact ⟨seen, honest, (word_exact distinct fits seen).mp enabled⟩

/-- The offline order check accepts exactly the logs that each held
    publisher can justify from earlier visible withdrawals. The local
    histories need not agree on the order or number of notices. -/
theorem word_order_iff {b : Batch} {p : Policy} {es log need held} {plan : Plan}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (selected : ∀ e ∈ need ++ held, e ∈ es) (distinct : (need ++ held).Nodup)
    (drop : need.map Event.id = plan.drop) (hold : held.map Event.id = plan.hold)
    (fits : need.length ≤ 64) (sub : PrefixOfBatch es log) :
    plan.InOrder log ↔ ∀ pre z, pre ++ [z] <+: log → z ∈ held →
      ∃ seen : List Event, (∀ a ∈ need, a ∈ seen → a ∈ pre) ∧
        seen.foldl (clear need) (startWord need) = 0#64 := by
  obtain ⟨unique, _, apart⟩ := List.nodup_append.mp distinct
  have atCut {pre} (cut : pre <+: log) :
      Admitted need held pre ↔ b.Respects (barrier plan.drop plan.hold) pre := by
    rw [← drop, ← hold]
    exact local_iff valid
      ⟨sub.1.sublist (cut.map Event.id).sublist, fun e he => sub.2 e (cut.subset he)⟩
      selected unique (drop.symm ▸ proof.2.1) (hold.symm ▸ proof.2.2.1)
  rw [inOrder_iff valid proof]
  constructor
  · intro order pre z cut hz
    obtain ⟨seen, truth, ready⟩ := (atCut cut).mpr (order _ cut) z (by simp) hz
    refine ⟨seen, fun a ha h => ?_, (word_exact unique fits seen).mpr ready⟩
    exact (List.mem_append.mp (truth a ha h)).resolve_right fun same =>
      apart a ha z hz (List.mem_singleton.mp same)
  · intro local_ pre cut
    apply (atCut cut).mp
    intro z hz active
    obtain ⟨past, rest, rfl⟩ := List.append_of_mem hz
    have posted : past ++ [z] <+: log :=
      List.IsPrefix.trans ⟨rest, by simp⟩ cut
    obtain ⟨seen, truth, enabled⟩ := local_ past z posted active
    exact ⟨seen, fun a ha h => List.mem_append_left _ (truth a ha h),
      (word_exact unique fits seen).mp enabled⟩

#print axioms word_order_iff
#print axioms word_commit
#print axioms word_exact
#print axioms commit
#print axioms lower

end Koto.Gallery
