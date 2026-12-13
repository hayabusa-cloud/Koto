import Proof.DiscoveryRepair
import Proof.DiscoveryRecheck

/-! A publisher observes withdrawal notices for one checked batch.
    Each matching notice must describe a visible withdrawal. Other
    notices, duplicates and ordering may differ between publishers. -/
namespace Koto.Gallery

open Discovery Discovery.Batch
open Discovery.Notice (reports reported)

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
    have same := Rollout.sameEvent valid.1 y' y (sub.2 _ hy') (selected _ (List.mem_append_right _ hy)) eq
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
    exact Rollout.sameEvent valid.1 x' x (sub.2 _ hx') (selected _ (List.mem_append_left _ hx)) eq ▸ hx'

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

/-- Population count on the whole transmitted word, including padding. -/
def ones (w : BitVec 64) := (List.range 64).countP w.getLsbD

private theorem remaining_iff {need : List Event} (fits : need.length ≤ 64) (seen : List Event)
    (i : Nat) (hi : i < 64) :
    (seen.foldl (clear need) (startWord need)).getLsbD i = true ↔
      i < need.length ∧ ∀ e ∈ seen, e ∈ need → need.idxOf e ≠ i := by
  rw [retained fits i hi]
  have sub : i - need.length < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  simp only [startWord, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes]
  simp [hi, sub]

theorem word_count {need : List Event} (distinct : need.Nodup)
    (fits : need.length ≤ 64) (seen : List Event) :
    ones (seen.foldl (clear need) (startWord need)) = Receipt.rank need seen := by
  let w := seen.foldl (clear need) (startWord need)
  have bit := remaining_iff fits seen
  have split : List.range 64 = need.map need.idxOf ++
      (List.range (64 - need.length)).map (need.length + ·) := by
    have indices : need.map need.idxOf = List.range need.length := by
      apply List.ext_getElem
      · simp
      intro i hi _
      simp [distinct.idxOf_getElem i (by simpa using hi)]
    rw [indices, ← List.range_add, Nat.add_sub_of_le fits]
  have pad : ((List.range (64 - need.length)).map (need.length + ·)).countP w.getLsbD = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hj
    rw [bit _ (by omega)]
    omega
  change (List.range 64).countP w.getLsbD = _
  rw [split,List.countP_append,pad,Nat.add_zero,List.countP_map,List.countP_eq_length_filter]
  unfold Receipt.rank
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  have index := List.idxOf_lt_length_iff.mpr he
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,bit _ (Nat.lt_of_lt_of_le index fits),decide_eq_true_eq]
  refine ⟨fun h member => h.2 _ member he rfl, fun absent => ⟨index,?_⟩⟩
  intro a ha req eq
  have first := List.idxOf_lt_length_iff.mpr req
  have same : a = e := (List.getElem_idxOf first).symm.trans
    ((congrArg need.get (Fin.ext (a := ⟨_, first⟩) (b := ⟨_, index⟩) eq)).trans
      (List.getElem_idxOf index))
  exact absent (same ▸ ha)

theorem word_exact {need : List Event} (distinct : need.Nodup)
    (fits : need.length ≤ 64) (seen : List Event) :
    seen.foldl (clear need) (startWord need) = 0#64 ↔ (waiting need seen).isEmpty = true := by
  have zero (w : BitVec 64) : w = 0#64 ↔ ones w = 0 := by
    rw [ones,List.countP_eq_zero]
    constructor
    · rintro rfl i _
      simp
    intro clear
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_zero,Bool.eq_false_iff]
    exact clear _ (List.mem_range.mpr hi)
  rw [zero,word_count distinct fits,ready distinct]
  simp [Receipt.rank,List.filter_eq_nil_iff]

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

/-- All alternatives share a table. Restrict the initial word to one
    clause by clearing the bits outside that clause. -/
def mask (table need : List Event) :=
  (table.filter (fun e => decide (e ∉ need))).foldl (clear table) (startWord table)

def wordHits (table : List Event) (basis : List (List Event)) (seen : List Event) :=
  ∃ need ∈ basis, seen.foldl (clear table) (startWord table) &&& mask table need = 0#64

/-- Snapshot and subscription share a fixed layout. A cleared bit on
    either side settles the withdrawal, including overlapping reports. -/
theorem word_merge {table : List Event} (fits : table.length ≤ 64) (a b : List Event) :
    a.foldl (clear table) (startWord table) &&& b.foldl (clear table) (startWord table) =
      (a ++ b).foldl (clear table) (startWord table) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.getLsbD_and, Bool.and_eq_true,
    retained fits i hi, List.forall_mem_append]
  grind

theorem word_clause {table need : List Event} (distinct : table.Nodup) (fits : table.length ≤ 64)
    (inside : Rollout.Includes table need) (seen : List Event) :
    seen.foldl (clear table) (startWord table) &&& mask table need = 0#64 ↔
      Rollout.Includes seen need := by
  rw [mask, word_merge fits, word_exact distinct fits, ready distinct]
  constructor
  · intro covered e he
    exact (List.mem_append.mp (covered e (inside e he))).resolve_right
      fun outside => (of_decide_eq_true (List.mem_filter.mp outside).2) he
  intro covered e he
  by_cases used : e ∈ need
  · exact List.mem_append_left _ (covered _ used)
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨he,decide_eq_true used⟩)

theorem word_hits {table : List Event} {basis} (distinct : table.Nodup) (fits : table.length ≤ 64)
    (inside : ∀ need ∈ basis, Rollout.Includes table need) (seen : List Event) :
    wordHits table basis seen ↔ Rollout.Hits basis seen := by
  exact exists_congr fun need => and_congr_right fun member =>
    word_clause distinct fits (inside need member) seen

/-- The next plan can be chosen after the transfer and after any further
    notices. No earlier reports need replay at the new observer. -/
theorem word_transfer {b : Batch} {p : Policy} {es gs log own start cut z g}
    (ok : b.Checked p es) (wf : Rollout.WellFormed b es gs)
    (mine : z ∈ own) (pending : Notice.Pending es log z) (member : g ∈ gs)
    (fits : (Notice.watch (Notice.routes gs es log) own).length ≤ 64)
    (cover : Notice.Overlap (Notice.watch (Notice.routes gs es log) own) start cut)
    (h : Notice.History) (more : List Event) :
    let table := Notice.watch (Notice.routes gs es log) own
    let saved := Notice.snapshot table start (Notice.past cut h)
    let word := saved.foldl (clear table) (startWord table) &&&
      (Notice.live start h).foldl (clear table) (startWord table)
    (z ∈ g.hold → more.foldl (clear table) word &&& mask table (g.pending log) = 0#64) ↔
      Notice.Permit g log z (h.map Prod.fst ++ more) := by
  dsimp only
  rw [word_merge fits, ← List.foldl_append, ← Notice.restore wf cover h more z mine pending g member]
  refine imp_congr_right fun held => word_clause (Notice.distinct ok) fits ?_ _
  exact fun u hu => (Notice.mem_watch wf).mpr ⟨z,mine,pending,g,member,held,hu⟩

/-- Once the reply matches the owner's count, either party can answer
    each individual gate after any further sequence of reports. -/
theorem word_receipt {b : Batch} {p : Policy} {gs : List Rollout.Gate} {es log own a v : List Event}
    (ok : b.Checked p es) (wf : Rollout.WellFormed b es gs)
    (fits : (Receipt.table gs es log own).length ≤ 64)
    (sub : Rollout.Includes v a) :
    let table := Receipt.table gs es log own
    ones (a.foldl (clear table) (startWord table)) = Receipt.rank table v ↔
      Notice.Same gs es log own a v := by
  dsimp only
  rw [word_count (Notice.distinct ok) fits]
  exact Receipt.exact_iff wf sub

/-- Each publisher may receive different notices. Only notices matching
    the shared table must describe earlier visible events. -/
theorem word_run_iff {b : Batch} {p : Policy} {es gs log more basis} {table : List Event}
    (ok : b.Checked p es) (wf : Rollout.WellFormed b es gs)
    (minimal : Rollout.Basis gs log basis) (part : PrefixOfBatch es (log ++ more))
    (distinct : table.Nodup) (fits : table.length ≤ 64)
    (inside : ∀ need ∈ basis, Rollout.Includes table need) :
    Rollout.Run gs log more ↔
      ∀ pre z tail, more = pre ++ z :: tail → z ∈ Rollout.held gs es log →
        ∃ seen, (∀ e ∈ table, e ∈ seen → e ∈ pre) ∧ wordHits table basis seen := by
  have atStep (pre : List Event) z tail (eq : more = pre ++ z :: tail) :
      (z ∉ Rollout.held gs es log ∨ Rollout.Hits basis pre) ↔
      ∃ g ∈ gs, z.id ∈ g.hold.map Event.id →
        Batch.Subset (g.waitFor.map Event.id) ((log ++ pre).map Event.id) := by
    have reports : Rollout.Includes es more := fun e h => part.2 e (List.mem_append_right _ h)
    have disjoint := (List.nodup_append.mp (List.map_append ▸ part.1)).2.2
    have hz : z ∈ more := by simp [eq]
    exact Rollout.guard_iff ok wf minimal (fun e h => reports e (eq ▸ List.mem_append_left _ h))
      (reports z hz) fun h => disjoint _ h _ (List.mem_map.mpr ⟨z,hz,rfl⟩) rfl
  constructor
  · intro run pre z tail eq held
    exact ⟨pre,fun _ _ h => h, (word_hits distinct fits inside pre).mpr
      (((atStep pre z tail eq).mpr (run pre z tail eq)).resolve_left (fun h => h held))⟩
  intro live pre z tail eq
  apply (atStep pre z tail eq).mp
  by_cases held : z ∈ Rollout.held gs es log
  · obtain ⟨seen,truth,yes⟩ := live pre z tail eq held
    obtain ⟨need,member,all⟩ := (word_hits distinct fits inside seen).mp yes
    exact .inr ⟨need,member,fun e h => truth e (inside _ member e h) (all e h)⟩
  exact .inl held

namespace Reply
open Replies
variable {rs : List Notice.Route} {ds : List Group} {own a v : List Event}
  {z u : Event} {labels : List Nat} {n : Nat} {g : Group}

def bits (p : Nat → Bool) : BitVec 64 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 64 => p i.val)).cast (by simp)

private theorem bit (p : Nat → Bool) {i : Nat} (hi : i < 64) :
    (bits p).getLsbD i = p i := by
  simp only [bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left hi,Option.getD_some]

def live (ds keep : List Group) (labels : List Nat) (z : Event) (v : List Event) :=
  bits fun i => decide (i < labels.length) && below keep z (address ds v) i

def threshold (g : Group) (count : Nat) :=
  bits fun i => decide (count ≤ g.digit i)

def carrying (labels : List Nat) (m : Nat) :=
  bits fun i => decide (i < labels.length) && label labels i == m

theorem initial (plan : Layout rs own ds) {keep : List Group} (sub : keep ⊆ ds)
    (z : Event) (labels : List Nat) :
    live ds keep labels z [] = bits (fun i => decide (i < labels.length)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ok : below keep z (address ds []) i = true := by
    refine below_iff.mpr fun h hh _ => ?_
    rw [digit plan [] (sub hh)]
    have none : Receipt.rank h.sources [] = h.sources.length := by
      exact congrArg List.length (List.filter_eq_self.mpr (by simp))
    rw [Group.count,none,Nat.sub_self]
    exact Nat.zero_le _
  rw [live,bit _ hi,bit _ hi,ok,Bool.and_true]

/-- A routed notice changes at most one coordinate. Intersect the live
    word with one precomputed threshold. Duplicate notices are harmless. -/
theorem step (plan : Layout rs own ds) {keep : List Group} (sub : keep ⊆ ds)
    (hg : g ∈ keep) (mine : z ∈ g.owners) (event : u ∈ g.sources) (labels : List Nat) (v : List Event) :
    live ds keep labels z (u :: v) = live ds keep labels z v &&& threshold g (g.count (u :: v)) := by
  have more : Rollout.Includes (u :: v) v := fun _ he => List.mem_cons_of_mem _ he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [live,threshold,BitVec.getLsbD_and,bit _ hi,Bool.and_eq_true,decide_eq_true_eq,
    below_iff]
  constructor
  · rintro ⟨bound,all⟩
    refine ⟨⟨bound,fun h hh hz => ?_⟩,digit plan (u :: v) (sub hg) ▸ all g hg mine⟩
    specialize all h hh hz
    rw [digit plan _ (sub hh)] at all ⊢
    exact Nat.le_trans (Nat.sub_le_sub_left (Receipt.decreases h.sources more) _) all
  rintro ⟨⟨bound,all⟩,here⟩
  refine ⟨bound,fun h hh hz => ?_⟩
  rw [digit plan _ (sub hh)]
  by_cases eq : h = g
  · exact eq.symm ▸ here
  have absent : u ∉ h.sources := fun mem => eq (plan.apart h (sub hh) g (sub hg) u mem event)
  have same : Receipt.rank h.sources (u :: v) = Receipt.rank h.sources v := by
    refine congrArg List.length (List.filter_congr fun e he => ?_)
    simp [show e ≠ u from fun hu => absent (hu ▸ he)]
  specialize all h hh hz
  rwa [digit plan v (sub hh),Group.count,← same] at all

theorem test (fits : labels.length ≤ 64) (ds : List Group) (z : Event) (v : List Event) (m : Nat) :
    live ds ds labels z v &&& carrying labels m ≠ 0#64 ↔ accepts ds labels z v m = true := by
  simp only [accepts,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · intro nz
    apply Classical.byContradiction
    intro none
    apply nz
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [live,carrying,BitVec.getLsbD_and,bit _ hi,BitVec.getLsbD_zero,
      Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact none ⟨i,h.1.1,h.2.2,h.1.2⟩
  rintro ⟨i,hi,hit,le⟩ zero
  have eq := congrArg (fun w : BitVec 64 => w.getLsbD i) zero
  simp [live,carrying,bit _ (Nat.lt_of_lt_of_le hi fits),hi,hit,le] at eq

theorem exactTest (plan : Layout rs own ds) (code : valid ds own labels n = true)
    (fits : labels.length ≤ 64) (hz : z ∈ own) (prior : Broadcast.Seen (Notice.watch rs [z]) a v) :
    live ds ds labels z v &&& carrying labels (send ds labels a) ≠ 0#64 ↔
      Notice.Agree (Notice.watch rs [z]) a v :=
  (test fits ds z v _).trans (Replies.compare plan code hz prior)

/-- Notices covered by the snapshot leave the fixed word unchanged. -/
theorem skip (plan : Layout rs own ds) {allowed : List Event} (eligible : u ∈ allowed)
    (z : Event) (labels : List Nat) (v : List Event) :
    live ds (Snapshot.fixed ds allowed) labels z (u :: v) =
      live ds (Snapshot.fixed ds allowed) labels z v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [live,bit _ hi,Bool.and_eq_true,below_iff]
  refine and_congr_right fun _ => forall_congr' fun h => forall_congr' fun hh => ?_
  obtain ⟨hg,out⟩ := Snapshot.fixed_iff.mp hh
  have same : Receipt.rank h.sources (u :: v) = Receipt.rank h.sources v := by
    refine congrArg List.length (List.filter_congr fun e he => ?_)
    simp [show e ≠ u from fun hu => out e he (hu.symm ▸ eligible)]
  rw [digit plan _ hg,digit plan v hg,Group.count,Group.count,same]

def selectKey (keys : BitVec 64) :=
  if keys = 0#64 then none else some keys.ctz.toNat

/-- The first live bit selects exactly the key found by scanning the
    table in order, including the case where no key matches. -/
theorem select_eq (fits : labels.length ≤ 64) (ds : List Group) (allowed : List Event)
    (z : Event) (v : List Event) (m : Nat) :
    selectKey (live ds (Snapshot.fixed ds allowed) labels z v &&& carrying labels m) =
      (List.range labels.length).find? (Snapshot.matchesKey ds allowed labels z v m) := by
  let keys := live ds (Snapshot.fixed ds allowed) labels z v &&& carrying labels m
  have hit (i : Nat) : keys.getLsbD i = true ↔
      i < labels.length ∧ Snapshot.matchesKey ds allowed labels z v m i = true := by
    by_cases hi : i < 64
    · simp only [keys,live,carrying,BitVec.getLsbD_and,bit _ hi,Snapshot.matchesKey,
        Bool.and_eq_true,decide_eq_true_eq]
      grind
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬ i < labels.length by omega]
  change selectKey keys = _
  symm
  unfold selectKey
  split
  · rename_i zero
    exact List.find?_eq_none.mpr fun i h yes => by
      have one := (hit i).mpr ⟨List.mem_range.mp h,yes⟩
      simp [zero] at one
  rename_i nonzero
  obtain ⟨bound,yes⟩ := (hit _).mp (BitVec.getLsbD_true_ctz_of_ne_zero nonzero)
  refine List.find?_eq_some_iff_getElem.mpr ⟨yes,keys.ctz.toNat,by simpa,List.getElem_range _,?_⟩
  intro j lt
  rw [List.getElem_range]
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro h
  have one := (hit j).mpr ⟨by omega,h⟩
  rw [BitVec.getLsbD_false_of_lt_ctz lt] at one
  contradiction

private theorem remaining_at {d : List Event} (distinct : d.Nodup) (fits : d.length ≤ 64)
    (v : List Event) {i : Nat} (h : i < d.length) :
    (v.foldl (clear d) (startWord d)).getLsbD i = true ↔ d[i] ∉ v := by
  rw [remaining_iff fits v _ (Nat.lt_of_lt_of_le h fits)]
  refine ⟨fun no yes => no.2 d[i] yes (List.getElem_mem _) (distinct.idxOf_getElem i h),fun no => ⟨h,?_⟩⟩
  intro e he here eq
  have lt := List.idxOf_lt_length_iff.mpr here
  subst i
  exact no ((List.getElem_idxOf lt).symm ▸ he)

private theorem mask_at {d : List Event} (distinct : d.Nodup) (fits : d.length ≤ 64)
    (need : List Event) {i : Nat} (h : i < d.length) :
    (mask d need).getLsbD i = true ↔ d[i] ∈ need := by
  rw [mask,remaining_at distinct fits _ h]
  simp

/-- Each key stores only the eligible singleton events that it lacks.
    Intersect this mask with the departures actually visible here. -/
private theorem eligible_at {allowed : List Event} {i : Nat} (apart : Snapshot.Split ds allowed)
    (z : Event) (u : Event) (v : List Event) :
    u ∈ Snapshot.gaps ds z allowed i ∧ u ∈ v ↔
      u ∈ Snapshot.gaps ds z v i ∧ u ∈ allowed := by
  have one {g : Group} (hg : g.sources = [u]) (seen : List Event) :
      g.digit i < g.count seen ↔ g.digit i = 0 ∧ u ∈ seen := by
    by_cases hu : u ∈ seen <;> simp [Group.count,Receipt.rank,hg,hu]
  have singleton {g : Group} (hg : g ∈ ds) (hu : u ∈ g.sources) (lt : g.digit i < g.count allowed) :
      g.sources = [u] := by
    have yes : ∃ e ∈ g.sources, e ∈ allowed := by
      apply Classical.byContradiction
      intro no
      have all : Receipt.rank g.sources allowed = g.sources.length := by
        exact congrArg List.length (List.filter_eq_self.mpr (fun e he =>
          decide_eq_true fun h => no ⟨e,he,h⟩))
      rw [Group.count,all,Nat.sub_self] at lt
      exact Nat.not_lt_zero _ lt
    obtain ⟨e,he,ok⟩ := yes
    have only := apart _ hg e he ok
    rw [only] at hu
    exact apart _ hg _ (only ▸ hu) ((List.mem_singleton.mp hu).symm ▸ ok)
  simp only [Snapshot.gaps,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨g,⟨hg,live,lt⟩,hu⟩,seen⟩
    have same := one (singleton hg hu lt)
    obtain ⟨zero,yes⟩ := (same allowed).mp lt
    exact ⟨⟨g,⟨hg,live,(same v).mpr ⟨zero,seen⟩⟩,hu⟩,yes⟩
  rintro ⟨⟨g,⟨hg,live,lt⟩,hu⟩,yes⟩
  have same := one (apart _ hg _ hu yes)
  obtain ⟨zero,seen⟩ := (same v).mp lt
  exact ⟨⟨g,⟨hg,live,(same allowed).mpr ⟨zero,yes⟩⟩,hu⟩,seen⟩

def recoverWord (ds : List Group) (allowed : List Event) (labels : List Nat)
    (rs : List Notice.Route) (z : Event) (v : List Event) (m : Nat) :=
  let d := Notice.watch rs [z]
  let keys := live ds (Snapshot.fixed ds allowed) labels z v &&& carrying labels m
  (selectKey keys).map fun i =>
    mask d (Snapshot.gaps ds z allowed i) &&& ~~~(v.foldl (clear d) (startWord d))

theorem word_repair {allowed : List Event}
    (plan : Layout rs own ds) (apart : Snapshot.Split ds allowed)
    (code : Snapshot.valid ds own allowed labels n = true)
    (fits : labels.length ≤ 64) (distinct : (Notice.watch rs [z]).Nodup)
    (small : (Notice.watch rs [z]).length ≤ 64) (hz : z ∈ own)
    (prior : Broadcast.Seen (Notice.watch rs [z]) a v) :
    recoverWord ds allowed labels rs z v (send ds labels a) =
      (Snapshot.resolve ds allowed labels z v (send ds labels a)).map (mask (Notice.watch rs [z])) := by
  have exactSet := Snapshot.repair plan apart code hz prior
  unfold Snapshot.resolve at exactSet ⊢
  simp only [recoverWord,select_eq fits]
  cases found : (List.range labels.length).find? _ with
  | none => rfl
  | some i =>
    rw [found] at exactSet
    change Snapshot.Exact _ _ _ _ (some _) at exactSet
    obtain ⟨_,inside⟩ := exactSet
    simp only [Option.map_some,Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    apply Bool.eq_iff_iff.mpr
    by_cases h : k < (Notice.watch rs [z]).length
    · simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',Bool.eq_false_iff,hk,true_and,mask_at distinct small _ h,ne_eq,
        remaining_at distinct small _ h,Classical.not_not]
      rw [eligible_at apart]
      exact ⟨And.left,fun seen => ⟨seen,inside _ seen⟩⟩
    simp only [BitVec.getLsbD_and,Bool.and_eq_true,mask,remaining_iff small _ k hk,h,false_and]

/-- Intersect the required word with the notices absent from the
    snapshot. Installation also requires the current handoff binding. -/
theorem word_snapshot {allowed cut : List Event}
    (plan : Layout rs own ds) (apart : Snapshot.Split ds allowed)
    (code : Snapshot.valid ds own allowed labels n = true)
    (fits : labels.length ≤ 64) (distinct : (Notice.watch rs [z]).Nodup)
    (small : (Notice.watch rs [z]).length ≤ 64) (hz : z ∈ own)
    (prior : Broadcast.Seen (Notice.watch rs [z]) a v)
    (eligible : Broadcast.Seen (Notice.watch rs [z]) cut allowed)
    (visible : Broadcast.Seen (Notice.watch rs [z]) cut v) :
    let d := Notice.watch rs [z]
    (∃ word, recoverWord ds allowed labels rs z v (send ds labels a) = some word ∧
      cut.foldl (clear d) (startWord d) &&& word = 0#64) ↔ Notice.Agree d (cut ++ a) v := by
  dsimp only
  have result := Snapshot.repair plan apart code hz prior
  rw [word_repair plan apart code fits distinct small hz prior,
    ← Snapshot.covered_iff result prior eligible visible]
  cases ans : Snapshot.resolve ds allowed labels z v (send ds labels a) with
  | none => simp [Snapshot.Covered]
  | some need =>
    rw [ans] at result
    have inside : Rollout.Includes (Notice.watch rs [z]) need :=
      fun e he => ((result.1 e).mp he).1
    simp [Snapshot.Covered,word_clause distinct small inside]

/-- Recheck any projection against an earlier table. One bit per
    address survives both bounds on every original group. -/
def window (ds : List Group) (lo hi : List Event) :=
  bits (Recheck.fits ds lo hi)

theorem window_step (ds : List Group) (g : Group) (lo hi : List Event) :
    window (g :: ds) lo hi =
      window ds lo hi &&& threshold g (g.count lo) &&& ~~~(threshold g (g.count hi + 1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i index
  simp only [window,threshold,BitVec.getLsbD_and,BitVec.getLsbD_not,bit _ index,index]
  apply Bool.eq_iff_iff.mpr
  simp only [Recheck.fits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not]
  grind

def candidates (ds : List Group) (labels : List Nat) (m : Nat) (lo hi : List Event) :=
  carrying labels m &&& window ds lo hi

private theorem any_key {p : Nat → Bool} (small : labels.length ≤ 64)
    (size : labels.length = width ds) (m : Nat) (lo hi : List Event) :
    candidates ds labels m lo hi &&& bits p ≠ 0#64 ↔
      ∃ i, i < width ds ∧ label labels i = m ∧ Recheck.fits ds lo hi i = true ∧ p i = true := by
  constructor
  · intro nz
    apply Classical.byContradiction
    intro none
    apply nz
    apply BitVec.eq_of_getLsbD_eq
    intro i index
    simp only [candidates,window,carrying,BitVec.getLsbD_and,bit _ index,BitVec.getLsbD_zero,
      Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,size] at h
    exact none ⟨i,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  rintro ⟨i,index,eq,le,hp⟩ zero
  have inside : i < labels.length := size.symm ▸ index
  have eqn := congrArg (fun w : BitVec 64 => w.getLsbD i) zero
  simp [candidates,window,carrying,bit _ (Nat.lt_of_lt_of_le inside small),inside,hp,eq,le] at eqn

theorem any_report (small : labels.length ≤ 64) (size : labels.length = width ds)
    (domain lo hi : List Event) (m : Nat) :
    (Recheck.valid domain lo hi = true ∧ candidates ds labels m lo hi ≠ 0#64) ↔
      Recheck.possible domain ds labels lo hi m = true := by
  have full : ∀ w : BitVec 64, w &&& bits (fun _ => true) = w := by
    intro w
    apply BitVec.eq_of_getLsbD_eq
    intro i index
    rw [BitVec.getLsbD_and,bit _ index,Bool.and_true]
  have iff := any_key (p := fun _ => true) small size m lo hi
  simpa [full,Recheck.possible] using and_congr_right
    (a := Recheck.valid domain lo hi = true) fun _ => iff

theorem uncertain {q : Recheck.Query} (plan : q.Checked rs own)
    (small : q.labels.length ≤ 64) (size : q.labels.length = width q.groups)
    (member : g ∈ q.groups) (source : u ∈ g.sources) (here : u ∈ q.row) (seen : u ∈ q.visible) :
    candidates q.groups q.labels q.message [] q.upper &&& ~~~(threshold g (g.count q.upper)) ≠ 0#64 ↔
      u ∈ q.missing := by
  have below : ~~~(threshold g (g.count q.upper)) = bits (fun i => decide (g.digit i < g.count q.upper)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i index
    simp only [threshold,BitVec.getLsbD_not,bit _ index,index]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [below,any_key small size,Recheck.Query.in_group plan member source here seen]
  simp

#print axioms window_step
#print axioms any_report
#print axioms uncertain
#print axioms initial
#print axioms step
#print axioms exactTest
#print axioms skip
#print axioms select_eq
#print axioms word_repair
#print axioms word_snapshot
end Reply

#print axioms word_receipt
#print axioms word_transfer
#print axioms word_run_iff
#print axioms word_order_iff
#print axioms word_commit
#print axioms word_exact
#print axioms commit
#print axioms lower

end Koto.Gallery
