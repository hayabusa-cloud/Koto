import Proof.ReviewDepth

/-! Compare all numbers of quiet replies before a deep resumption owes a close. -/

namespace Koto.OpenHandler.Discard.Recursive.ReviewDepth
open ResumedClose (Probe)
variable {A Q P : Type} [DecidableEq A]

private theorem prefixed (p : Probe A) (n : Nat) (u v : List A) (b : Boundary) (free : p.review ∉ u) :
    exposed p (n+1) (u ++ p.review::v) b = exposed p n v b := by
  induction u with
  | nil => simp [exposed]
  | cons a u ih =>
    have ⟨ne,rest⟩ : p.review ≠ a ∧ p.review ∉ u := by simpa using free
    simpa [exposed,Ne.symm ne] using ih rest

private theorem split_review (p : Probe A) (n : Nat) (w : List A) (b : Boundary) (yes : exposed p (n+1) w b = true) :
    ∃ u v, w = u ++ p.review::v ∧ p.review ∉ u ∧ exposed p n v b = true := by
  induction w with
  | nil => simp [exposed] at yes
  | cons a w ih =>
    by_cases same : a = p.review
    · subst a
      exact ⟨[],w,rfl,by simp,by simpa [exposed] using yes⟩
    · obtain ⟨u,v,rfl,free,rest⟩ := ih (by simpa [exposed,same] using yes)
      exact ⟨a::u,v,rfl,by simp [Ne.symm same,free],rest⟩

private def FirstReview (g : Graph A Q) (p : Probe A) (q t : Q) : Prop :=
  ∃ u, p.review ∉ u ∧ (u ++ [p.review]).foldl g.step (some q) = some t

private theorem possible_succ (g : Graph A Q) (p : Probe A) (n : Nat) (q : Q) :
    Possible g p (n+1) q ↔ ∃ t, FirstReview g p q t ∧ Possible g p n t := by
  constructor
  · rintro ⟨w,b,path,yes⟩
    obtain ⟨u,v,rfl,free,rest⟩ := split_review p n w b yes
    have joined : g.visible (v.foldl g.step ((u ++ [p.review]).foldl g.step (some q))) b = true := by
      simpa [← List.foldl_append] using path
    cases e : (u ++ [p.review]).foldl g.step (some q) with
    | none =>
      rw [e,g.dead] at joined
      cases b <;> contradiction
    | some t => exact ⟨t,⟨u,free,e⟩,v,b,e ▸ joined,rest⟩
  · rintro ⟨t,⟨u,free,path⟩,v,b,rest,yes⟩
    refine ⟨u ++ p.review::v,b,?_,(prefixed p n u v b free).trans yes⟩
    rw [show u ++ p.review::v = (u ++ [p.review]) ++ v by simp,List.foldl_append,path]
    exact rest

theorem possible_of_le (g : Graph A Q) (p : Probe A) (q : Q) {n m : Nat} (le : n ≤ m) :
    Possible g p m q → Possible g p n q := by
  induction le with
  | refl => exact id
  | step _ ih =>
    rintro ⟨w,b,path,seen⟩
    exact ih ⟨w,b,path,lower p _ w b seen⟩

private def Stable (g : Graph A Q) (p : Probe A) (n : Nat) : Prop :=
  ∀ q, Possible g p n q ↔ Possible g p (n+1) q

private theorem stable_next (g : Graph A Q) (p : Probe A) (n : Nat) (eq : Stable g p n) :
    Stable g p (n+1) := by
  intro q
  exact (possible_succ g p n q).trans <| (exists_congr (fun t => and_congr_right (fun _ => eq t))).trans
    (possible_succ g p (n+1) q).symm

/-- After as many reviews as the old graph has state entries, its set of
    states capable of exposing an exit is stable at every greater depth. -/
theorem stabilizes (g : Graph A Q) (p : Probe A) {n : Nat} (bound : g.states.values.length ≤ n) (q : Q) :
    Possible g p n q ↔ Possible g p g.states.values.length q := by
  classical
  let members (n : Nat) := g.states.values.filter (fun q => decide (Possible g p n q))
  have less (i : Nat) (strict : ¬Stable g p i) : (members (i+1)).length < (members i).length := by
    have witness : ∃ t, Possible g p i t ∧ ¬Possible g p (i+1) t := by
      apply Classical.byContradiction
      intro no
      exact strict (fun t => ⟨fun h => Classical.byContradiction (fun miss => no ⟨t,h,miss⟩),possible_of_le g p t (Nat.le_succ i)⟩)
    obtain ⟨t,before,after⟩ := witness
    have cut : (members i).filter (fun t => decide (Possible g p (i+1) t)) = members (i+1) := by
      unfold members
      rw [List.filter_filter]
      congr 1; funext x
      by_cases h : Possible g p (i+1) x
      · simp [h,possible_of_le g p x (Nat.le_succ i) h]
      · simp [h]
    rw [← cut]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨t,by simp [members,g.states.covers,before],by simp [after]⟩
  have descents (i : Nat) (strict : ¬Stable g p i) : (members (i+1)).length + (i+1) ≤ (members 0).length := by
    induction i with
    | zero => exact less 0 strict
    | succ i ih =>
      have prior := ih (fun eq => strict (stable_next g p i eq))
      have drop := less (i+1) strict
      omega
  have base : Stable g p g.states.values.length := by
    apply Classical.byContradiction
    intro bad
    have impossible := descents _ bad
    have maxSize : (members 0).length ≤ g.states.values.length := List.length_filter_le ..
    omega
  have later (k : Nat) (hk : g.states.values.length ≤ k) : Stable g p k := by
    induction hk with
    | refl => exact base
    | step _ ih => exact stable_next g p _ ih
  induction bound with
  | refl => rfl
  | step hn ih => exact ((later _ hn) q).symm.trans ih

/-- The greatest number of reviews before a possible exit, or an unbounded
    number. Zero also describes a callback that cannot exit at all. -/
inductive Capacity where
  | finite (count : Nat)
  | unbounded
  deriving DecidableEq, Repr

def Capacity.admits : Capacity → Nat → Prop
  | .finite n,skip => n ≤ skip
  | .unbounded,_ => False

def Capacity.Covers : Capacity → Capacity → Prop
  | .unbounded,_ => True
  | .finite n,.finite m => m ≤ n
  | .finite _,.unbounded => False

private theorem covers_iff (old new : Capacity) :
    old.Covers new ↔ ∀ skip, old.admits skip → new.admits skip := by
  cases old with
  | unbounded => cases new <;> simp [Capacity.Covers,Capacity.admits]
  | finite n =>
    cases new with
    | finite m => exact ⟨fun h _ le => Nat.le_trans h le,fun h => h n (Nat.le_refl _)⟩
    | unbounded => exact ⟨False.elim,fun h => h n (Nat.le_refl _)⟩

variable [DecidableEq Q] (alphabet : Enumeration A) (g : Graph A Q)

private def firstSafe (p : Probe A) :=
  (List.range g.states.values.length).find? (fun skip => (finding alphabet g p skip).isNone)

def capacity (p : Probe A) : Capacity :=
  (firstSafe alphabet g p).elim .unbounded .finite

theorem finite_bound (p : Probe A) {k : Nat} (h : capacity alphabet g p = .finite k) :
    k < g.states.values.length := by
  cases e : firstSafe alphabet g p with
  | none => simp [capacity,e] at h
  | some j =>
    obtain rfl : j = k := by simpa [capacity,e] using h
    exact List.mem_range.mp (List.mem_of_find?_eq_some e)

private theorem clear_iff (p : Probe A) (k : Nat) :
    (finding alphabet g p k).isNone = true ↔ ¬Possible g p (k+1) g.initial :=
  Option.isNone_iff_eq_none.trans (finding_none alphabet g p k)

theorem capacity_exact (p : Probe A) (skip : Nat) :
    (capacity alphabet g p).admits skip ↔ ¬Possible g p (skip+1) g.initial := by
  cases e : firstSafe alphabet g p with
  | none =>
    have bounded := List.find?_range_eq_none.mp e
    have witness (i : Nat) (hi : i < g.states.values.length) : Possible g p (i+1) g.initial := by
      apply Classical.byContradiction; intro miss
      have blocked := bounded i hi
      simp [(clear_iff alphabet g p i).mpr miss] at blocked
    have possible : Possible g p (skip+1) g.initial := by
      by_cases less : skip < g.states.values.length
      · exact witness skip less
      · have pos := List.length_pos_of_mem (g.states.covers g.initial)
        have atLimit := witness (g.states.values.length-1) (by omega)
        rw [show g.states.values.length-1+1 = g.states.values.length by omega] at atLimit
        exact (stabilizes g p (n := skip+1) (by omega) _).mpr atLimit
    simp [capacity,e,Capacity.admits,possible]
  | some k =>
    obtain ⟨safe,_,earlier⟩ := List.find?_range_eq_some.mp e
    simp only [capacity,e,Option.elim_some,Capacity.admits]
    constructor
    · exact fun le yes => (clear_iff alphabet g p k).mp safe (possible_of_le g p g.initial (Nat.succ_le_succ le) yes)
    · intro no
      apply Nat.le_of_not_gt; intro lt
      have blocked := earlier skip lt
      simp [(clear_iff alphabet g p skip).mpr no] at blocked

/-- Two reports suffice to compare every finite number of quiet replies for
    this review and stop, without sharing a graph or a saved handler stack. -/
theorem covers [DecidableEq P] (new : Graph A P) (p : Probe A) {R : A → Type} (r : R p.review) :
    (capacity alphabet g p).Covers (capacity alphabet new p) ↔
    ∀ skip, Allows g.source (stack p r skip) → Allows new.source (stack p r skip) := by
  simp only [covers_iff,allows_iff,capacity_exact]

structure Witness (A : Type) where
  probe : Probe A
  skip : Nat
  cut : Search.Finding A
  deriving DecidableEq, Repr

variable [DecidableEq P] (new : Graph A P) {R : A → Type} (reply : (a : A) → Option (R a))

private def tryProbe (p : Probe A) : Option (Witness A) :=
  if (reply p.review).isSome then
    match capacity alphabet g p with
    | .unbounded => none
    | .finite skip => (finding alphabet new p skip).map (fun d => ⟨p,skip,d⟩)
  else none

/-- Find a typed separating receiver. For each probe only the first quiet
    depth admitted by the old graph needs to be tested on the replacement. -/
def difference := (ResumedClose.probes alphabet).findSome? (tryProbe alphabet g new reply)

theorem difference_some {x : Witness A} (hit : difference alphabet g new reply = some x) :
    ∃ r : R x.probe.review, reply x.probe.review = some r ∧ capacity alphabet g x.probe = .finite x.skip ∧
      Allows g.source (stack x.probe r x.skip) ∧ new.source.cut x.cut.word x.cut.boundary ∧
      install (stack x.probe r x.skip) (fun _ _ => true) (x.cut.word.map some) x.cut.boundary = false := by
  obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some hit
  unfold tryProbe at found
  split at found
  next yes =>
    obtain ⟨r,sup⟩ := Option.isSome_iff_exists.mp yes
    cases e : capacity alphabet g p with
    | unbounded => simp [e] at found
    | finite n =>
      rw [e] at found
      obtain ⟨d,bad,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨r,sup,e,(allows_iff ..).mpr ((capacity_exact alphabet g p n).mp (by simp [e,Capacity.admits])),
        finding_some alphabet new p n r bad⟩
  next => contradiction

theorem difference_none : difference alphabet g new reply = none ↔
    ∀ (p : Probe A) (r : R p.review), reply p.review = some r →
      ∀ skip, Allows g.source (stack p r skip) → Allows new.source (stack p r skip) := by
  constructor
  · intro clear p r supplied skip old
    have no := List.findSome?_eq_none_iff.mp clear p (ResumedClose.mem_probes alphabet p)
    have admitted := (capacity_exact alphabet g p skip).mpr ((allows_iff ..).mp old)
    cases e : capacity alphabet g p with
    | unbounded => simp [e,Capacity.admits] at admitted
    | finite n =>
      have le : n ≤ skip := by simpa [e,Capacity.admits] using admitted
      have noCut : finding alphabet new p n = none := by simpa [tryProbe,supplied,e] using no
      exact (allows_iff ..).mpr (fun yes => (finding_none alphabet new p n).mp noCut
        (possible_of_le new p new.initial (Nat.succ_le_succ le) yes))
  · intro all
    cases e : difference alphabet g new reply with
    | none => rfl
    | some x =>
      obtain ⟨r,sup,_,old,cut,bad⟩ := difference_some alphabet g new reply e
      rw [(all x.probe r sup x.skip old).2 _ _ cut] at bad
      contradiction

end Koto.OpenHandler.Discard.Recursive.ReviewDepth
