import Proof.DiscoveryFlip
import Proof.DiscoveryRepair

/-! With one digit per withdrawal, a second answer can recover
    the whole report. Pairs are forced to be disjoint. -/
namespace Koto.Discovery.Pairing
open Notice Replies

variable {rs : List Route} {own allowed a b : List Event}
  {ds : List Group} {g : Group} {z u : Event} {i j : Nat}

def Binary (ds : List Group) := ∀ g ∈ ds, g.sources.length = 1

def marks (i : Nat) : Mark := fun g => decide (g.digit i = 1)

private theorem bit (one : Binary ds) (hg : g ∈ ds) (i : Nat) : g.digit i < 2 := by
  rw [Group.digit,Group.base,one _ hg]
  exact Nat.mod_lt _ (by decide)

private theorem present (one : Binary ds) (plan : Layout rs own ds)
    (hg : g ∈ ds) (hu : u ∈ g.sources) :
    marks (address ds a) g = true ↔ u ∈ a := by
  obtain ⟨v,eq⟩ := List.length_eq_one_iff.mp (one _ hg)
  rw [eq,List.mem_singleton] at hu
  subst v
  simp only [marks,digit plan _ hg,Group.count,Receipt.rank,eq]
  by_cases h : u ∈ a <;> simp [h]

theorem recover (one : Binary ds) (plan : Layout rs own ds)
    (eq : address ds a = address ds b) :
    Agree (watch rs own) a b := by
  intro u h
  simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨r,⟨hr,z,hz,owner⟩,rfl⟩ := h
  have row : r.1 ∈ watch rs [z] := by
    simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,
      decide_eq_true_eq,List.mem_singleton]
    exact ⟨r,⟨hr,z,hz,rfl⟩,rfl⟩
  obtain ⟨g,hg,_,hu⟩ := plan.full z owner _ row
  rw [← present one plan hg hu,← present (a := b) one plan hg hu,eq]

theorem code_eq (one : Binary ds) (plan : Layout rs own ds)
    (left : i < width ds) (right : j < width ds)
    (same : ∀ g ∈ ds, marks i g = marks j g) : i = j := by
  refine (roundtrip [] plan left).symm.trans (address_of_counts plan right ?_)
  intro g hg
  have h := same g hg
  simp [marks] at h
  have := bit one hg i
  have := bit one hg j
  rw [← digit plan _ hg,roundtrip [] plan left]
  omega

private theorem fails : below ds z i j ≠ true ↔
    ∃ g ∈ ds, z ∈ g.owners ∧ g.digit j < g.digit i := by
  simp [below_iff]

private theorem loss (one : Binary ds)
    (le : below (Snapshot.fixed ds allowed) z i j ≠ true) :
    ∃ g ∈ diff ds (marks i) (marks j), z ∈ g.owners ∧ free allowed g = true ∧
      marks i g = true ∧ marks j g = false := by
  obtain ⟨g,hg,hz,lt⟩ := fails.mp le
  obtain ⟨mem,ok⟩ := Snapshot.fixed_iff.mp hg
  have := bit one mem i
  have hi : marks i g = true := decide_eq_true (by omega)
  have hj : marks j g = false := decide_eq_false (by omega)
  exact ⟨g,List.mem_filter.mpr ⟨mem,by simp [hi,hj]⟩,hz,(List.mem_filter.mp hg).2,hi,hj⟩

private theorem changed
    (h : g ∈ diff ds (marks i) (marks j)) (hz : z ∈ g.owners) :
    below ds z i j ≠ true ∨ below ds z j i ≠ true := by
  obtain ⟨hg,differs⟩ := List.mem_filter.mp h
  simp only [bne_iff_ne,marks] at differs
  rcases Nat.lt_trichotomy (g.digit i) (g.digit j) with lt|eq|gt
  · exact Or.inr (fails.mpr ⟨g,hg,hz,lt⟩)
  · exact False.elim (differs (by rw [eq]))
  exact Or.inl (fails.mpr ⟨g,hg,hz,gt⟩)

/-- Affected owners need both directions of change on the fixed
    events, even if the changed event itself is eligible. -/
theorem stable_iff (one : Binary ds) (plan : Layout rs own ds) :
    Snapshot.compatible ds own allowed i j = true ↔
      Stable allowed (marks i) (diff ds (marks i) (marks j)) := by
  rw [Snapshot.compatible_iff]
  constructor
  · intro law g hg z hz b
    have owner := (plan.scope g (List.mem_filter.mp hg).1).2.2 z hz
    obtain ⟨a,c⟩ := law _ owner
    have weak : ∀ x y, below ds z x y = true → below (Snapshot.fixed ds allowed) z x y = true :=
      fun _ _ eq => below_iff.mpr fun u h => below_iff.mp eq _ (Snapshot.fixed_iff.mp h).1
    have bothWays : below (Snapshot.fixed ds allowed) z i j ≠ true ∧
        below (Snapshot.fixed ds allowed) z j i ≠ true := by
      rcases changed hg hz with h|h
      · exact ⟨mt (fun e => c (weak _ _ (a e))) h,mt c h⟩
      exact ⟨mt a h,mt (fun e => a (weak _ _ (c e))) h⟩
    cases b
    · obtain ⟨u,hu,live,fixed,_,off⟩ := loss one bothWays.2
      exact ⟨u,by simpa [diff,bne_comm] using hu,live,fixed,off⟩
    obtain ⟨u,hu,live,fixed,on,_⟩ := loss one bothWays.1
    exact ⟨u,hu,live,fixed,on⟩
  intro live z _
  have force : ∀ x y, Stable allowed (marks x) (diff ds (marks x) (marks y)) →
      below (Snapshot.fixed ds allowed) z x y = true → below ds z y x = true := by
    intro x y stable le
    apply Classical.byContradiction
    intro no
    obtain ⟨t,ht,hz,lt⟩ := fails.mp no
    have := bit one ht y
    have mem : t ∈ diff ds (marks x) (marks y) := by
      simp [diff,marks,ht]
      omega
    obtain ⟨r,hr,owner,keep,yes⟩ := stable t mem z hz true
    obtain ⟨here,ne⟩ := List.mem_filter.mp hr
    have edge := below_iff.mp le r (List.mem_filter.mpr ⟨here,keep⟩) owner
    have := bit one here y
    simp [marks] at yes ne
    omega
  exact ⟨force i j live,force j i (by simpa [diff,bne_comm] using reverseStable live)⟩

def events (ds : List Group) (x : Mark) :=
  (ds.filter x).flatMap Group.sources

theorem reads (one : Binary ds) (plan : Layout rs own ds)
    (x : Mark) (hg : g ∈ ds) :
    marks (address ds (events ds x)) g = x g := by
  obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp (one _ hg)
  have hu : u ∈ g.sources := by simp [eq]
  apply Bool.eq_iff_iff.mpr
  rw [present one plan hg hu]
  constructor
  · intro mem
    obtain ⟨h,hh,he⟩ := List.mem_flatMap.mp mem
    obtain ⟨inside,yes⟩ := List.mem_filter.mp hh
    rw [plan.apart g hg h inside u hu he]
    exact yes
  exact fun yes => List.mem_flatMap.mpr ⟨g,List.mem_filter.mpr ⟨hg,yes⟩,hu⟩

def partner (ds : List Group) (allowed : List Event) (i : Nat) :=
  address ds (events ds (mate allowed ds (marks i)))

def alone (ds : List Group) (allowed : List Event) (i : Nat) :=
  (core allowed (marks i) ds).isEmpty

private theorem actual (one : Binary ds) (plan : Layout rs own ds) :
    diff ds (marks i) (marks (partner ds allowed i)) = diff ds (marks i) (mate allowed ds (marks i)) := by
  exact List.filter_congr fun _ hg => by rw [partner,reads one plan _ hg]

theorem paired (one : Binary ds) (plan : Layout rs own ds) :
    Snapshot.compatible ds own allowed i (partner ds allowed i) = true := by
  rw [stable_iff one plan,actual one plan]
  exact admissible

theorem forced (one : Binary ds) (plan : Layout rs own ds)
    (hi : i < width ds) (hj : j < width ds)
    (only : alone ds allowed i = true) (ok : Snapshot.compatible ds own allowed i j = true) :
    i = j := by
  apply code_eq one plan hi hj
  intro g hg
  apply Classical.byContradiction
  intro ne
  have sub := contained ((stable_iff one plan).mp ok)
  have mem := sub (List.mem_filter.mpr ⟨hg,bne_iff_ne.mpr ne⟩)
  rw [List.isEmpty_iff.mp only] at mem
  contradiction

theorem self_iff (one : Binary ds) (plan : Layout rs own ds) (hi : i < width ds) :
    partner ds allowed i = i ↔ alone ds allowed i = true := by
  refine ⟨fun eq => ?_,fun only => (forced one plan hi (limit _ _) only (paired one plan)).symm⟩
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g hg
  have mem := (greatest (x := marks i) (allowed := allowed) (ds := ds)).1 hg
  have e := reads one plan (mate allowed ds (marks i)) mem
  unfold partner at eq
  rw [eq] at e
  simp [mate,flip,hg] at e

theorem back (one : Binary ds) (plan : Layout rs own ds) (hi : i < width ds) :
    partner ds allowed (partner ds allowed i) = i := by
  apply code_eq one plan (limit _ _) hi
  intro g hg
  have h := (stable_iff one plan).mp (paired (allowed := allowed) (i := i) one plan)
  have live := invariant (g := g) h
  unfold partner at *
  rw [reads one plan _ hg]
  simp only [mate,flip] at *
  rw [reads one plan _ hg]
  by_cases here : g ∈ core allowed (marks i) ds <;> simp [flip,← live,here]

end Koto.Discovery.Pairing
