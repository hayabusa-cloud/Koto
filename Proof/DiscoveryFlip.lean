import Proof.DiscoverySnapshot

/-! A report marks the withdrawals it has observed. A change may
    affect a publisher only when that publisher sees both a loss and
    a gain outside its snapshot. Find all reversible changes at once. -/
namespace Koto.Discovery.Pairing
open Replies

abbrev Mark := Group → Bool

def free (allowed : List Event) (g : Group) :=
  !g.sources.any fun e => decide (e ∈ allowed)

def both (allowed : List Event) (x : Mark) (s : List Group) (z : Event) :=
  [false,true].all fun b => s.any fun g =>
    g.owners.contains z && free allowed g && x g == b

def trim (allowed : List Event) (x : Mark) (s : List Group) :=
  s.filter fun g => g.owners.all (both allowed x s)

def settle (allowed : List Event) (x : Mark) : Nat → List Group → List Group
  | 0, s => s
  | n+1, s =>
    let t := trim allowed x s
    if t.length = s.length then s else settle allowed x n t

def core (allowed : List Event) (x : Mark) (ds : List Group) :=
  settle allowed x ds.length ds

def Stable (allowed : List Event) (x : Mark) (s : List Group) :=
  ∀ g ∈ s, ∀ z ∈ g.owners, ∀ b : Bool,
    ∃ h ∈ s, z ∈ h.owners ∧ free allowed h = true ∧ x h = b

variable {allowed : List Event} {x y : Mark} {s t ds : List Group} {g : Group}

private theorem survives : g ∈ trim allowed x s ↔
    g ∈ s ∧ ∀ z ∈ g.owners, ∀ b : Bool,
      ∃ h ∈ s, z ∈ h.owners ∧ free allowed h = true ∧ x h = b := by
  simp only [trim,both,List.mem_filter,List.all_eq_true,List.any_eq_true,
    Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
  have bothBits : ∀ b : Bool, b ∈ [false,true] := by decide
  simp only [bothBits,true_implies,and_assoc]

private theorem settles {n : Nat} (fuel : s.length ≤ n) :
    let u := settle allowed x n s
    u ⊆ s ∧ Stable allowed x u ∧ ∀ v, v ⊆ s → Stable allowed x v → v ⊆ u := by
  induction n generalizing s with
  | zero =>
    have empty : s = [] := by simpa using fuel
    simp [settle,empty,Stable]
  | succ n ih =>
    have sub : (trim allowed x s).Sublist s := List.filter_sublist
    simp only [settle]
    split
    · rename_i same
      have eq := sub.eq_of_length same
      refine ⟨List.Subset.refl _,fun g hg => ?_,fun _ h _ => h⟩
      exact (survives.mp (show g ∈ trim allowed x s by rwa [eq])).2
    · rename_i shorter
      have := sub.length_le
      obtain ⟨inside,stable,largest⟩ := ih (s := trim allowed x s) (by omega)
      refine ⟨fun _ h => sub.subset (inside h),stable,fun v hv ok => largest v ?_ ok⟩
      intro g hg
      refine survives.mpr ⟨hv hg,fun z hz b => ?_⟩
      obtain ⟨h,hh,rest⟩ := ok g hg z hz b
      exact ⟨h,hv hh,rest⟩

theorem greatest :
    let u := core allowed x ds
    u ⊆ ds ∧ Stable allowed x u ∧ ∀ v, v ⊆ ds → Stable allowed x v → v ⊆ u :=
  settles (Nat.le_refl _)

def diff (ds : List Group) (x y : Mark) := ds.filter fun g => x g != y g

def flip (x : Mark) (s : List Group) : Mark :=
  fun g => if g ∈ s then !x g else x g

private theorem flip_diff (sub : s ⊆ ds) : g ∈ diff ds x (flip x s) ↔ g ∈ s := by
  simp only [diff,List.mem_filter,bne_iff_ne,flip]
  by_cases h : g ∈ s <;> simp [h]
  exact sub h

theorem contained (ok : Stable allowed x (diff ds x y)) :
    diff ds x y ⊆ core allowed x ds :=
  greatest.2.2 _ (fun _ h => (List.mem_filter.mp h).1) ok

/-- The change itself supplies witnesses on affected rows. Every
    other row keeps its original witnesses. -/
private theorem transport (large : Stable allowed x s)
    (ok : Stable allowed y (diff ds x y)) (inside : s ⊆ ds)
    (sub : diff ds x y ⊆ s) : Stable allowed y s := by
  intro g hg z hz b
  obtain ⟨h,hh,owner,fixed,eq⟩ := large g hg z hz b
  by_cases same : x h = y h
  · exact ⟨h,hh,owner,fixed,same.symm.trans eq⟩
  obtain ⟨r,hr,rest⟩ := ok h (List.mem_filter.mpr ⟨inside hh,bne_iff_ne.mpr same⟩) z owner b
  exact ⟨r,sub hr,rest⟩

theorem reverseStable (ok : Stable allowed x (diff ds x y)) :
    Stable allowed y (diff ds x y) := by
  intro g hg z hz b
  obtain ⟨h,hh,owner,fixed,eq⟩ := ok g hg z hz (!b)
  have ne := bne_iff_ne.mp (List.mem_filter.mp hh).2
  exact ⟨h,hh,owner,fixed,by cases b <;> grind⟩

theorem invariant (ok : Stable allowed x (diff ds x y)) :
    g ∈ core allowed x ds ↔ g ∈ core allowed y ds := by
  have keep : ∀ a b : Mark, Stable allowed a (diff ds a b) →
      core allowed a ds ⊆ core allowed b ds := by
    intro a b h
    obtain ⟨sub,live,_⟩ := greatest (allowed := allowed) (x := a) (ds := ds)
    exact greatest.2.2 _ sub (transport live (reverseStable h) sub (contained h))
  have symm : diff ds y x = diff ds x y := by simp [diff,bne_comm]
  exact ⟨fun h => keep x y ok h,fun h => keep y x (symm.symm ▸ reverseStable ok) h⟩

def mate (allowed : List Event) (ds : List Group) (x : Mark) :=
  flip x (core allowed x ds)

theorem admissible : Stable allowed x (diff ds x (mate allowed ds x)) := by
  obtain ⟨inside,live,_⟩ := greatest (allowed := allowed) (x := x) (ds := ds)
  intro g hg z hz b
  obtain ⟨h,hh,rest⟩ := live g ((flip_diff inside).mp hg) z hz b
  exact ⟨h,(flip_diff inside).mpr hh,rest⟩

theorem involution : mate allowed ds (mate allowed ds x) = x := by
  funext g
  have same := invariant (g := g) (admissible (x := x) (allowed := allowed) (ds := ds))
  unfold mate at *
  by_cases h : g ∈ core allowed x ds <;> simp [flip,← same,h]

end Koto.Discovery.Pairing
