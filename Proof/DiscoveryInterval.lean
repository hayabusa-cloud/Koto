import Proof.DiscoveryReplies

/-! Inverting a count table under partial observations. The production
    test scans keys. The witness construction is only needed for proof. -/
namespace Koto.Discovery.Recheck
open Rollout Notice Broadcast Replies

variable {rs : List Route} {own lo hi a domain : List Event}
  {ds : List Group} {labels : List Nat} {g : Group} {i m : Nat}

def Within (domain lo hi a : List Event) :=
  Includes domain a ∧ Includes a lo ∧ Includes hi a

def fits (ds : List Group) (lo hi : List Event) (i : Nat) :=
  ds.all fun g => decide (g.count lo ≤ g.digit i ∧ g.digit i ≤ g.count hi)

def valid (domain lo hi : List Event) :=
  lo.all fun u => domain.contains u && hi.contains u

def possible (domain : List Event) (ds : List Group) (labels : List Nat)
    (lo hi : List Event) (m : Nat) :=
  valid domain lo hi && (List.range (width ds)).any fun i =>
    label labels i == m && fits ds lo hi i

theorem valid_iff : valid domain lo hi = true ↔ Includes domain lo ∧ Includes hi lo := by
  simp only [valid,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem,Includes]
  grind

theorem fits_iff : fits ds lo hi i = true ↔
    ∀ g ∈ ds, g.count lo ≤ g.digit i ∧ g.digit i ≤ g.count hi := by simp [fits]

private theorem count_eq (g : Group) (v : List Event) :
    g.count v = (g.sources.filter fun u => decide (u ∈ v)).length := by
  have same := (g.perm v).length_eq
  rw [Group.order,List.length_append] at same
  change _ + Receipt.rank g.sources v = g.sources.length at same
  unfold Group.count
  omega

/-- Put required events first and skip every forbidden event. -/
def choose (lo hi : List Event) (i : Nat) (g : Group) :=
  ((g.order lo).filter fun u => decide (u ∈ hi)).take (g.digit i)

private theorem selected {u : Event} (hu : u ∈ choose lo hi i g) :
    u ∈ g.sources ∧ u ∈ hi := by
  obtain ⟨part,inHi⟩ := List.mem_filter.mp (List.mem_of_mem_take hu)
  exact ⟨(g.perm lo).subset part,of_decide_eq_true inHi⟩

private theorem required {u : Event} (bounds : Includes hi lo)
    (le : g.count lo ≤ g.digit i) (here : u ∈ g.sources) (yes : u ∈ lo) :
    u ∈ choose lo hi i g := by
  let first := g.sources.filter fun u => decide (u ∈ lo)
  have includeAll : first.filter (fun u => decide (u ∈ hi)) = first :=
    List.filter_eq_self.mpr fun e he =>
      decide_eq_true (bounds e (of_decide_eq_true (List.mem_filter.mp he).2))
  rw [choose,Group.order,List.filter_append,includeAll]
  rw [count_eq] at le
  apply (List.take_sublist_take_left le).subset
  rw [List.take_left]
  exact List.mem_filter.mpr ⟨here,decide_eq_true yes⟩

private theorem length (lo : List Event) (le : g.digit i ≤ g.count hi) :
    (choose lo hi i g).length = g.digit i := by
  unfold choose
  apply List.length_take_of_le
  rw [((g.perm lo).filter _).length_eq,← count_eq]
  exact le

theorem realizes (plan : Layout rs own ds) (bounds : valid (watch rs own) lo hi = true)
    (index : i < width ds) (range : fits ds lo hi i = true) :
    let report := ds.flatMap (choose lo hi i)
    Within (watch rs own) lo hi report ∧ address ds report = i := by
  obtain ⟨scope,le⟩ := valid_iff.mp bounds
  have limits := fits_iff.mp range
  refine ⟨⟨?_,?_,?_⟩,address_of_counts plan index ?_⟩
  · intro u hu
    obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hu
    exact plan.inside g hg u (selected h).1
  · intro u hu
    have here := scope u hu
    simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,decide_eq_true_eq] at here
    obtain ⟨r,⟨hr,z,rz,hz⟩,rfl⟩ := here
    have seen : r.1 ∈ watch rs [z] := by
      simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,
        decide_eq_true_eq,List.mem_singleton]
      exact ⟨r,⟨hr,z,rz,rfl⟩,rfl⟩
    obtain ⟨g,hg,_,inside⟩ := plan.full z hz _ seen
    exact List.mem_flatMap.mpr ⟨g,hg,required le (limits _ hg).1 inside hu⟩
  · intro u hu
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hu
    exact (selected h).2
  intro g hg
  rw [count_eq,← length lo (limits g hg).2]
  apply List.Perm.length_eq
  have unique := (g.perm lo).symm.nodup (plan.unique g hg)
  apply (List.perm_ext_iff_of_nodup ((plan.unique g hg).filter _)
    ((unique.filter _).sublist (List.take_sublist _ _))).mpr
  intro u
  rw [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨here,mem⟩
    obtain ⟨h,hh,chosen⟩ := List.mem_flatMap.mp mem
    rw [plan.apart g hg h hh u here (selected chosen).1]
    exact chosen
  exact fun h => ⟨(selected h).1,List.mem_flatMap.mpr ⟨g,hg,h⟩⟩

theorem possible_iff (plan : Layout rs own ds) :
    possible (watch rs own) ds labels lo hi m = true ↔
      ∃ a, Within (watch rs own) lo hi a ∧ send ds labels a = m := by
  simp only [possible,Bool.and_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨ok,i,index,eq,range⟩
    obtain ⟨witness,same⟩ := realizes plan ok index range
    exact ⟨_,witness,by rw [send,same,eq]⟩
  rintro ⟨a,⟨inside,lower,upper⟩,rfl⟩
  refine ⟨valid_iff.mpr ⟨fun u h => inside u (lower u h),fun u h => upper u (lower u h)⟩,
    _,limit ds a,rfl,fits_iff.mpr ?_⟩
  intro g hg
  rw [digit plan a hg]
  exact ⟨(counted (g := g) (fun e _ => lower e)).1,
    (counted (g := g) (fun e _ => upper e)).1⟩

private theorem drop_count {u : Event} (distinct : g.sources.Nodup) (here : u ∈ hi) :
    g.digit i ≤ g.count (hi.filter (· != u)) ↔
      g.digit i ≤ g.count hi ∧ (u ∈ g.sources → g.digit i < g.count hi) := by
  let present := g.sources.filter (fun e => decide (e ∈ hi))
  have same : g.sources.filter (fun e => decide (e ∈ hi.filter (· != u))) = present.erase u := by
    have unique : present.Nodup := distinct.filter _
    rw [unique.erase_eq_filter]
    unfold present
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simp [and_comm]
  rw [count_eq,same,count_eq]
  change _ ↔ g.digit i ≤ present.length ∧ (u ∈ g.sources → g.digit i < present.length)
  by_cases source : u ∈ g.sources
  · have mem : u ∈ present := List.mem_filter.mpr ⟨source,decide_eq_true here⟩
    have := List.length_pos_of_mem mem
    simp only [List.length_erase_of_mem mem,source, true_implies]
    omega
  have miss : u ∉ present := fun mem => source (List.mem_filter.mp mem).1
  simp [List.erase_of_not_mem miss,source]

/-- One non-full digit witnesses the possible omission of any one
    permitted event in its group. The witnesses need not coincide. -/
theorem omit_iff {u : Event} (plan : Layout rs own ds) (member : g ∈ ds)
    (source : u ∈ g.sources) (here : u ∈ hi) :
    possible domain ds labels [] (hi.filter (· != u)) m = true ↔
      ∃ i, i < width ds ∧ label labels i = m ∧ fits ds [] hi i = true ∧
        g.digit i < g.count hi := by
  simp only [possible,valid,List.all_nil,Bool.true_and,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,beq_iff_eq,
    fits_iff]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun t ht => ⟨(h t ht).1,?_⟩,?_⟩
    · exact ((drop_count (plan.unique t ht) here).mp (h t ht).2).1
    exact ((drop_count (plan.unique g member) here).mp (h g member).2).2 source
  rintro ⟨all,strict⟩ t ht
  refine ⟨(all t ht).1,(drop_count (plan.unique t ht) here).mpr ⟨(all t ht).2,fun inGroup => ?_⟩⟩
  rw [plan.apart t ht g member u inGroup source]
  exact strict

/-- Conjoin observations about the same report before testing its
    label. Two independent existential tests could pick different keys. -/
theorem together {lo' hi' : List Event} (plan : Layout rs own ds) :
    possible (watch rs own) ds labels (lo ++ lo')
      (hi.filter fun u => decide (u ∈ hi')) m = true ↔
    ∃ a, Within (watch rs own) lo hi a ∧ Within (watch rs own) lo' hi' a ∧
      send ds labels a = m := by
  rw [possible_iff plan]
  refine exists_congr fun a => ?_
  simp only [Within,Includes,List.forall_mem_append,List.mem_filter,decide_eq_true_eq]
  grind

end Koto.Discovery.Recheck
