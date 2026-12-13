import Proof.DiscoveryBroadcast

/-! An address has one digit per group of withdrawals with the same
    recipients. Only the digits of groups reaching a publication are
    relevant to its owner. -/
namespace Koto.Discovery.Replies
open Batch Rollout Notice Broadcast

structure Group where
  sources : List Event
  owners : List Event
  stride : Nat
  deriving DecidableEq

def Group.base (g : Group) := g.sources.length + 1

def Group.digit (g : Group) (i : Nat) := i / g.stride % g.base

def Group.count (g : Group) (a : List Event) :=
  g.sources.length - Receipt.rank g.sources a

def width : List Group → Nat
  | [] => 1
  | g :: gs => g.base * width gs

def address : List Group → List Event → Nat
  | [], _ => 0
  | g :: gs, a => g.count a + g.base * address gs a

def strides : List Group → Nat → Bool
  | [], _ => true
  | g :: gs, s => (g.stride == s) && strides gs (s * g.base)

/-- Each routed event belongs to exactly one group, and every
    publication sees a union of whole groups. -/
structure Layout (rs : List Route) (own : List Event) (ds : List Group) : Prop where
  scales : strides ds 1 = true
  scope : ∀ g ∈ ds, g.sources ≠ [] ∧ g.owners.Nodup ∧ ∀ z ∈ g.owners, z ∈ own
  inside : ∀ g ∈ ds, ∀ u ∈ g.sources, u ∈ watch rs own
  unique : ∀ g ∈ ds, g.sources.Nodup
  apart : ∀ g ∈ ds, ∀ h ∈ ds, ∀ u ∈ g.sources, u ∈ h.sources → g = h
  rows : ∀ z ∈ own, ∀ g ∈ ds, z ∈ g.owners → ∀ u ∈ g.sources, u ∈ watch rs [z]
  full : ∀ z ∈ own, ∀ u ∈ watch rs [z], ∃ g ∈ ds, z ∈ g.owners ∧ u ∈ g.sources

variable {rs : List Route} {own a v : List Event} {z : Event} {ds : List Group} {g : Group}
  {i j : Nat}

theorem count_lt (g : Group) (a : List Event) : g.count a < g.base :=
  Nat.lt_succ_of_le (Nat.sub_le ..)

theorem limit (ds : List Group) (a : List Event) : address ds a < width ds := by
  induction ds with
  | nil => exact Nat.zero_lt_succ _
  | cons g gs ih =>
    have le := Nat.mul_le_mul_left g.base ih
    rw [address,width]
    change g.base * (address gs a + 1) ≤ _ at le
    rw [Nat.mul_add,Nat.mul_one] at le
    have := count_lt g a
    omega

private theorem decode (ds : List Group) (a : List Event) (s p : Nat)
    (valid : strides ds s = true) (small : p < s) :
    ∀ g ∈ ds, g.digit (p + s * address ds a) = g.count a := by
  induction ds generalizing s p with
  | nil => simp
  | cons g gs ih =>
    simp only [strides,Bool.and_eq_true,beq_iff_eq] at valid
    intro h hh
    rcases List.mem_cons.mp hh with rfl|later
    · rw [Group.digit,valid.1,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt small),
        Nat.div_eq_of_lt small,Nat.zero_add,address,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (count_lt ..)]
    have le := Nat.mul_le_mul_left s (count_lt g a)
    have bounded : p + s * g.count a < s * g.base := by
      rw [Nat.mul_succ] at le
      omega
    rw [address,Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc]
    exact ih _ _ valid.2 bounded h later

theorem digit (plan : Layout rs own ds) (a : List Event) (hg : g ∈ ds) :
    g.digit (address ds a) = g.count a := by
  simpa using decode ds a 1 0 plan.scales (by decide) g hg

/-- Prefer the events already visible to the owner. -/
def Group.order (g : Group) (v : List Event) :=
  (g.sources.filter fun e => decide (e ∈ v)) ++
    (g.sources.filter fun e => decide (e ∉ v))

theorem Group.perm (g : Group) (v : List Event) : (g.order v).Perm g.sources := by
  simpa [order] using List.filter_append_perm (fun e => decide (e ∈ v)) g.sources

/-- Each address is represented by a prefix of each group. -/
def sample (ds : List Group) (v : List Event) (i : Nat) :=
  ds.flatMap fun g => (g.order v).take (g.digit i)

theorem inside (plan : Layout rs own ds) (v : List Event) (i : Nat) :
    Includes (watch rs own) (sample ds v i) := by
  intro u hu
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hu
  exact plan.inside g hg _ ((g.perm v).subset (List.mem_of_mem_take h))

theorem member {u} (plan : Layout rs own ds) (hg : g ∈ ds) (hu : u ∈ g.sources) :
    u ∈ sample ds v i ↔ u ∈ (g.order v).take (g.digit i) := by
  constructor
  · intro h
    obtain ⟨t,ht,taken⟩ := List.mem_flatMap.mp h
    rw [plan.apart g hg t ht u hu ((t.perm v).subset (List.mem_of_mem_take taken))]
    exact taken
  exact fun h => List.mem_flatMap.mpr ⟨g,hg,h⟩

private theorem count_sample (plan : Layout rs own ds) (hg : g ∈ ds) :
    g.count (sample ds v i) = g.digit i := by
  let left := (g.order v).take (g.digit i)
  let right := (g.order v).drop (g.digit i)
  let missing := fun u => decide (u ∉ sample ds v i)
  have split : left ++ right = g.order v := List.take_append_drop _ _
  have unique : (left ++ right).Nodup := split.symm ▸ (g.perm v).symm.nodup (plan.unique g hg)
  have before : left.filter missing = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    have he := (member (i := i) plan hg ((g.perm v).subset (List.mem_of_mem_take hu))).mpr hu
    simp [missing,he]
  have after : right.filter missing = right := by
    apply List.filter_eq_self.mpr
    intro u hu
    apply decide_eq_true
    intro h
    have hu' : u ∈ g.sources := (g.perm v).subset (split ▸ List.mem_append_right left hu)
    exact (List.nodup_append.mp unique).2.2 _ ((member plan hg hu').mp h) _ hu rfl
  have rank : Receipt.rank g.sources (sample ds v i) = right.length := by
    change (g.sources.filter missing).length = _
    rw [← ((g.perm v).filter missing).length_eq,← split,List.filter_append,before,after,List.nil_append]
  have small : g.digit i ≤ g.sources.length := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ _))
  rw [Group.count,rank,List.length_drop,(g.perm v).length_eq,Nat.sub_sub_self small]

private theorem assemble (a : List Event) (ds : List Group) (s : Nat)
    (valid : strides ds s = true) (range : i / s < width ds)
    (counts : ∀ g ∈ ds, g.count a = g.digit i) : address ds a = i / s := by
  induction ds generalizing s with
  | nil =>
    simp only [address,width] at *
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ range)).symm
  | cons g gs ih =>
    simp only [strides,Bool.and_eq_true,beq_iff_eq] at valid
    have next : i / (s * g.base) < width gs := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul range
    rw [address,counts _ (by simp),Group.digit,valid.1,ih _ valid.2 next
      (fun h hh => counts h (List.mem_cons_of_mem _ hh)),← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem address_of_counts (plan : Layout rs own ds) (range : i < width ds)
    (counts : ∀ g ∈ ds, g.count a = g.digit i) : address ds a = i := by
  simpa using assemble (i := i) a ds 1 plan.scales (by simpa) counts

theorem roundtrip (v : List Event) (plan : Layout rs own ds) (range : i < width ds) :
    address ds (sample ds v i) = i :=
  address_of_counts plan range (fun _ hg => count_sample plan hg)

def below (ds : List Group) (z : Event) (i j : Nat) :=
  ds.all fun g => !g.owners.contains z || decide (g.digit i ≤ g.digit j)

theorem below_iff : below ds z i j = true ↔
    ∀ g ∈ ds, z ∈ g.owners → g.digit i ≤ g.digit j := by
  simp [below]
  grind

theorem sample_iff (plan : Layout rs own ds) (hz : z ∈ own) :
    Seen (watch rs [z]) (sample ds v i) (sample ds v j) ↔ below ds z i j = true := by
  rw [below_iff]
  constructor
  · intro sub g hg live
    have pref : (g.order v).take (g.digit i) ⊆ (g.order v).take (g.digit j) := by
      intro u hu
      have here := (g.perm v).subset (List.mem_of_mem_take hu)
      exact (member plan hg here).mp
        (sub _ (plan.rows z hz g hg live u here) ((member plan hg here).mpr hu))
    have len := (((g.perm v).symm.nodup (plan.unique g hg)).sublist (List.take_sublist _ _)).length_le_of_subset pref
    have range (x) : g.digit x ≤ (g.order v).length := by
      rw [(g.perm v).length_eq]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ _))
    rwa [List.length_take_of_le (range i),List.length_take_of_le (range j)] at len
  intro le u hu seen
  obtain ⟨g,hg,live,here⟩ := plan.full z hz u hu
  exact (member plan hg here).mpr
    ((List.take_sublist_take_left (le _ hg live)).subset ((member plan hg here).mp seen))

/-- If a key dominates the owner's observations, put those very
    events first in every group. This realizes the key without losing
    a single observation on the selected row. -/
theorem extend (plan : Layout rs own ds) (hz : z ∈ own)
    (le : below ds z (address ds v) i = true) :
    Seen (watch rs [z]) v (sample ds v i) := by
  intro u hu hv
  obtain ⟨g,hg,live,here⟩ := plan.full z hz u hu
  let present := g.sources.filter fun e => decide (e ∈ v)
  have size := (g.perm v).length_eq
  rw [Group.order,List.length_append] at size
  change present.length + Receipt.rank g.sources v = g.sources.length at size
  have bound := below_iff.mp le g hg live
  rw [digit plan _ hg, Group.count] at bound
  have on : u ∈ (g.order v).take present.length := by
    unfold Group.order
    exact (List.take_left' (l₁ := present) rfl).symm ▸
      (show u ∈ present from List.mem_filter.mpr ⟨here,decide_eq_true hv⟩)
  exact (member plan hg here).mpr
    ((List.take_sublist_take_left (by omega : present.length ≤ g.digit i)).subset on)

theorem counted (h : Seen g.sources a v) :
    g.count a ≤ g.count v ∧ (g.count v ≤ g.count a ↔ Agree g.sources a v) := by
  let part := a.filter fun e => decide (e ∈ g.sources)
  have sub : Includes v part := by
    intro e he
    obtain ⟨yes,here⟩ := List.mem_filter.mp he
    exact h _ (of_decide_eq_true here) yes
  have same (e) (he : e ∈ g.sources) : e ∈ a ↔ e ∈ part := by simp [part,he]
  have eq : Receipt.rank g.sources a = Receipt.rank g.sources part := by
    exact congrArg List.length (List.filter_congr fun e he => by simp [same _ he])
  have iff : Agree g.sources a v ↔ Agree g.sources part v := by
    exact forall_congr' fun e => forall_congr' fun he => by rw [same e he]
  rw [iff,← Receipt.rank_iff sub,Group.count,Group.count,eq]
  have le := Receipt.decreases g.sources sub
  have bound : Receipt.rank g.sources part ≤ g.sources.length := List.length_filter_le ..
  omega

theorem localOrder (plan : Layout rs own ds) (hz : z ∈ own)
    (sub : Seen (watch rs [z]) a v) :
    below ds z (address ds a) (address ds v) = true ∧
      (below ds z (address ds v) (address ds a) = true ↔ Agree (watch rs [z]) a v) := by
  have part {g} (hg : g ∈ ds) (live : z ∈ g.owners) :=
    counted (g := g) (fun u hu => sub u (plan.rows z hz _ hg live u hu))
  rw [below_iff,below_iff]
  refine ⟨?_,?_,?_⟩
  · intro g hg live
    rw [digit plan _ hg,digit plan _ hg]
    exact (part hg live).1
  · intro back u hu
    obtain ⟨g,hg,live,here⟩ := plan.full z hz u hu
    have le := back _ hg live
    rw [digit plan _ hg,digit plan _ hg] at le
    exact (part hg live).2.mp le u here
  intro eq g hg live
  rw [digit plan _ hg,digit plan _ hg]
  exact (part hg live).2.mpr (fun u hu => eq u (plan.rows z hz _ hg live u hu))

/-- A single label can cover two keys only if every owner sees
    either equal or incomparable count vectors. -/
def compatible (ds : List Group) (own : List Event) (i j : Nat) :=
  own.all fun z => below ds z i j == below ds z j i

theorem compatible_iff : compatible ds own i j = true ↔
    ∀ z ∈ own, below ds z i j = true ↔ below ds z j i = true := by
  simp [compatible]

variable {α : Type}

theorem forced (plan : Layout rs own ds) {send : List Event → α}
    (good : Proper rs own send) (i j : Nat)
    (eq : send (sample ds v i) = send (sample ds v j)) : compatible ds own i j = true := by
  have bal := balanced_iff.mp (good _ _ (inside plan v i) (inside plan v j) eq)
  exact compatible_iff.mpr fun z hz =>
    (sample_iff plan hz).symm.trans ((bal z hz).trans (sample_iff plan hz))

theorem balanced (plan : Layout rs own ds)
    (safe : compatible ds own (address ds a) (address ds v) = true) :
    Balanced rs own a v := by
  apply balanced_iff.mpr
  intro z hz
  have both := compatible_iff.mp safe z hz
  constructor
  · intro sub
    have ord := localOrder plan hz sub
    exact fun e he => (ord.2.mp (both.mp ord.1) e he).mpr
  intro sub
  have ord := localOrder plan hz sub
  exact fun e he => (ord.2.mp (both.mpr ord.1) e he).mpr

/-- Every feasible alphabet admits an encoder using just the group
    counts. Conversely, the same labels suffice for the original reports. -/
theorem price (plan : Layout rs own ds) :
    (∃ send : List Event → α, Proper rs own send) ↔
      ∃ paint : Nat → α, ∀ i j, paint i = paint j → compatible ds own i j = true := by
  constructor
  · rintro ⟨send,good⟩
    exact ⟨fun i => send (sample ds [] i),forced plan good⟩
  rintro ⟨paint,law⟩
  exact ⟨fun r => paint (address ds r),fun _ _ _ _ eq => balanced plan (law _ _ eq)⟩

end Koto.Discovery.Replies
