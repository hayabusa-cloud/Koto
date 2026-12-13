import Proof.DiscoverySnapshot

/-! A surviving key determines all local digits. Every deficit is an
    eligible singleton, so the receiver recovers a least set of notices. -/
namespace Koto.Discovery.Snapshot
open Batch Rollout Notice Broadcast Replies

variable {rs : List Route} {ds : List Group} {own allowed a v cut : List Event}
  {i j n m : Nat} {labels : List Nat} {z : Event} {g : Group}
  {b : Batch} {p : Policy} {gs : List Gate} {es log : List Event}

def valid (ds : List Group) (own allowed : List Event) :=
  validFor (width ds) (compatible ds own allowed)

theorem bounded (code : valid ds own allowed labels n = true) (a : List Event) :
    send ds labels a < n :=
  ((validFor_iff.mp code).2 _ ((validFor_iff.mp code).1.symm ▸ limit ds a)).1

/-- Owners filter only on fixed coordinates. -/
def matchesKey (ds : List Group) (allowed : List Event) (labels : List Nat)
    (z : Event) (v : List Event) (m i : Nat) :=
  label labels i == m && below (fixed ds allowed) z (address ds v) i

def gaps (ds : List Group) (z : Event) (v : List Event) (i : Nat) :=
  (ds.filter fun g => decide (z ∈ g.owners ∧ g.digit i < g.count v)).flatMap Group.sources

def resolve (ds : List Group) (allowed : List Event) (labels : List Nat)
    (z : Event) (v : List Event) (m : Nat) :=
  ((List.range labels.length).find? (matchesKey ds allowed labels z v m)).map (gaps ds z v)

/-- No eligible snapshot can help when a fixed notice is missing.
    Otherwise return exactly the missing notices, up to membership. -/
def Exact (d allowed a v : List Event) : Option (List Event) → Prop
  | none => ∃ u ∈ d, u ∈ v ∧ u ∉ a ∧ u ∉ allowed
  | some need => (∀ u, u ∈ need ↔ u ∈ d ∧ u ∈ v ∧ u ∉ a) ∧ Includes allowed need

private theorem share (code : valid ds own allowed labels n = true)
    (hi : i < labels.length) (hj : j < labels.length)
    (eq : label labels i = label labels j) (hz : z ∈ own)
    (le : below (fixed ds allowed) z i j = true) : below ds z j i = true := by
  have rule := (validFor_iff.mp code).2
  rcases Nat.lt_trichotomy i j with lt|rfl|gt
  · exact (compatible_iff.mp ((rule _ hj).2 _ lt eq.symm) z hz).2 le
  · exact below_iff.mpr fun _ _ _ => Nat.le_refl _
  exact (compatible_iff.mp ((rule _ hi).2 _ gt eq) z hz).1 le

private theorem restrictOrder (h : below ds z i j = true) :
    below (fixed ds allowed) z i j = true :=
  below_iff.mpr fun g hg => below_iff.mp h g (fixed_iff.mp hg).1

/-- The actual report lies below the visible counts. Any matching key
    lies above them on the fixed coordinates. Sharing a label then
    forces equality with the report, including each eligible digit. -/
theorem recover (plan : Layout rs own ds) (code : valid ds own allowed labels n = true)
    (hz : z ∈ own) (prior : Seen (watch rs [z]) a v)
    (hi : i < labels.length) (hit : matchesKey ds allowed labels z v (send ds labels a) i = true)
    (hg : g ∈ ds) (live : z ∈ g.owners) : g.digit i = g.count a := by
  have ha : address ds a < labels.length := by rw [(validFor_iff.mp code).1]; exact limit ..
  obtain ⟨same,above⟩ := Bool.and_eq_true_iff.mp hit
  have eq : label labels i = label labels (address ds a) := beq_iff_eq.mp same
  have le := below_trans (restrictOrder (localOrder plan hz prior).1) above
  have left := share code ha hi eq.symm hz le
  have right := share code hi ha eq hz (restrictOrder left)
  rw [← digit plan a hg]
  exact Nat.le_antisymm (below_iff.mp left _ hg live) (below_iff.mp right _ hg live)

theorem repair (plan : Layout rs own ds) (apart : Split ds allowed)
    (code : valid ds own allowed labels n = true) (hz : z ∈ own)
    (prior : Seen (watch rs [z]) a v) :
    Exact (watch rs [z]) allowed a v (resolve ds allowed labels z v (send ds labels a)) := by
  have counts {g} (hg : g ∈ ds) (live : z ∈ g.owners) :=
    counted (g := g) (fun u hu => prior u (plan.rows z hz _ hg live u hu))
  unfold resolve
  cases found : (List.range labels.length).find? _ with
  | none =>
    change ∃ u ∈ watch rs [z], u ∈ v ∧ u ∉ a ∧ u ∉ allowed
    apply Classical.byContradiction
    intro missing
    have ha : address ds a < labels.length := by rw [(validFor_iff.mp code).1]; exact limit ..
    apply List.find?_eq_none.mp found _ (List.mem_range.mpr ha)
    refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rfl,below_iff.mpr ?_⟩
    intro g fixedGroup live
    obtain ⟨hg,out⟩ := fixed_iff.mp fixedGroup
    rw [digit plan _ hg,digit plan _ hg]
    apply (counts hg live).2.mpr
    intro u hu
    have here := plan.rows z hz _ hg live u hu
    exact ⟨prior _ here,fun hv => Classical.byContradiction fun no =>
      missing ⟨u,here,hv,no,out u hu⟩⟩
  | some i =>
    have hit := List.find?_some found
    have eq {g} (hg : g ∈ ds) := recover plan code hz prior
      (List.mem_range.mp (List.mem_of_find?_eq_some found)) hit hg
    have gapsAt (u) : u ∈ gaps ds z v i → u ∈ watch rs [z] ∧ u ∈ v ∧ u ∉ a ∧ u ∈ allowed := by
      intro hu
      obtain ⟨g,here,member⟩ := List.mem_flatMap.mp hu
      obtain ⟨hg,less⟩ := List.mem_filter.mp here
      obtain ⟨live,lt⟩ := of_decide_eq_true less
      have eligible : ∃ e ∈ g.sources, e ∈ allowed := by
        apply Classical.byContradiction
        intro no
        have keep : g ∈ fixed ds allowed := fixed_iff.mpr ⟨hg,fun e he h => no ⟨e,he,h⟩⟩
        have bound := below_iff.mp (Bool.and_eq_true_iff.mp hit).2 g keep live
        rw [digit plan _ hg] at bound
        exact Nat.not_le_of_lt lt bound
      obtain ⟨e,he,yes⟩ := eligible
      have one := apart g hg e he yes
      rw [one] at member
      have same := List.mem_singleton.mp member
      subst u
      have here := plan.rows z hz _ hg live e he
      rw [eq hg live] at lt
      have lost : ¬ Agree g.sources a v := fun h => Nat.not_le_of_lt lt ((counts hg live).2.mpr h)
      rw [one] at lost
      simp [Agree] at lost
      have sub := prior e here
      exact ⟨here,by grind,by grind,yes⟩
    refine ⟨fun u => ⟨fun h => ?_,?_⟩,fun u h => (gapsAt u h).2.2.2⟩
    · obtain ⟨here,hv,no,_⟩ := gapsAt u h
      exact ⟨here,hv,no⟩
    rintro ⟨here,hv,no⟩
    obtain ⟨g,hg,live,hu⟩ := plan.full z hz u here
    refine List.mem_flatMap.mpr ⟨g,List.mem_filter.mpr ⟨hg,decide_eq_true ⟨live,?_⟩⟩,hu⟩
    rw [eq hg live]
    exact Nat.lt_of_not_ge fun h => no (((counts hg live).2.mp h u hu).mpr hv)

/-- Combine requirements for one common snapshot. A notice reaching
    multiple owners only has to be supplied once. -/
def combine (x y : Option (List Event)) :=
  x.bind fun l => y.map fun r => l ++ r

theorem compose {xs ys : List Event} {x y : Option (List Event)}
    (hx : Exact (watch rs xs) allowed a v x) (hy : Exact (watch rs ys) allowed a v y) :
    Exact (watch rs (xs ++ ys)) allowed a v (combine x y) := by
  have union (u) : u ∈ watch rs (xs ++ ys) ↔ u ∈ watch rs xs ∨ u ∈ watch rs ys := by
    simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,decide_eq_true_eq,List.mem_append]
    constructor
    · rintro ⟨r,⟨hr,z,h,hz⟩,eq⟩
      exact hz.imp (fun hs => ⟨r,⟨hr,z,h,hs⟩,eq⟩) (fun hs => ⟨r,⟨hr,z,h,hs⟩,eq⟩)
    rintro (⟨r,⟨hr,z,h,hz⟩,eq⟩|⟨r,⟨hr,z,h,hz⟩,eq⟩)
    · exact ⟨r,⟨hr,z,h,.inl hz⟩,eq⟩
    exact ⟨r,⟨hr,z,h,.inr hz⟩,eq⟩
  cases x with
  | none =>
    obtain ⟨u,h,missing⟩ := hx
    exact ⟨u,(union u).mpr (.inl h),missing⟩
  | some l =>
    cases y with
    | none =>
      obtain ⟨u,h,missing⟩ := hy
      exact ⟨u,(union u).mpr (.inr h),missing⟩
    | some r =>
      obtain ⟨left,ls⟩ := hx
      obtain ⟨right,rs'⟩ := hy
      change Exact _ _ _ _ (some (l ++ r))
      refine ⟨fun u => ?_,fun u h => (List.mem_append.mp h).elim (ls u) (rs' u)⟩
      rw [List.mem_append,left,right,union]
      grind

def Covered (result : Option (List Event)) (cut : List Event) :=
  ∃ need, result = some need ∧ Includes cut need

theorem covered_iff {d : List Event} {result : Option (List Event)}
    (answer : Exact d allowed a v result) (prior : Seen d a v)
    (eligible : Seen d cut allowed) (visible : Seen d cut v) :
    Covered result cut ↔ Agree d (cut ++ a) v := by
  cases result with
  | none =>
    obtain ⟨u,here,hv,no,out⟩ := answer
    refine ⟨by simp [Covered],fun agree => ?_⟩
    exact (out (eligible _ here ((List.mem_append.mp ((agree _ here).mpr hv)).resolve_right no))).elim
  | some need =>
    obtain ⟨exactly,_⟩ := answer
    simp only [Covered,Option.some.injEq,exists_eq_left']
    constructor
    · intro all u here
      refine ⟨fun h => (List.mem_append.mp h).elim (visible _ here) (prior _ here),fun hv => ?_⟩
      by_cases heard : u ∈ a
      · exact List.mem_append_right _ heard
      exact List.mem_append_left _ (all u ((exactly u).mpr ⟨here,hv,heard⟩))
    intro agree u hu
    obtain ⟨here,hv,no⟩ := (exactly u).mp hu
    exact (List.mem_append.mp ((agree _ here).mpr hv)).resolve_right no

/-- The snapshot decision on one row is exact even with a partial
    view. Only that row must be at least as current as the report. -/
theorem compare (plan : Layout rs own ds) (apart : Split ds allowed)
    (code : valid ds own allowed labels n = true) (hz : z ∈ own)
    (prior : Seen (watch rs [z]) a v) (eligible : Seen (watch rs [z]) cut allowed)
    (visible : Seen (watch rs [z]) cut v) :
    Covered (resolve ds allowed labels z v (send ds labels a)) cut ↔
      Agree (watch rs [z]) (cut ++ a) v :=
  covered_iff (repair plan apart code hz prior) prior eligible visible

theorem upper (ok : b.Checked p es) (wf : WellFormed b es gs)
    (plan : Layout (routes gs es log) own ds) (apart : Split ds allowed)
    (code : valid ds own allowed labels n = true) :
    Correct gs es log own allowed (fun a => (⟨send ds labels a,bounded code a⟩ : Fin n)) := by
  refine ⟨fun m cut tail z => Covered (resolve ds allowed labels z (cut ++ tail) m.val) cut,?_⟩
  intro a cut tail _ sub part _ eligible z hz fresh
  rw [credit ok wf part fresh]
  exact compare plan apart code hz (fun e _ => sub e)
    (fun e he => eligible e (row hz he)) (fun _ _ => List.mem_append_left _)

/-- A delayed receipt is still sufficient when the replica has grown.
    Install the snapshot together with the replica, under the same
    handoff attempt. This result does not issue a publication right. -/
theorem install {s : Receipt.Seat} (wf : WellFormed b es gs)
    (plan : Layout (routes gs es log) own ds) (apart : Split ds allowed)
    (code : valid ds own allowed labels n = true) (hz : z ∈ own)
    (path : Receipt.Path (Receipt.table gs es log [z]) {} s) (pending : s.moving = true)
    (earlier : Seen (Receipt.table gs es log [z]) a s.replica)
    (eligible : Seen (Receipt.table gs es log [z]) cut allowed)
    (visible : Seen (Receipt.table gs es log [z]) cut s.visible)
    (yes : Covered (resolve ds allowed labels z s.visible (send ds labels a)) cut) :
    s.closed = false ∧ Same gs es log [z] (cut ++ s.replica) s.visible := by
  have inv := Receipt.invariant path
  have seen (u) (h : u ∈ s.replica) := inv.observed u (inv.copied u h)
  have agree := (compare plan apart code hz (fun u hu h => seen _ (earlier u hu h))
    eligible visible).mp yes
  refine ⟨inv.live pending,(same_iff wf).mpr ?_⟩
  intro u here
  rw [List.mem_append]
  exact ⟨fun h => h.elim (visible _ here) (seen _),fun hv =>
    (List.mem_append.mp ((agree u here).mpr hv)).imp_right (earlier u here)⟩

end Koto.Discovery.Snapshot
