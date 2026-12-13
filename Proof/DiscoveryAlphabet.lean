import Proof.DiscoveryFold

/-! Exact alphabet for common withdrawals and a family of selective
    withdrawals with no disjoint nonempty groups reaching the same owners. -/
namespace Koto.Discovery.Broadcast
open Batch Rollout Notice Receipt

variable {rs : List Route} {own common extra : List Event} {z : Event}
  {b : Batch} {p : Policy} {gs : List Gate} {es log : List Event}
  {x y : Marks extra} {k l : Nat}

def differs (rs : List Route) (z : Event) (x y : Marks extra) :=
  ∃ e, e.val ∈ watch rs [z] ∧ x e = true ∧ y e = false

def Rigid (rs : List Route) (own extra : List Event) :=
  ∀ x y : Marks extra, (∀ z ∈ own, differs rs z x y ↔ differs rs z y x) → x = y

/-- Exactly the codewords that remain after folding. -/
abbrev Label (rs : List Route) (own common extra : List Event) :=
  {m : Nat × Marks extra // m.1 ≤ common.length ∧ (m.1 = 0 ∨ covers rs own m.2 = false)}

private theorem complement (live : own ≠ []) (rigid : Rigid rs own extra)
    (hit : covers rs own x = true) : covers rs own (flip x) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have both := covers_iff.mp h
  have eq := rigid x (flip x) fun z hz => by
    obtain ⟨i,hi,on⟩ := covers_iff.mp hit z hz
    obtain ⟨j,hj,off⟩ := both z hz
    exact ⟨fun _ => ⟨j,hj,off,by simpa [flip] using off⟩,
      fun _ => ⟨i,hi,on,by simp [flip,on]⟩⟩
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨i,_,on⟩ := covers_iff.mp hit z hz
  have absurd := congrFun eq i
  simp [flip,on] at absurd

def code (common : List Event) (live : own ≠ []) (rigid : Rigid rs own extra)
    (a : List Event) : Label rs own common extra :=
  ⟨encode rs own common extra a,by
    have le : rank common a ≤ common.length := List.length_filter_le ..
    unfold encode
    dsimp only
    split
    · rename_i h
      exact ⟨Nat.le_trans (Nat.sub_le ..) le,.inr (complement live rigid h.2)⟩
    rename_i h
    exact ⟨le,by simp only [not_and, Nat.pos_iff_ne_zero] at h; grind⟩⟩

theorem upper (wf : WellFormed b es gs)
    (plan : Layout (routes gs es log) own common extra)
    (live : own ≠ []) (rigid : Rigid (routes gs es log) own extra) :
    Central gs es log own (code common live rigid) := by
  obtain ⟨test,works⟩ := exact wf plan
  exact ⟨fun msg => test msg.val,works⟩

def sample (common : List Event) (k : Nat) (x : Marks extra) :=
  common.take (common.length - k) ++ reports extra x

private theorem contains (plan : Layout rs own common extra)
    (k : Nat) (x : Marks extra) : Includes (watch rs own) (sample common k x) := by
  intro e he
  apply (plan.all e).mp
  rcases List.mem_append.mp he with h|h
  · exact List.mem_append_left _ (List.mem_of_mem_take h)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact List.mem_append_right _ i.property

private theorem separate (plan : Layout rs own common extra) {u : Event}
    (hu : u ∈ common) (he : u ∈ extra) : False :=
  (List.nodup_append.mp plan.unique).2.2 u hu u he rfl

private theorem flag (plan : Layout rs own common extra)
    (e : {u // u ∈ extra}) :
    e.val ∈ sample common k x ↔ x e = true := by
  rw [sample,List.mem_append,reported]
  exact or_iff_right fun h => separate plan (List.mem_of_mem_take h) e.property

private theorem count (plan : Layout rs own common extra) {u : Event} (hu : u ∈ common) :
    u ∈ sample common k x ↔ u ∈ common.take (common.length - k) := by
  rw [sample,List.mem_append]
  apply or_iff_left
  intro h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact separate plan hu i.property

/-- With a higher common deficit, there is a publication that has heard
    none of the selective notices. Its local snapshots are comparable. -/
private theorem ordered (plan : Layout rs own common extra)
    (range : k ≤ common.length) (plain : k = 0 ∨ covers rs own x = false)
    (bal : Balanced rs own (sample common k x) (sample common l y)) : k ≤ l := by
  apply Nat.le_of_not_gt
  intro gt
  have miss : ¬ covers rs own x = true := by grind
  rw [covers_iff] at miss
  apply miss
  intro z hz
  apply Classical.byContradiction
  intro absent
  have sub : Seen (watch rs [z]) (sample common k x) (sample common l y) := by
    intro e he h
    rcases List.mem_append.mp h with inCommon | inExtra
    · exact List.mem_append_left _ ((List.take_sublist_take_left (by omega :
        common.length - k ≤ common.length - l)).subset inCommon)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inExtra
    exact False.elim (absent ⟨i,he,(List.mem_filter.mp hi).2⟩)
  have rev := ((balanced_iff.mp bal) z hz).mp sub
  have back : common.take (common.length - l) ⊆ common.take (common.length - k) := by
    intro u hu
    have member := List.mem_of_mem_take hu
    exact (count plan (x := x) member).mp
      (rev u (plan.every z hz u member) (List.mem_append_left _ hu))
  have len := ((List.nodup_append.mp plan.unique).1.sublist
    (List.take_sublist _ _)).length_le_of_subset back
  simp only [List.length_take] at len
  omega

private theorem difference (plan : Layout rs own common extra) :
    Reaches rs (sample common k x) (sample common k y) z ↔ differs rs z x y := by
  constructor
  · rintro ⟨u,hu,yes,no⟩
    rcases List.mem_append.mp yes with h|h
    · exact False.elim (no (List.mem_append_left _ h))
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨i,hu,(flag plan i).mp yes,Bool.eq_false_iff.mpr fun h => no ((flag plan i).mpr h)⟩
  rintro ⟨u,hu,yes,no⟩
  exact ⟨_,hu,(flag plan u).mpr yes,fun h => Bool.eq_false_iff.mp no ((flag plan u).mp h)⟩

/-- Any exact encoder separates the canonical samples, even if its
    decoder may consult the entire legal log. -/
theorem lower {α : Type} {send : List Event → α}
    (ok : b.Checked p es) (wf : WellFormed b es gs) (part : PrefixOfBatch es log)
    (plan : Layout (routes gs es log) own common extra)
    (rigid : Rigid (routes gs es log) own extra)
    (works : Central gs es log own send) :
    Function.Injective (fun m : Label (routes gs es log) own common extra =>
      send (sample common m.val.1 m.val.2)) := by
  rintro ⟨⟨k,x⟩,hk,pureX⟩ ⟨⟨l,y⟩,hl,pureY⟩ eq
  have bal := necessary ok wf part works _ _ (contains plan k x) (contains plan l y) eq
  have same := Nat.le_antisymm (ordered plan hk pureX bal)
    (ordered plan hl pureY (fun z hz => (bal z hz).symm))
  subst l
  have bits := rigid x y fun z hz =>
    (difference plan).symm.trans ((bal z hz).trans (difference plan))
  subst y
  rfl

/-- Three pairwise incomparable audiences suffice. A tie would require
    two distinct selective sources on *each* side. -/
theorem three (plan : Layout rs own common extra) (small : extra.length ≤ 3)
    (cross : ∀ i ∈ extra, ∀ j ∈ extra, i ≠ j →
      ∃ z ∈ own, i ∈ watch rs [z] ∧ j ∉ watch rs [z]) : Rigid rs own extra := by
  have oneWay (x y : Marks extra) (bal : ∀ z ∈ own, differs rs z x y ↔ differs rs z y x)
      (i : {u // u ∈ extra}) (yes : x i = true) (no : y i = false) : False := by
    have routed := (plan.all i.val).mp (List.mem_append_right _ i.property)
    simp only [watch,List.mem_map,List.mem_filter,List.any_eq_true,decide_eq_true_eq] at routed
    obtain ⟨r,⟨hr,z,member,hz⟩,eq⟩ := routed
    have seen : i.val ∈ watch rs [z] :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr
        ⟨hr,List.any_eq_true.mpr ⟨z,member,by simp⟩⟩,eq⟩
    obtain ⟨j,_,on,off⟩ := (bal z hz).mp ⟨i,seen,yes,no⟩
    have ij : i.val ≠ j.val := fun h => by
      have same := Subtype.ext h
      simp [same,off] at yes
    obtain ⟨u,hu,left,right⟩ := cross i.val i.property j.val j.property ij
    obtain ⟨k,hk,yk,xk⟩ := (bal u hu).mp ⟨i,left,yes,no⟩
    obtain ⟨v,hv,left',right'⟩ := cross j.val j.property i.val i.property ij.symm
    obtain ⟨m,hm,xm,ym⟩ := (bal v hv).mpr ⟨j,left',on,off⟩
    have neq (a b : {u // u ∈ extra}) (ha : x a = true) (hb : x b = false) :
        a.val ≠ b.val := fun h => by simp [Subtype.ext h,hb] at ha
    have unique : [i.val,j.val,k.val,m.val].Nodup := by
      simp [ij,neq i k yes xk,neq m j xm off |>.symm,neq m k xm xk |>.symm]
      grind
    have sub : [i.val,j.val,k.val,m.val] ⊆ extra := by
      simp [List.cons_subset,i.property,j.property,k.property,m.property]
    have len := unique.length_le_of_subset sub
    simp at len
    omega
  intro x y bal
  funext i
  cases hx : x i <;> cases hy : y i
  · rfl
  · exact False.elim (oneWay y x (fun z hz => (bal z hz).symm) i hy hx)
  · exact False.elim (oneWay x y bal i hx hy)
  · rfl

end Koto.Discovery.Broadcast
