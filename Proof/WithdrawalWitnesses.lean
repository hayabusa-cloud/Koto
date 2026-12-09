import Proof.MixedWithdrawal

namespace Koto.OpenHandler.MixedReplies
open Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

/-- This many tests suffice even for paths with repeated withdrawals and
    arbitrarily many ordinary reviews. -/
theorem requirements_length (reply : (a : Op) → Option (R a)) (w : List Op) :
    (requirements reply w).length = (w.filter (fun a => (reply a).isNone)).eraseDups.length + 1 := by
  cases w with
  | nil => simp [requirements]
  | cons a w =>
    rw [requirements]
    cases h : reply a with
    | some r => simp [h,requirements_length reply w]
    | none =>
      have ih := requirements_length reply (w.filter (· != a))
      simp only [h,Option.isNone_none,List.filter_cons_of_pos, List.eraseDups_cons,List.length_cons,List.length_map]
      simpa [List.filter_filter,Bool.and_comm,bne] using ih
termination_by w.length
decreasing_by all_goals subst_vars; simp_wf <;> exact Nat.lt_succ_of_le (List.length_filter_le ..)

/-- Select an existing path for each test that has a witness. -/
def witnesses (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op) : List (List Op) :=
  (requirements reply w).filterMap fun t => ws.find? t.detects

theorem small_certificate (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op) :
    let selected := witnesses reply ws w
    selected ⊆ ws ∧ selected.length ≤ (w.filter (fun a => (reply a).isNone)).eraseDups.length + 1 ∧
      (Covers reply selected w ↔ Covers reply ws w) := by
  dsimp only
  have sub : witnesses reply ws w ⊆ ws := by
    intro v hv
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp hv
    exact List.mem_of_find?_eq_some eq
  refine ⟨sub,?_,⟨fun cover t ht => ?_,fun cover t ht => ?_⟩⟩
  · rw [← requirements_length reply w]
    exact List.length_filterMap_le ..
  · obtain ⟨v,hv,yes⟩ := cover t ht
    exact ⟨v,sub hv,yes⟩
  · obtain ⟨v,hv,yes⟩ := cover t ht
    cases pick : ws.find? t.detects with
    | none => exact False.elim ((List.find?_eq_none.mp pick) _ hv yes)
    | some z => exact ⟨z,List.mem_filterMap.mpr ⟨t,ht,pick⟩,List.find?_some pick⟩

private abbrev accepts (s : TestStack R Unit Unit) (w : List Op) := pull s (fun _ => true) (w.map some)

/-- Word coverage is exactly implication for all typed observers. The
    separating direction already holds for observers with a unit result. -/
theorem word_iff (reply : (a : Op) → Option (R a)) (ws : List (List Op)) (w : List Op)
    (sound : Classified reply w) : Covers reply ws w ↔
    ∀ s : TestStack R Unit Unit, (∀ v ∈ ws, accepts s v = true) → accepts s w = true := by
  constructor
  · intro h s pass; exact covered reply s w ws [] sound h pass
  · intro h t ht
    apply Classical.byContradiction
    intro no
    have yes := h t.stack (fun v hv => by
      have miss : t.detects v = false := Bool.eq_false_iff.mpr (fun hit => no ⟨v,hv,hit⟩)
      simp [accepts,PathTest.realizes,miss])
    simp [accepts,PathTest.realizes,detects_own reply w t ht] at yes

omit [DecidableEq Op] in
private theorem insert_stops (s : TestStack R Unit Unit) (stops : List Op) (last : Op)
    (empty : ∀ a ∈ stops, R a → False) (pass : ∀ a ∈ stops ++ [last], accepts s [a] = true) :
    accepts s (stops ++ [last]) = true := by
  induction stops with
  | nil => exact pass last (by simp)
  | cons a stops ih =>
    have later := ih (fun b hb => empty b (by simp [hb])) (fun b hb => pass b (List.mem_cons_of_mem _ hb))
    have ins := MixedSchedule.shared_prefix (R := Reply R) (a := some a) (empty a (by simp)) s [] [] ((stops ++ [last]).map some) (pass a (by simp)) later
    exact ins

/-- For `k` distinct withdrawal reasons followed by one ordinary review,
    a source offering the `k+1` singleton paths needs every one of them. -/
theorem singleton_certificate (reply : (a : Op) → Option (R a)) (stops : List Op) (last : Op)
    (empty : ∀ a ∈ stops, R a → False) (sound : Classified reply (stops ++ [last]))
    {ws : List (List Op)} (sub : ws ⊆ [] :: (stops ++ [last]).map (fun a => [a])) :
    Covers reply ws (stops ++ [last]) ↔ (stops ++ [last]).map (fun a => [a]) ⊆ ws := by
  rw [word_iff reply _ _ sound]
  constructor
  · intro all v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    apply Classical.byContradiction
    intro miss
    let q := Query.member (R := R) a false
    have yes := all q.stack (fun u hu => by
      rw [accepts,Query.realizes]
      rcases List.mem_cons.mp (sub hu) with rfl | h
      · simp [q,Query.read]
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
        have ba : b ≠ a := fun h => miss (h ▸ hu)
        simp [q,Query.read,Ne.symm ba])
    rw [accepts,Query.realizes] at yes
    simp [q,Query.read,ha] at yes
  · intro has s pass
    exact insert_stops s stops last empty fun a ha => pass [a] (has (List.mem_map_of_mem ha))

namespace Publication

/-- Each input bit offers a singleton path labelled by its coordinate. -/
def menu (name : Fin n → Op) (offer : Fin n → Bool) : List (List Op) :=
  ((List.finRange n).filter offer).map (fun i => [name i])

omit [DecidableEq Op] in
private theorem mem_menu (name : Fin n → Op) (inj : Function.Injective name) (offer : Fin n → Bool) (i : Fin n) :
    [name i] ∈ menu name offer ↔ offer i = true := by
  simp [menu,Function.Injective.eq_iff inj]

/-- Both authors contribute alternatives to a shared ordinary-return arm. -/
def available (name : Fin n → Op) (l r : Fin n → Bool) := [] :: (menu name l ++ menu name r)

/-- For distinct named withdrawals followed by a final review, the combined
    report covers the proposed path exactly when each label has an author. -/
theorem all_offered (reply : (a : Op) → Option (R a)) (stops : List Op) (last : Op)
    (empty : ∀ a ∈ stops, R a → False) (sound : Classified reply (stops ++ [last]))
    (name : Fin n → Op) (inj : Function.Injective name) (order : (List.finRange n).map name = stops ++ [last])
    (l r : Fin n → Bool) : Covers reply (available name l r) (stops ++ [last]) ↔ ∀ i, l i = true ∨ r i = true := by
  have subset (f : Fin n → Bool) : menu name f ⊆ (stops ++ [last]).map (fun a => [a]) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rw [← order]
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange i))
  rw [singleton_certificate reply stops last empty sound (ws := available name l r) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · simp
    · exact List.mem_cons_of_mem [] ((List.mem_append.mp h).elim (fun x => subset l x) (fun x => subset r x)))]
  constructor
  · intro has i
    have present := has (List.mem_map_of_mem (order ▸ List.mem_map_of_mem (List.mem_finRange i) : name i ∈ stops ++ [last]))
    simpa [available,mem_menu name inj] using present
  · intro all v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    rw [← order] at ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simpa [available,mem_menu name inj] using all i

private theorem except_one (f : Fin n → Bool) (i : Fin n) :
    (∀ j : Fin n, f j = true ∨ (j != i) = true) ↔ f i = true := by
  constructor
  · intro h; simpa using h i
  · intro h j; by_cases eq : j = i <;> simp_all

private theorem alphabet (send : (Fin n → Bool) → Fin k) (inj : Function.Injective send) : 2^n ≤ k := by
  let f := fun v : Fin (2^n) => send fun i => (BitVec.ofFin v).getLsbD i.val
  have one : Function.Injective f := by
    intro v w eq
    apply congrArg BitVec.toFin (a₁ := BitVec.ofFin v) (a₂ := BitVec.ofFin w)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact congrFun (inj eq) ⟨j,hj⟩
  have diff : ((List.finRange (2^n)).map f).Nodup := (List.nodup_finRange _).map (f := f) (fun _ _ ne same => ne (one same))
  have sub : (List.finRange (2^n)).map f ⊆ List.finRange k := fun i _ => List.mem_finRange i
  simpa using diff.length_le_of_subset sub

/-- Two simultaneous senders must each distinguish every local menu,
    even when this single proposed edit is known before publication. -/
theorem independent_minimum (reply : (a : Op) → Option (R a)) (stops : List Op) (last : Op)
    (empty : ∀ a ∈ stops, R a → False) (sound : Classified reply (stops ++ [last]))
    (name : Fin n → Op) (inj : Function.Injective name) (order : (List.finRange n).map name = stops ++ [last])
    (left : (Fin n → Bool) → Fin k) (right : (Fin n → Bool) → Fin j)
    (safe : ∀ l l' r r', left l = left l' → right r = right r' →
      (Covers reply (available name l r) (stops ++ [last]) ↔ Covers reply (available name l' r') (stops ++ [last]))) :
    2^n ≤ k ∧ 2^n ≤ j := by
  simp only [all_offered reply stops last empty sound name inj order] at safe
  constructor
  · apply alphabet left
    intro l l' eq
    funext i; apply Bool.eq_iff_iff.mpr
    simpa only [except_one] using safe l l' (· != i) (· != i) eq rfl
  · apply alphabet right
    intro r r' eq
    funext i; apply Bool.eq_iff_iff.mpr
    have flipped (f : Fin n → Bool) : (∀ j : Fin n, (j != i) = true ∨ f j = true) ↔ f i = true := by
      simpa only [or_comm] using except_one f i
    simpa only [flipped] using safe (· != i) (· != i) r r' rfl eq

end Publication
end Koto.OpenHandler.MixedReplies
