import Generated

/-! In the second gallery, a pairwise argument can force at most 25
    labels. The checked partition search forces 26. -/
namespace Koto.DiscoveryCertificate.Gap
open Koto.Discovery

abbrev share := Replies.compatible replyGroups replyOwners

/-- The rows used when replaying the first sender in Shared.rechecks. -/
theorem changedRows :
    Receipt.table plans proposed (applied ++ commits) ((proposed.drop 7).take 1) =
      proposed.take 1 ++ (proposed.drop 2).take 2 ∧
    Receipt.table plans proposed (applied ++ commits) ((proposed.drop 6).take 2) =
      proposed.take 4 := by decide +kernel

/-- At the next key, either skip it or keep it and discard every
    candidate that could share its label. Stop when the remaining
    candidates already fit. -/
def bound : Nat → List Nat → Nat → Bool
  | 0, xs, n => decide (xs.length ≤ n)
  | _ + 1, [], _ => true
  | _ + 1, _ :: _, 0 => false
  | d + 1, i :: xs, n + 1 =>
    decide (xs.length ≤ n) ||
      (bound d xs (n + 1) && bound d (xs.filter fun j => !share i j) n)

def Clique (ys : List Nat) :=
  ys.Nodup ∧ ∀ i ∈ ys, ∀ j ∈ ys, share i j = true → i = j

theorem sound {d xs n ys} (ok : bound d xs n = true) (sub : ys ⊆ xs) (h : Clique ys) :
    ys.length ≤ n := by
  induction d generalizing xs n ys with
  | zero => exact Nat.le_trans (h.1.length_le_of_subset sub) (of_decide_eq_true ok)
  | succ d ih =>
    cases xs with
    | nil => exact Nat.le_trans (h.1.length_le_of_subset sub) (Nat.zero_le _)
    | cons i xs =>
      cases n with
      | zero => contradiction
      | succ n =>
        simp only [bound,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
        rcases ok with small | ⟨skip,take⟩
        · exact Nat.le_trans (h.1.length_le_of_subset sub) (Nat.succ_le_succ small)
        by_cases hit : i ∈ ys
        · have apart : ys.erase i ⊆ xs.filter (fun j => !share i j) := by
            intro j hj
            obtain ⟨ne,mem⟩ := h.1.mem_erase_iff.mp hj
            refine List.mem_filter.mpr ⟨(List.mem_cons.mp (sub mem)).resolve_left ne,?_⟩
            rw [Bool.not_eq_true',Bool.eq_false_iff]
            exact fun eq => ne (h.2 i hit j mem eq).symm
          have le := ih take apart ⟨h.1.erase _,fun a ha b hb =>
            h.2 a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)⟩
          rw [List.length_erase_of_mem hit] at le
          omega
        exact ih skip (fun j hj => (List.mem_cons.mp (sub hj)).resolve_left
          fun eq => hit (eq ▸ hj)) h

-- Try the eight interdependent keys first, then two compatible pairs.
-- No other key can share a label.
def isolated := [0,1,2,3,8,9,11,12,13,15,16,18,19,20,22,23,28,29,30,31]
def keys := [5,6,10,14,17,21,25,26,4,24,7,27] ++ isolated

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem price : replyAlphabet = 26 := by decide +kernel

theorem attained : ∃ xs, xs ⊆ List.range 32 ∧ Clique xs ∧ xs.length = 25 := by
  refine ⟨[4,5,6,7,14] ++ isolated,?_,⟨?_,?_⟩,rfl⟩
  · change ∀ i ∈ [4,5,6,7,14] ++ isolated, i ∈ List.range 32
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem maximum {xs} (inside : xs ⊆ List.range 32) (apart : Clique xs) : xs.length ≤ 25 :=
  sound (d := 12) (xs := keys) (by decide +kernel)
    (fun _ h => (by decide +kernel : ∀ i ∈ List.range 32, i ∈ keys) _ (inside h)) apart

def Separate (rs : List (List Discovery.Event)) :=
  rs.Nodup ∧ ∀ a ∈ rs, ∀ b ∈ rs, Broadcast.Balanced noticeRoutes replyOwners a b → a = b

private theorem distinctMap {α β : Type} {xs : List α} (h : xs.Nodup) {f : α → β}
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp_of_mem fun ha hb ne eq => ne (inj _ ha _ hb eq))

theorem reports25 : ∃ rs, Separate rs ∧ rs.length = 25 ∧
    ∀ a ∈ rs, Rollout.Includes (Notice.watch noticeRoutes replyOwners) a := by
  obtain ⟨xs,_,apart,length⟩ := attained
  let f := Replies.sample replyGroups []
  have separate (i) (hi : i ∈ xs) (j) (hj : j ∈ xs)
      (both : Broadcast.Balanced noticeRoutes replyOwners (f i) (f j)) : i = j := by
    apply apart.2 i hi j hj
    exact Replies.compatible_iff.mpr fun z hz =>
      (Replies.sample_iff replyGroupsExact hz).symm.trans
        ((Broadcast.balanced_iff.mp both z hz).trans (Replies.sample_iff replyGroupsExact hz))
  refine ⟨xs.map f,⟨distinctMap apart.1 ?_,?_⟩,by simpa,?_⟩
  · intro i hi j hj eq
    apply separate _ hi _ hj
    rw [eq]
    exact fun _ _ => Iff.rfl
  · intro a ha b hb both
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact congrArg f (separate i hi j hj both)
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact Replies.inside replyGroupsExact [] i

theorem limit25 {rs} (h : Separate rs) : rs.length ≤ 25 := by
  let key := Replies.address replyGroups
  have back (a) (ha : a ∈ rs) (b) (hb : b ∈ rs)
      (hit : share (key a) (key b) = true) := h.2 a ha b hb (Replies.balanced replyGroupsExact hit)
  rw [← List.length_map (f := key)]
  refine maximum ?_ ⟨distinctMap h.1 ?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (Replies.limit replyGroups a)
  · intro a ha b hb eq
    apply back _ ha _ hb
    rw [eq]
    exact Replies.compatible_iff.mpr fun _ _ => Iff.rfl
  intro i hi j hj hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact congrArg key (back a ha b hb hit)

theorem gap {α : Type} {other : List Discovery.Event → α}
    (works : Broadcast.Central plans proposed (applied ++ commits) replyOwners other)
    {xs} (apart : Separate xs) :
    ∃ reports : List (List Discovery.Event), xs.length < reports.length ∧
      (∀ a ∈ reports, Rollout.Includes (Receipt.table plans proposed (applied ++ commits) replyOwners) a) ∧
      (reports.map other).Nodup := by
  obtain ⟨reports,size,valid,distinct⟩ := replyMinimum works
  exact ⟨reports,Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (limit25 apart)) size,valid,distinct⟩

#print axioms changedRows
#print axioms reports25
#print axioms gap
end Koto.DiscoveryCertificate.Gap
