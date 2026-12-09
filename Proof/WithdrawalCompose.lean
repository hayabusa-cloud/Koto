import Proof.WithdrawalRoutes

/-! Compile source branch and sequence using the reports of their parts. -/

namespace Koto.OpenHandler.MixedSchedule
open Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

theorem branch_reports (a : Op) (g : E → Bool) (p q : Frames Op R E X) (v : List Op) :
    hasStop a (words (.branch g p q)) v = (hasStop a (words p) v || hasStop a (words q) v) ∧
    horizon a (words (.branch g p q)) v = max (horizon a (words p) v) (horizon a (words q) v) := by
  refine ⟨by simp [words,hasStop,List.any_append],?_⟩
  change horizon a (words p ++ words q) v = _
  generalize words p = xs
  induction xs with
  | nil => simp [horizon]
  | cons x xs ih => by_cases eq : visible a x = v <;> simp [horizon,eq,ih,Nat.max_assoc]

/-- Enumerate all ordered splits of an observable route, including empty stages. -/
def cuts : List Op → List (List Op × List Op)
  | [] => [([],[])]
  | b::w => ([],b::w) :: (cuts w).map (fun (l,r) => (b::l,r))

omit [DecidableEq Op] in
theorem mem_cuts (l r w : List Op) : (l,r) ∈ cuts w ↔ l++r = w := by
  induction w generalizing l r with
  | nil => simp [cuts]
  | cons b w ih =>
    cases l with
    | nil => simp [cuts]
    | cons c l =>
      simp only [cuts,List.mem_cons,Prod.mk.injEq,List.cons_ne_nil,false_and,false_or,List.mem_map,Prod.exists]
      constructor
      · rintro ⟨u,v,hu,eq⟩
        simp only [List.cons.injEq] at eq
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
        simp [(ih _ _).mp hu]
      · intro eq
        have parts : c = b ∧ l++r = w := List.cons.inj eq
        exact ⟨l,r,(ih _ _).mpr parts.2,by simp [parts.1]⟩

/-- Combine the latest reaches for a chosen split. A missing side contributes
    no route. Only normal return on the left admits questions on the right. -/
def pairReach (length left right : Nat) : Nat :=
  if left = 0 ∨ right = 0 then 0 else if left = length+2 then length+right else left

private theorem mono_pair (l r L R n : Nat) (hl : l ≤ L) (hr : r ≤ R) (cap : L ≤ n+2) :
    pairReach n l r ≤ pairReach n L R := by
  unfold pairReach
  split <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

theorem reach_append (a : Op) (u v : List Op) :
    reach a (u++v) = pairReach (visible a u).length (reach a u) (reach a v) := by
  have l := reach_pos a u
  have r := reach_pos a v
  by_cases hit : a ∈ u
  · have below : reach a u ≠ (visible a u).length+2 := fun eq => (full_reach a u (by omega)) hit
    obtain ⟨pre,t,miss,rfl⟩ := split_first a u hit
    rw [pairReach,ite_eq_right (by omega),ite_eq_right below,List.append_assoc,prefix_reach a pre _ miss,prefix_reach a pre _ miss]
    simp [reach]
  · rw [pairReach,ite_eq_right (by omega),clean_view a u hit,clean_reach a u hit,ite_eq_left rfl,prefix_reach a u v hit]

private theorem horizon_bound (a : Op) (xs : List (List Op)) (v : List Op) : horizon a xs v ≤ v.length+2 := by
  by_cases pos : 0 < horizon a xs v
  · obtain ⟨w,_,rfl,le⟩ := (witness a xs v _ pos).mp (Nat.le_refl _)
    exact Nat.le_trans le (reach_bound a w)
  · omega

private theorem attains (a : Op) (xs : List (List Op)) (v : List Op) (pos : 0 < horizon a xs v) :
    ∃ w ∈ xs, visible a w = v ∧ reach a w = horizon a xs v := by
  obtain ⟨w,hw,rfl,le⟩ := (witness a xs v _ pos).mp (Nat.le_refl _)
  exact ⟨w,hw,rfl,Nat.le_antisymm (own_reach a xs hw) le⟩

private def maximum (xs : List A) (f : A → Nat) := xs.foldr (fun x rest => max (f x) rest) 0

private theorem max_witness (xs : List A) (f : A → Nat) (k : Nat) (pos : 0 < k) :
    k ≤ maximum xs f ↔ ∃ x ∈ xs, k ≤ f x := by
  induction xs with
  | nil => simp [maximum]; omega
  | cons x xs ih =>
    change k ≤ max (f x) (maximum xs f) ↔ _
    have yes : k ≤ max (f x) (maximum xs f) ↔ k ≤ f x ∨ k ≤ maximum xs f := by omega
    simp [yes,ih,List.mem_cons,or_and_right,exists_or]

/-- Compute the sequential report using only the two route summaries. -/
def joinHorizon (left right : List Op → Nat) (w : List Op) : Nat :=
  maximum (cuts w) (fun (u,v) => pairReach u.length (left u) (right v))

theorem sequence_horizon (a : Op) (p : Frames Op R E X) (q : Frames Op R X Y) (w : List Op) :
    horizon a (words (seq p q)) w = joinHorizon (horizon a (words p)) (horizon a (words q)) w := by
  apply Nat.le_antisymm
  · by_cases pos : 0 < horizon a (words (seq p q)) w
    · obtain ⟨t,ht,view,eq⟩ := attains a _ _ pos
      obtain ⟨u,hu,v,hv,rfl⟩ := (mem_words_seq p q _).mp ht
      apply (max_witness (cuts w) _ _ pos).mpr
      refine ⟨(visible a u,visible a v),(mem_cuts ..).mpr (by simpa [visible] using view),?_⟩
      rw [← eq,reach_append]
      exact mono_pair _ _ _ _ _ (own_reach a _ hu) (own_reach a _ hv) (horizon_bound a _ _)
    · omega
  · generalize eq : joinHorizon (horizon a (words p)) (horizon a (words q)) w = k
    by_cases pos : 0 < k
    · have bound : k ≤ joinHorizon (horizon a (words p)) (horizon a (words q)) w := by omega
      obtain ⟨⟨u,v⟩,huv,ok⟩ := (max_witness (cuts w) _ k pos).mp bound
      simp only at ok
      have live : 0 < horizon a (words p) u ∧ 0 < horizon a (words q) v := by
        unfold pairReach at ok; split at ok <;> omega
      obtain ⟨x,hx,ex,rx⟩ := attains a _ _ live.1
      obtain ⟨y,hy,ey,ry⟩ := attains a _ _ live.2
      apply (witness a (words (seq p q)) w k pos).mpr
      refine ⟨x++y,(mem_words_seq p q _).mpr ⟨x,hx,y,hy,rfl⟩,?_,?_⟩
      · rw [show visible a (x++y) = visible a x ++ visible a y from List.filter_append x y,ex,ey]
        exact (mem_cuts ..).mp huv
      · rwa [reach_append,ex,rx,ry]
    · omega

/-- For a quiet right stage the left withdrawal prefixes survive. A later
    prefix combines a normally returning left route with a right withdrawal. -/
def joinStops (leftStops : List Op → Bool) (leftReach : List Op → Nat) (rightStops : List Op → Bool)
    (pre : List Op) : Bool :=
  leftStops pre || (cuts pre).any (fun (u,v) => leftReach u == u.length+2 && rightStops v)

private theorem normal_word (a : Op) (xs : List (List Op)) (v : List Op) :
    horizon a xs v = v.length+2 ↔ a ∉ v ∧ v ∈ xs := by
  constructor
  · intro eq
    obtain ⟨w,hw,rfl,rank⟩ := attains a xs v (by omega)
    have clean := full_reach a w (by omega)
    rw [clean_view a w clean]
    exact ⟨clean,hw⟩
  · rintro ⟨clean,mem⟩
    have le := own_reach a xs mem
    rw [clean_reach a v clean,clean_view a v clean] at le
    exact Nat.le_antisymm (horizon_bound ..) le

theorem sequence_stops (a : Op) (p : Frames Op R E X) (q : Frames Op R X Y)
    (hasRight : ∃ w, w ∈ words q) (pre : List Op) :
    hasStop a (words (seq p q)) pre = joinStops (hasStop a (words p)) (horizon a (words p)) (hasStop a (words q)) pre := by
  apply Bool.eq_iff_iff.mpr
  simp only [joinStops,Bool.or_eq_true,List.any_eq_true,Prod.exists,Bool.and_eq_true,beq_iff_eq,mem_cuts,
    stops_iff,normal_word]
  constructor
  · rintro ⟨clear,t,mem⟩
    obtain ⟨u,hu,v,hv,eq⟩ := (mem_words_seq p q _).mp mem
    by_cases hit : a ∈ u
    · left
      obtain ⟨x,y,clean,rfl⟩ := split_first a u hit
      have whole : x ++ a::(y++v) = pre ++ a::t := by simpa using eq
      have same := (before_first a x (y++v) clean).symm.trans
        ((congrArg (List.takeWhile (· != a)) whole).trans (before_first a pre t clear))
      exact ⟨clear,y,same ▸ hu⟩
    · right
      have inside : a ∈ v := by
        have both : a ∈ u++v := eq ▸ (by simp : a ∈ pre++a::t)
        simpa [hit] using both
      obtain ⟨x,y,clean,rfl⟩ := split_first a v inside
      have whole : (u++x) ++ a::y = pre ++ a::t := by simpa using eq
      have head := (before_first a (u++x) y (by simp [hit,clean])).symm.trans
        ((congrArg (List.takeWhile (· != a)) whole).trans (before_first a pre t clear))
      exact ⟨u,x,head,⟨hit,hu⟩,clean,y,hv⟩
  · rintro (⟨clear,v,mem⟩ | ⟨u,v,rfl,⟨left,hu⟩,right,t,hv⟩)
    · obtain ⟨w,hw⟩ := hasRight
      exact ⟨clear,v++w,(mem_words_seq p q _).mpr ⟨_,mem,w,hw,by simp⟩⟩
    · exact ⟨by simp [left,right],t,(mem_words_seq p q _).mpr ⟨u,hu,_,hv,by simp⟩⟩

end Koto.OpenHandler.MixedSchedule
