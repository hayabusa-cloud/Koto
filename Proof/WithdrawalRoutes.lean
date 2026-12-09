import Proof.WithdrawalCoverage

/-! Exact reports for ordinary discard on finite branches with different routes. -/

namespace Koto.OpenHandler.MixedSchedule
open Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

/-- Zero is available for a missing route. One marks withdrawal before its
    first question. Passing the final gap is a distinct, normally returning path. -/
def reach (a : Op) : List Op → Nat
  | [] => 2
  | b::w => if b = a then 1 else 1 + reach a w

theorem reach_pos (a : Op) (w : List Op) : 0 < reach a w := by
  cases w <;> simp [reach] <;> split <;> omega

theorem clean_view (a : Op) (w : List Op) (miss : a ∉ w) : visible a w = w := by
  induction w <;> simp_all [visible,Ne.symm]

theorem clean_reach (a : Op) (w : List Op) (miss : a ∉ w) : reach a w = w.length+2 := by
  induction w <;> simp_all [reach,Ne.symm] <;> omega

theorem prefix_reach (a : Op) (pre tail : List Op) (miss : a ∉ pre) :
    reach a (pre++tail) = pre.length + reach a tail := by
  induction pre <;> simp_all [reach,Ne.symm] <;> omega

theorem reach_bound (a : Op) (w : List Op) : reach a w ≤ (visible a w).length+2 := by
  induction w with
  | nil => simp [reach,visible]
  | cons b w ih => by_cases eq : b = a <;> simp_all [visible,reach] <;> omega

theorem full_reach (a : Op) (w : List Op) (h : (visible a w).length+2 ≤ reach a w) : a ∉ w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; simp [visible,reach] at h
    · have earlier : (visible a w).length+2 ≤ reach a w := by
        simp only [visible,List.filter_cons,bne_iff_ne.mpr eq,ite_true,List.length_cons,reach,ite_eq_right eq] at h
        change (List.filter (· != a) w).length+2 ≤ reach a w
        omega
      exact fun member => ih earlier ((List.mem_cons.mp member).resolve_left (Ne.symm eq))

private theorem past (a : Op) (pre post w : List Op) (view : visible a w = pre ++ post)
    (late : pre.length < reach a w) : ∃ t, w = pre ++ t ∧ visible a t = post := by
  induction pre generalizing w with
  | nil => exact ⟨w,rfl,view⟩
  | cons b pre ih =>
    cases w with
    | nil => simp [visible] at view
    | cons c w =>
      by_cases eq : c = a
      · simp [eq,reach] at late
      · have split : c = b ∧ visible a w = pre ++ post := by simpa [visible,eq] using view
        have left : pre.length < reach a w := by simp only [reach,ite_eq_right eq,List.length_cons] at late; omega
        obtain ⟨t,rfl,ht⟩ := ih w split.2 left
        exact ⟨t,by simp [split.1],ht⟩

/-- The prefix of answered questions at the first withdrawal, if one occurs. -/
def stopAt (a : Op) (w : List Op) : Option (List Op) :=
  if a ∈ w then some (w.takeWhile (· != a)) else none

def hasStop (a : Op) (ws : List (List Op)) (pre : List Op) : Bool :=
  ws.any (fun w => stopAt a w == some pre)

theorem stop_iff (a : Op) (w pre : List Op) : stopAt a w = some pre ↔ a ∉ pre ∧ ∃ t, w = pre ++ a::t := by
  by_cases h : a ∈ w
  · obtain ⟨u,t,miss,rfl⟩ := split_first a w h
    rw [stopAt,ite_eq_left h,before_first a u t miss,Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨miss,t,rfl⟩
    · rintro ⟨clear,v,eq⟩
      exact (before_first a u t miss).symm.trans ((congrArg (List.takeWhile (· != a)) eq).trans (before_first a pre v clear))
  · constructor
    · simp [stopAt,h]
    · rintro ⟨_,t,rfl⟩
      simp at h

theorem stops_iff (a : Op) (ws : List (List Op)) (pre : List Op) :
    hasStop a ws pre = true ↔ a ∉ pre ∧ ∃ t, pre ++ a::t ∈ ws := by
  simp only [hasStop,List.any_eq_true,beq_iff_eq,stop_iff]
  constructor
  · rintro ⟨_,hw,miss,t,rfl⟩; exact ⟨miss,t,hw⟩
  · rintro ⟨miss,t,hw⟩; exact ⟨_,hw,miss,t,rfl⟩

/-- Latest first withdrawal on a particular visible route. Returning normally
    outranks every withdrawal on that route. Equal routes use their maximum. -/
def horizon (a : Op) : List (List Op) → List Op → Nat
  | [], _ => 0
  | w::ws, v => if visible a w = v then max (reach a w) (horizon a ws v) else horizon a ws v

theorem witness (a : Op) (ws : List (List Op)) (v : List Op) (k : Nat) (pos : 0 < k) :
    k ≤ horizon a ws v ↔ ∃ w ∈ ws, visible a w = v ∧ k ≤ reach a w := by
  induction ws with
  | nil => simp [horizon]; omega
  | cons w ws ih =>
    by_cases eq : visible a w = v
    · have leMax : k ≤ max (reach a w) (horizon a ws v) ↔ k ≤ reach a w ∨ k ≤ horizon a ws v := by omega
      simp [horizon,eq,leMax,ih,List.mem_cons,or_and_right,exists_or]
    · simp [horizon,eq,ih,List.mem_cons,or_and_right,exists_or]

theorem own_reach (a : Op) (ws : List (List Op)) {w : List Op} (hw : w ∈ ws) :
    reach a w ≤ horizon a ws (visible a w) :=
  (witness a ws _ _ (reach_pos a w)).mpr ⟨w,hw,rfl,Nat.le_refl _⟩

private theorem cover_preserves_stop (a : Op) {ws : List (List Op)} {w pre : List Op}
    (h : Covered a ws w) (seen : stopAt a w = some pre) : hasStop a ws pre = true := by
  rcases h with ⟨_,mem⟩ | ⟨p,t,miss,rfl,⟨u,hu⟩,_⟩
  · exact List.any_eq_true.mpr ⟨w,mem,beq_iff_eq.mpr seen⟩
  · have other := (stop_iff a (p++a::t) p).mpr ⟨miss,t,rfl⟩
    have eq := Option.some.inj (other.symm.trans seen)
    exact eq ▸ (stops_iff a ws p).mpr ⟨miss,u,hu⟩

private theorem cover_preserves_reach (a : Op) {ws : List (List Op)} {w : List Op} (h : Covered a ws w) :
    reach a w ≤ horizon a ws (visible a w) := by
  rcases h with ⟨_,mem⟩ | ⟨pre,t,miss,rfl,_,⟨v,hv,view⟩⟩
  · exact own_reach a ws mem
  · apply (witness a ws _ _ (reach_pos ..)).mpr
    refine ⟨pre++v,hv,?_,?_⟩
    · simpa [visible] using
        congrArg (visible a pre ++ ·) view
    · rw [prefix_reach a pre _ miss,prefix_reach a pre _ miss]
      simp [reach]; have := reach_pos a v; omega

theorem covered_iff (a : Op) (ys : List (List Op)) (w : List Op) :
    Covered a ys w ↔ (∀ pre, stopAt a w = some pre → hasStop a ys pre = true) ∧
      reach a w ≤ horizon a ys (visible a w) := by
  constructor
  · intro h; exact ⟨fun _ => cover_preserves_stop a h,cover_preserves_reach a h⟩
  · rintro ⟨stops,order⟩
    obtain ⟨other,mem,view,late⟩ := (witness a ys (visible a w) _ (reach_pos a w)).mp
      order
    by_cases hit : a ∈ w
    · obtain ⟨pre,tail,clear,rfl⟩ := split_first a w hit
      obtain ⟨_,u,hu⟩ := (stops_iff a ys pre).mp (stops pre ((stop_iff a (pre++a::tail) pre).mpr ⟨clear,tail,rfl⟩))
      have vw : visible a other = pre ++ visible a tail := by
        simpa [visible,List.filter_append,show pre.filter (· != a) = pre from clean_view a pre clear] using view
      have bound : pre.length < reach a other := by
        rw [prefix_reach a pre _ clear] at late
        simp [reach] at late; omega
      obtain ⟨t,rfl,vt⟩ := past a pre _ other vw bound
      exact Or.inr ⟨pre,tail,clear,rfl,⟨u,hu⟩,⟨t,mem,vt⟩⟩
    · have clean := clean_view a w hit
      have full : (visible a other).length+2 ≤ reach a other := by simpa [view,clean,clean_reach a w hit] using late
      have ov := clean_view a other (full_reach a other full)
      exact Or.inl ⟨hit,(ov.symm.trans (view.trans clean)) ▸ mem⟩

theorem cover_inclusion (a : Op) (xs ys : List (List Op)) :
    (∀ w ∈ xs, Covered a ys w) ↔
    (∀ pre, hasStop a xs pre = true → hasStop a ys pre = true) ∧
    (∀ v, horizon a xs v ≤ horizon a ys v) := by
  constructor
  · intro covers
    constructor
    · intro pre h
      obtain ⟨w,hw,seen⟩ := List.any_eq_true.mp h
      exact cover_preserves_stop a (covers w hw) (beq_iff_eq.mp seen)
    · intro v
      by_cases pos : 0 < horizon a xs v
      · obtain ⟨w,hw,rfl,late⟩ := (witness a xs v _ pos).mp (Nat.le_refl _)
        exact Nat.le_trans late (cover_preserves_reach a (covers w hw))
      · omega
  · rintro ⟨stops,order⟩ w hw
    exact (covered_iff a ys w).mpr ⟨fun pre seen => stops pre (List.any_eq_true.mpr ⟨w,hw,beq_iff_eq.mpr seen⟩),
      Nat.le_trans (own_reach a xs hw) (order _)⟩

/-- With arbitrary branching schedules, equality of the stop-prefix set and
    the per-route latest reach is exactly equality under all typed discard clients. -/
theorem exact (a : Op) (empty : R a → False) {p : Frames Op R E X} {q : Frames Op R D X}
    (ps : Supported a p) (qs : Supported a q) : Clients p q ↔
    quiet p = quiet q ∧ (quiet p = true →
      hasStop a (words p) = hasStop a (words q) ∧ horizon a (words p) = horizon a (words q)) := by
  rw [clients_covered_iff a empty ps qs]
  constructor
  · rintro ⟨ok,cover⟩
    refine ⟨ok,fun hp => ?_⟩
    obtain ⟨pq,qp⟩ := cover hp
    obtain ⟨sp,lp⟩ := (cover_inclusion a _ _).mp pq
    obtain ⟨sq,lq⟩ := (cover_inclusion a _ _).mp qp
    exact ⟨funext (fun t => Bool.eq_iff_iff.mpr ⟨sp t,sq t⟩),funext (fun v => Nat.le_antisymm (lp v) (lq v))⟩
  · rintro ⟨ok,maps⟩
    refine ⟨ok,fun hp => ?_⟩
    obtain ⟨stops,late⟩ := maps hp
    rw [cover_inclusion,cover_inclusion,stops,late]
    simp

/-- Finite comparison. Only paths generated by the two sources can supply
    a distinguishing prefix or route. No enumeration of handler stacks is needed. -/
def checkPath (a : Op) (ys : List (List Op)) (w : List Op) : Bool :=
  (stopAt a w).all (hasStop a ys) && decide (reach a w ≤ horizon a ys (visible a w))

theorem checkPath_correct (a : Op) (ys : List (List Op)) (w : List Op) :
    checkPath a ys w = true ↔ Covered a ys w := by
  rw [covered_iff,checkPath,Bool.and_eq_true,decide_eq_true_eq]
  cases h : stopAt a w <;> simp

def compareRoutes (a : Op) (p : Frames Op R E X) (q : Frames Op R D X) : Bool :=
  quiet p == quiet q && (!quiet p ||
    ((words p).all (checkPath a (words q)) && (words q).all (checkPath a (words p))))

theorem compareRoutes_correct (a : Op) (empty : R a → False) {p : Frames Op R E X} {q : Frames Op R D X}
    (ps : Supported a p) (qs : Supported a q) : compareRoutes a p q = true ↔ Clients p q := by
  rw [clients_covered_iff a empty ps qs]
  cases hp : quiet p <;> cases hq : quiet q <;> simp [compareRoutes,hp,hq,List.all_eq_true,checkPath_correct]

end Koto.OpenHandler.MixedSchedule
