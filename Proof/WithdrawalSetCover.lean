import Proof.MixedWithdrawal

/-! Selecting a smallest collection of old alternatives can express Set Cover.
    Every branch follows a subsequence of the same list of withdrawal reasons. -/
namespace Koto.OpenHandler.MixedReplies.SetCover
open Discard
variable {A : Type} [DecidableEq A]
/-- Every source request in the construction has an empty reply type. -/
def noReply (_ : A) : Option Empty := none

private theorem clean (a : A) (w : List A) (fresh : a ∉ w) : w.filter (· != a) = w := by
  apply List.filter_eq_self.mpr
  intro b hb
  exact bne_iff_ne.mpr (fun eq => fresh (eq ▸ hb))

private theorem step (a : A) (w : List A) (fresh : a ∉ w) (ws : List (List A)) :
    Covers noReply ws (a::w) ↔ (∃ v ∈ ws, v.head? = some a) ∧ Covers noReply (ws.map (List.filter (· != a))) w := by
  have forms : requirements noReply (a::w) = .first (some a) :: (requirements noReply w).map (.ignoreLabel a) := by
    simp [requirements,noReply,clean a w fresh]
  constructor
  · intro h
    obtain ⟨v,hv,hit⟩ := h (.first (some a)) (by rw [forms]; simp)
    refine ⟨⟨v,hv,by simpa using hit⟩,?_⟩
    intro t ht
    obtain ⟨z,hz,yes⟩ := h (.ignoreLabel a t) (by rw [forms]; simp [ht])
    exact ⟨_,List.mem_map_of_mem hz,by simpa using yes⟩
  · rintro ⟨⟨v,hv,head⟩,tail⟩ t ht
    rw [forms] at ht
    rcases ht with _ | _
    · exact ⟨v,hv,by simp [head]⟩
    · rename_i ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      obtain ⟨u,hu,yes⟩ := tail s hs
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
      exact ⟨z,hz,by simpa using yes⟩

/-- Include a permanent empty return. Each chosen set contributes one old path. -/
def branches (order : List A) (sets : List (A → Bool)) := [] :: sets.map (order.filter ·)

private theorem drop_first (a : A) (w : List A) (fresh : a ∉ w) (f : A → Bool) :
    ((a::w).filter f).filter (· != a) = w.filter f := by
  have h := clean a (w.filter f) (fun ha => fresh (List.mem_filter.mp ha).1)
  cases hit : f a <;> simp [hit,h]

omit [DecidableEq A] in
private theorem has_head (a : A) (w : List A) (fresh : a ∉ w) (f : A → Bool) :
    ((a::w).filter f).head? = some a ↔ f a = true := by
  cases hit : f a with
  | true => simp [hit]
  | false =>
    simp only [List.filter_cons_of_neg,hit,Bool.false_eq_true,not_false_eq_true,iff_false]
    intro eq
    exact fresh (List.mem_filter.mp (List.mem_of_head? eq)).1

/-- In source order a selected path witnesses each withdrawal it contains.
    The union of the selected sets covers the target exactly when adding the
    target preserves every typed ordinary-discard observer. -/
theorem membership (order : List A) (distinct : order.Nodup) (sets : List (A → Bool)) :
    Covers noReply (branches order sets) order ↔ ∀ a ∈ order, ∃ f ∈ sets, f a = true := by
  induction order with
  | nil => simp [Covers,requirements,branches]
  | cons a w ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have tails : (branches (a::w) sets).map (List.filter (· != a)) = branches w sets := by
      simp [branches,List.map_map,Function.comp_def,drop_first a w fresh]
    rw [step a w fresh,tails,ih rest]
    have heads : (∃ v ∈ branches (a::w) sets, v.head? = some a) ↔ ∃ f ∈ sets, f a = true := by
      constructor
      · rintro ⟨v,hv,head⟩
        rcases List.mem_cons.mp hv with rfl | old
        · contradiction
        · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp old
          exact ⟨f,hf,(has_head a w fresh f).mp head⟩
      · rintro ⟨f,hf,hit⟩
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hf),(has_head a w fresh f).mpr hit⟩
    rw [heads]
    simp

/-- Cardinality is preserved. The same budget counts chosen input sets and
    the old paths available as positive evidence (the empty return is free). -/
theorem budget (order : List A) (distinct : order.Nodup) (sets : Fin m → A → Bool) (b : Nat) :
    (∃ choice : List (Fin m), choice.length ≤ b ∧ Covers noReply (branches order (choice.map sets)) order) ↔
    ∃ choice : List (Fin m), choice.length ≤ b ∧ ∀ a ∈ order, ∃ i ∈ choice, sets i a = true := by
  simp only [membership order distinct]
  apply exists_congr
  intro picks
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  constructor
  · rintro ⟨f,hf,yes⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    exact ⟨i,hi,yes⟩
  · rintro ⟨i,hi,yes⟩
    exact ⟨sets i,List.mem_map_of_mem hi,yes⟩

private def fromPaths (i : Nat) (v : List A) : List (List A) → Frames A (fun _ => Empty) Nat Unit
  | [] => path v (fun _ => ())
  | w::ws => .branch (· == i) (path v (fun _ => ())) (fromPaths (i+1) w ws)

omit [DecidableEq A] in
private theorem paths (i : Nat) (v : List A) : ∀ ws, words (fromPaths i v ws) = v :: ws ∧ quiet (fromPaths i v ws) = true
  | [] => by simp [fromPaths,word_path,quiet_path]
  | w::ws => by
    obtain ⟨ih,ok⟩ := paths (i+1) w ws
    simp [fromPaths,words,quiet,word_path,quiet_path,ih,ok]

/-- An executable source with room for every old alternative. -/
def ballot (order : List A) (sets : List (A → Bool)) := fromPaths 0 [] (sets.map (order.filter ·))

/-- The reduction observes a real edit under all admitted handler installations. -/
theorem edit (order : List A) (distinct : order.Nodup) (sets : List (A → Bool)) (g : Nat → Bool) :
    let p := ballot order sets
    Clients p (.branch g p (path order (fun _ => ()))) ↔ ∀ a ∈ order, ∃ f ∈ sets, f a = true := by
  dsimp only [ballot]
  obtain ⟨eq,quiet⟩ := paths 0 [] (sets.map (order.filter ·))
  rw [add_path_iff noReply _ _ _ _ quiet (fun _ _ _ => Empty.elim)]
  exact (congrArg (fun ws => Covers noReply ws order) eq).to_iff.trans (membership order distinct sets)

end Koto.OpenHandler.MixedReplies.SetCover
