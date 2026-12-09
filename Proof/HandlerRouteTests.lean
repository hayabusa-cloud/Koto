import Proof.HandlerTests

/-! Typed observations on a review route that can withdraw at a variable position. -/

namespace Koto.OpenHandler.MixedSchedule
open Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

abbrev visible (a : Op) (w : List Op) := w.filter (· != a)

/-- The raw word must pass the prefix before any withdrawal. The remaining
    answerable questions must then match the suffix, allowing withdrawals. -/
def through (a : Op) : List Op → List Op → List Op → Bool
  | [], post, w => decide (visible a w = post)
  | _::_, _, [] => false
  | b::bs, post, c::cs => b == c && through a bs post cs

theorem through_iff (a : Op) (pre post w : List Op) :
    through a pre post w = true ↔ ∃ v, w = pre ++ v ∧ visible a v = post := by
  induction pre generalizing w with
  | nil => simp [through]
  | cons b bs ih =>
    cases w with
    | nil => simp [through]
    | cons c cs =>
      simp only [through,Bool.and_eq_true,beq_iff_eq,ih,List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨rfl,v,eq,view⟩
        exact ⟨v,⟨rfl,eq⟩,view⟩
      · rintro ⟨v,⟨rfl,eq⟩,view⟩
        exact ⟨rfl,v,eq,view⟩

private abbrev Stage (R : Op → Type) := Handler (Option Op) (Reply R) Unit Unit Unit

/-- Pass a withdrawal through each remaining matcher. An earlier matcher can
    still reject a withdrawal before the required literal prefix is consumed. -/
private def forward (a : Op) (h : Stage R) : Stage R :=
  {h with clause := fun x => if x = some a then none else h.clause x}

private def transparent (a : Op) : List (Sigma R) → TestStack R Unit Unit
  | [] => .push (.delimiter .shallow (forward a endMarker)) .done
  | ⟨o,r⟩::s => .push (.delimiter .shallow (forward a (letter o r))) (transparent a s)

private def strict : List (Sigma R) → TestStack R Unit Unit → TestStack R Unit Unit
  | [], rest => rest
  | ⟨o,r⟩::s, rest => .push (.delimiter .shallow (letter o r)) (strict s rest)

private theorem transparent_empty (a : Op) (s : List (Sigma R)) :
    pull (transparent a s) (fun _ => true) [] = true := by
  induction s <;> simp_all [transparent,pull,handleWord,forward,letter,endMarker,test]

private theorem strict_empty (s : List (Sigma R)) (rest : TestStack R Unit Unit)
    (ok : pull rest (fun _ => true) [] = true) : pull (strict s rest) (fun _ => true) [] = true := by
  induction s <;> simp_all [strict,pull,handleWord,letter,test]

private theorem skip_head (a : Op) (s : List (Sigma R)) (u : List (Option Op)) :
    pull (transparent a s) (fun _ => true) (some a :: u) = pull (transparent a s) (fun _ => true) u := by
  induction s generalizing u with
  | nil => simp [transparent,pull,handleWord,forward,endMarker]
  | cons entry s ih =>
    obtain ⟨o,r⟩ := entry
    simp only [transparent,pull,handleWord,forward,letter,eq_self,ite_true]
    exact congrArg (handleWord false (forward a (letter o r)) u) (funext ih)

private theorem transparent_word (a : Op) (empty : R a → False) (s : List (Sigma R)) (u : List Op) :
    pull (transparent a s) (fun _ => true) (u.map some ++ [none]) = decide (visible a u ≠ s.map Sigma.fst) := by
  cases u with
  | nil => cases s <;> simp [visible,transparent,pull,handleWord,forward,letter,endMarker,test,reinstalls,transparent_empty]
  | cons b u =>
    by_cases hit : b = a
    · subst b
      rw [List.map_cons,List.cons_append,skip_head,transparent_word a empty s u]
      simp [visible]
    · cases s with
      | nil => simp [visible,transparent,pull,handleWord,forward,endMarker,reinstalls,hit]
      | cons e s =>
        obtain ⟨o,r⟩ := e
        by_cases same : o = b
        · subst b
          simpa [visible,transparent,pull,handleWord,forward,letter,test,reinstalls,hit] using transparent_word a empty s u
        · simp [visible,transparent,pull,handleWord,forward,letter,reinstalls,hit,same,Ne.symm same,transparent_empty]
termination_by u.length

private theorem strict_word (a : Op) (empty : R a → False) (pre post : List (Sigma R)) (w : List Op) :
    pull (strict pre (transparent a post)) (fun _ => true) (w.map some ++ [none]) =
      !through a (pre.map Sigma.fst) (post.map Sigma.fst) w := by
  induction pre generalizing w with
  | nil => simpa [strict,through] using transparent_word a empty post w
  | cons pair pre ih =>
    obtain ⟨b,r⟩ := pair
    cases w with
    | nil => simp [strict,through,pull,handleWord,letter,reinstalls,strict_empty _ _ (transparent_empty a post)]
    | cons c w =>
      by_cases eq : b = c
      · subst c
        simpa [strict,through,pull,handleWord,letter,reinstalls,test] using ih w
      · simp [strict,through,pull,handleWord,letter,reinstalls,eq,strict_empty _ _ (transparent_empty a post)]

/-- A typed test for one whole visible word and one prefix that the ballot must pass. -/
def testThrough (a : Op) (pre post : List (Sigma R)) : TestStack R X Unit :=
  .push (.bind (.ask none (.ret fun _ => ()))) (strict pre (transparent a post))

theorem testThrough_word (a : Op) (empty : R a → False) (pre post : List (Sigma R)) (w : List Op) :
    pull (testThrough (X := X) a pre post) (fun _ => true) (w.map some) =
      !through a (pre.map Sigma.fst) (post.map Sigma.fst) w := strict_word a empty pre post w

private def stopFirst (a : Op) : Handler (Option Op) (Reply R) X Unit X where
  onReturn := .ask (some a) (.ret fun _ => ())
  clause o := if o = some a then some (.stop ()) else none

private theorem stop_word (a : Op) (w : List Op) (k : List (Option Op) → Bool) :
    handleWord false (stopFirst (R := R) (X := X) a) (w.map some) k =
    k ((if a ∈ w then w.takeWhile (· != a) else w ++ [a]).map some) := by
  induction w generalizing k with
  | nil => simp [stopFirst,handleWord,test]
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; simp [stopFirst,handleWord]
    · by_cases seen : a ∈ w <;> simpa [stopFirst,handleWord,eq,Ne.symm eq,seen] using ih (fun u => k (some b :: u))

omit [DecidableEq Op] in
private theorem excludes (a : Op) (empty : R a → False) (s : List (Sigma R)) : a ∉ s.map Sigma.fst := by
  rintro h
  obtain ⟨⟨o,r⟩,_,eq⟩ := List.mem_map.mp h
  exact empty (eq ▸ r)

/-- Match only the part before the first withdrawal. On ordinary return the
    extra withdrawal generated outside the delimiter makes the match fail. -/
def testPrefix (a : Op) (pre : List (Sigma R)) : TestStack R X Unit :=
  .push (.delimiter .shallow (stopFirst a)) (probeReplies pre)

theorem testPrefix_word (a : Op) (empty : R a → False) (pre : List (Sigma R)) (w : List Op) :
    pull (testPrefix (X := X) a pre) (fun _ => true) (w.map some) =
      decide (¬(a ∈ w ∧ w.takeWhile (· != a) = pre.map Sigma.fst)) := by
  simp only [testPrefix,pull,reinstalls,stop_word,pull_probeReplies]
  by_cases h : a ∈ w
  · simp [h]
  · have ne : w ++ [a] ≠ pre.map Sigma.fst := fun eq => excludes a empty pre (eq ▸ (by simp : a ∈ w ++ [a]))
    simp [h,ne]

end Koto.OpenHandler.MixedSchedule
