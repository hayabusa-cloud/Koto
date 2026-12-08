import Proof.HandlerProtocol

/-! A handler that resumes at its captured state can be tested against
every legal tail by inspecting one traversal of its own prefix. -/
namespace Koto.HandlerProtocol

inductive Forced (step : S → α → Option S) : S → List α → S → Prop where
  | nil : Forced step s [] s
  | cons : step s a = some t → (∀ b u, step s b = some u → b = a) →
      Forced step t w u → Forced step s (a :: w) u

theorem Forced.append (hu : Forced step s u t) (hv : Forced step t v z) :
    Forced step s (u ++ v) z := by
  induction hu with
  | nil => exact hv
  | cons edge only _ ih => exact .cons edge only (ih hv)

private theorem forced_fits [DecidableEq α] (cycle : Forced step s (pre : List α) s) :
    Fits step s pre := by
  intro w u legal
  induction w generalizing s pre with
  | nil => exact ⟨pre, rfl⟩
  | cons b w ih =>
    cases cycle with
    | nil => exact ⟨[], pass_empty _⟩
    | @cons _ a t rest _ edge only path =>
      cases next : step s b with
      | none => simp [walk, next] at legal
      | some v =>
        obtain rfl := only b v next
        have e : t = v := Option.some.inj (edge.symm.trans next)
        subst v
        have rotated := path.append (Forced.cons edge only .nil)
        obtain ⟨r, moved⟩ := ih rotated (by simpa [walk, edge] using legal)
        exact ⟨r, by simpa [pass] using moved⟩

private theorem fits_forces [DecidableEq α] (word prior : List α)
    (path : walk step s word = some u) (fits : Fits step s (word ++ prior)) :
    Forced step s word u := by
  induction word generalizing s prior with
  | nil => cases path; exact .nil
  | cons a rest ih =>
    cases edge : step s a with
    | none => simp [walk, edge] at path
    | some t =>
      have each := (fits_step ..).mp fits
      obtain ⟨r, moved, next⟩ := each a t edge
      have er : (rest ++ prior) ++ [a] = r := by simpa [pass] using moved
      subst r
      refine .cons edge (fun b v e => ?_) (ih (prior ++ [a]) (by simpa [walk, edge] using path)
        (by simpa [List.append_assoc] using next))
      by_cases same : b = a
      · exact same
      · obtain ⟨r, eq, _⟩ := each b v e
        simp [pass, Ne.symm same] at eq

theorem fits_iff_forced [DecidableEq α] (pre : List α) (loop : walk step s pre = some s) :
    Fits step s pre ↔ Forced step s pre s :=
  ⟨fun fits => fits_forces pre [] loop (by simpa using fits), forced_fits⟩

/-- A complete list at every state is one way to justify a scan. -/
def Covers (step : S → α → Option S) (labels : S → List α) :=
  ∀ s a t, step s a = some t → a ∈ labels s

def alternative [DecidableEq α] (step : S → α → Option S) (labels : S → List α) (s : S) (a : α) :=
  (labels s).find? fun b => decide (b ≠ a) && (step s b).isSome

private theorem alternative_hit [DecidableEq α] (step : S → α → Option S) (labels : S → List α) (a : α)
    (hit : alternative step labels s a = some b) : b ≠ a ∧ ∃ t, step s b = some t := by
  simpa [Option.isSome_iff_exists] using List.find?_some hit

private theorem alternative_none [DecidableEq α] (cover : Covers step labels) (a : α) :
    alternative step labels s a = none ↔ ∀ b t, step s b = some t → b = a := by
  constructor
  · intro miss b t edge
    by_cases same : b = a
    · exact same
    · have no := List.find?_eq_none.mp miss b (cover s b t edge)
      simp [same, edge] at no
  · intro only
    apply List.find?_eq_none.mpr
    intro b _ hit
    obtain ⟨diff, t, e⟩ : b ≠ a ∧ ∃ t, step s b = some t := by
      simpa [Option.isSome_iff_exists] using hit
    exact diff (only b t e)

/-- A found alternative needs only its transition. If the search finds
none, justify uniqueness at this state and continue along the prescribed
action. No other states contribute a premise. -/
def CompleteOn [DecidableEq α] (step : S → α → Option S) (labels : S → List α) (s : S) :
    List α → Prop
  | [] => True
  | a :: rest => alternative step labels s a = none →
      (∀ b t, step s b = some t → b = a) ∧
      ∀ t, step s a = some t → CompleteOn step labels t rest

theorem Covers.completeOn [DecidableEq α] {step : S → α → Option S}
    (cover : Covers step labels) (s : S) (pre : List α) :
    CompleteOn step labels s pre := by
  induction pre generalizing s with
  | nil => trivial
  | cons a rest ih =>
    intro miss
    exact ⟨(alternative_none cover a).mp miss, fun t _ => ih t⟩

def deviation [DecidableEq α] (step : S → α → Option S) (labels : S → List α) (s : S) :
    List α → Option (List α)
  | [] => none
  | a :: rest =>
    match alternative step labels s a with
    | some b => some [b]
    | none => (step s a).bind fun t => (deviation step labels t rest).map (a :: ·)

private theorem scan_forced [DecidableEq α] (pre : List α) (check : CompleteOn step labels s pre)
    (path : walk step s pre = some u) : deviation step labels s pre = none ↔ Forced step s pre u := by
  induction pre generalizing s with
  | nil => cases path; exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons a rest ih =>
    cases edge : step s a with
    | none => simp [walk, edge] at path
    | some t =>
      have path' : walk step t rest = some u := by simpa [walk, edge] using path
      cases choice : alternative step labels s a with
      | none =>
        obtain ⟨only, next⟩ := check choice
        simp only [deviation, choice, edge, Option.bind_some, Option.map_eq_none_iff, ih (next t edge) path']
        constructor
        · exact .cons edge only
        · intro f
          cases f with
          | cons e _ f => cases Option.some.inj (edge.symm.trans e); exact f
      | some b =>
        obtain ⟨diff, v, e⟩ := alternative_hit _ _ _ choice
        simp only [deviation, choice, reduceCtorEq, false_iff]
        intro f
        cases f with
        | cons _ only _ => exact diff (only b v e)

theorem scan_exact [DecidableEq α] (pre : List α) (check : CompleteOn step labels s pre)
    (loop : walk step s pre = some s) :
    deviation step labels s pre = none ↔ Fits step s pre :=
  (scan_forced pre check loop).trans (fits_iff_forced pre loop).symm

/-- A reported word is legal, fails the suffix calculation, and is
shortest among all such words. Its length is at most the prefix length.
The accumulator tracks the part already traversed in this period. -/
private theorem scan_witness [DecidableEq α] (rest prior : List α) (check : CompleteOn step labels s rest)
    (bad : deviation step labels s rest = some w) :
    (∃ u, walk step s w = some u) ∧ pass (rest ++ prior) w = none ∧ w.length ≤ rest.length ∧
    ∀ v t, walk step s v = some t → v.length < w.length → ∃ r, pass (rest ++ prior) v = some r := by
  induction rest generalizing s prior w with
  | nil => cases bad
  | cons a rest ih =>
    cases choice : alternative step labels s a with
    | some b =>
      obtain ⟨diff, t, edge⟩ := alternative_hit _ _ _ choice
      have eq : [b] = w := by simpa [deviation, choice] using bad
      subst w
      refine ⟨⟨t, by simp [walk, edge]⟩, by simp [pass, Ne.symm diff], by simp, ?_⟩
      intro v _ _ short
      cases v with
      | nil => exact ⟨_, rfl⟩
      | cons _ _ => simp at short
    | none =>
      obtain ⟨only, next⟩ := check choice
      cases edge : step s a with
      | none => simp [deviation, choice, edge] at bad
      | some t =>
        obtain ⟨xs, found, eq⟩ := Option.map_eq_some_iff.mp
          (show (deviation step labels t rest).map (a :: ·) = some w by
            simpa [deviation, choice, edge] using bad)
        subst w
        obtain ⟨⟨u, path⟩, fail, bound, shorter⟩ := ih (prior ++ [a]) (next t edge) found
        refine ⟨⟨u, by simpa [walk, edge] using path⟩,
          by simpa [pass, List.append_assoc] using fail, by simpa using bound, ?_⟩
        intro v u valid short
        cases v with
        | nil => exact ⟨_, rfl⟩
        | cons b v =>
          cases e : step s b with
          | none => simp [walk, e] at valid
          | some t' =>
            obtain rfl := only b t' e
            obtain ⟨r, ok⟩ := shorter v u (by simpa [walk, edge] using valid) (by simpa using short)
            exact ⟨r, by simpa [pass, List.append_assoc] using ok⟩

theorem shortest_deviation [DecidableEq α] (pre : List α) (check : CompleteOn step labels s pre)
    (bad : deviation step labels s pre = some w) :
    (∃ u, walk step s w = some u) ∧ pass pre w = none ∧ w.length ≤ pre.length ∧
    ∀ v t, walk step s v = some t → v.length < w.length → ∃ r, pass pre v = some r := by
  simpa using scan_witness pre [] check bad

/-- One successful traversal certifies exactly when every legal resume
and subsequent legal clause suffix can be reproduced after the raw tail. -/
theorem all_cuts [DecidableEq α] (pre : List α) (check : CompleteOn step labels s pre)
    (loop : walk step s pre = some s) :
    deviation step labels s pre = none ↔ ∀ w t, walk step s w = some t →
      ∀ post u, walk step t post = some u → ∃ extra,
        observe step (run (cut pre w post) (.ask .pause fun _ => .ret ())) s =
          some (w ++ extra, u, ()) ∧ walk step t extra = some u := by
  rw [scan_exact pre check loop]
  constructor
  · intro fits w t legal post u after
    obtain ⟨r, moved⟩ := fits w t legal
    exact ⟨r ++ post, (suffix_at_cut step pre w post _ loop legal after).mp (by simp [moved])⟩
  · intro every w t legal
    obtain ⟨r, same⟩ := every w t legal [] t rfl
    have moved := (suffix_at_cut step pre w [] r loop legal rfl).mpr same
    cases h : pass pre w with
    | none => simp [h] at moved
    | some v => exact ⟨v, rfl⟩

/-- All natural-number payloads are enabled. One candidate certifies a
shortest counterexample, without enumerating the enabled payloads. -/
theorem unbounded_payload :
    let step := fun (_ : Unit) (_ : Nat) => some ()
    let candidates := fun (_ : Unit) => [1]
    CompleteOn step candidates () [0] ∧ walk step () [0] = some () ∧
      deviation step candidates () [0] = some [1] ∧ ¬Covers step candidates := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro miss
    cases miss
  · intro all
    have zero := all () 0 () rfl
    simp at zero

/-- A protocol that only accepts zero can certify a forced step using an
empty list of candidates. The uniqueness proof comes from the protocol. -/
theorem forced_payload :
    let step := fun (_ : Unit) (a : Nat) => if a = 0 then some () else none
    let candidates := fun (_ : Unit) => ([] : List Nat)
    CompleteOn step candidates () [0] ∧ walk step () [0] = some () ∧
      deviation step candidates () [0] = none ∧ ¬Covers step candidates := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro _
    refine ⟨?_, fun _ _ => True.intro⟩
    intro b t edge
    by_cases h : b = 0
    · exact h
    · simp [h] at edge
  · intro all
    exact List.not_mem_nil (all () 0 () rfl)

private def binary (_ : S) := [false, true]
private def alternate (s a : Bool) := if a = s then some (!s) else none

/-- In a forced two-state cycle the residual depends on the tail length. -/
theorem alternating_cycle :
    walk alternate false [false,true] = some false ∧
    deviation alternate binary false [false,true] = none ∧
    pass [false,true] [false] = some [true,false] := by decide

private def countdown (start : Nat) : Nat → Bool → Option Nat
  | 0, _ => some start
  | k+1, false => some k
  | _+1, true => none

private theorem countdown_scan (start k : Nat) :
    walk (countdown start) k (List.replicate (k+1) false) = some start ∧
    deviation (countdown start) binary k (List.replicate (k+1) false) =
      some (List.replicate k false ++ [true]) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    change (walk (countdown start) k (List.replicate (k+1) false) = some start) ∧ _
    exact ⟨ih.1, congrArg (Option.map (false :: ·)) ih.2⟩

/-- A protocol branching only on the last step attains the length bound
at every positive prefix length. -/
theorem sharp_bound (n : Nat) :
    ∃ (step : Nat → Bool → Option Nat) (pre bad : List Bool),
      Covers step binary ∧ pre.length = n+1 ∧ walk step n pre = some n ∧
      deviation step binary n pre = some bad ∧ bad.length = pre.length := by
  obtain ⟨loop, found⟩ := countdown_scan n n
  refine ⟨countdown n, List.replicate (n+1) false, List.replicate n false ++ [true],
    ?_, by simp, loop, found, by simp⟩
  intro s a t _
  cases a <;> simp [binary]

end Koto.HandlerProtocol
