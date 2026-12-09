import Proof.Audit

/-! A pending ballot returns its vote in ordinary play. A review mode can
    ask for a second opinion several times. A replacement worker may install
    a policy which retains a close on one such sequence. -/
namespace Koto.Examples.BallotReview
open OpenHandler (Frames erase quiet)
open OpenHandler.Discard (Reply mark probe words requests)
open Sequence (Value)

private abbrev Answers (_ : Unit) := Bool
private abbrev Body (E X : Type) := Frames Unit Answers E X

/-- Review i asks for i+1 judgments. Different reviews use the same
    operation name, so the order and length of a saved word matter. -/
def reviews (i : Fin n) : List Unit := List.replicate (i.val+1) ()

private theorem reviews_inj {i j : Fin n} : reviews i = reviews j ↔ i = j := by
  constructor
  · intro h
    have lengths := congrArg List.length h
    simp [reviews] at lengths
    exact Fin.ext lengths
  · rintro rfl; rfl

private def askEach (vote : E → Bool) : List Unit → Body E Bool
  | [] => .ret vote
  | _::rest => .ask () (askEach (vote ∘ Prod.fst) rest)

private theorem listed (vote : E → Bool) (w : List Unit) : words (askEach vote w) = [w] := by
  induction w generalizing E <;> simp_all [askEach,words]

private theorem asks_quiet (vote : E → Bool) (w : List Unit) : quiet (askEach vote w) = true := by
  induction w generalizing E <;> simp_all [askEach,quiet]

def offers (enabled : Fin n → Bool) :
    List (Fin n) → Body (Option (Fin n) × Bool) Bool
  | [] => .ret Prod.snd
  | i::is => .branch (fun env => env.1 == some i)
      (if enabled i then askEach Prod.snd (reviews i) else .ret Prod.snd)
      (offers enabled is)

def ballot (enabled : Fin n → Bool) := offers enabled (List.finRange n)

theorem ordinary (enabled : Fin n → Bool) (vote : Bool) :
    erase (ballot enabled) (none,vote) = .ret vote := by
  unfold ballot
  generalize List.finRange n = is
  induction is <;> simp_all [offers,erase]

private theorem permits (enabled : Fin n → Bool) (is : List (Fin n)) :
    quiet (offers enabled is) = true := by
  induction is with
  | nil => rfl
  | cons i is ih => cases b : enabled i <;> simp [offers, quiet, b, asks_quiet, ih]

private theorem listed_review (enabled : Fin n → Bool) (i : Fin n) (is : List (Fin n)) :
    reviews i ∈ words (offers enabled is) ↔ i ∈ is ∧ enabled i = true := by
  induction is with
  | nil => simp [offers, words, reviews]
  | cons j is ih =>
    have nonempty : reviews i ≠ [] := by simp [reviews]
    cases b : enabled j <;>
      simp [offers, words, b, listed, nonempty, reviews_inj, ih]
    · intro active eq; subst j; simp_all
    · constructor
      · rintro (rfl | h)
        · exact ⟨.inl rfl,b⟩
        · exact ⟨.inr h.1,h.2⟩
      · rintro ⟨h,active⟩
        exact h.elim Or.inl (fun mem => .inr ⟨mem,active⟩)

def reviewStack (i : Fin n) := probe (R := Answers) (X := Bool) (fun _ => false) (reviews i)

theorem installed (enabled : Fin n → Bool) (i : Fin n) :
    quiet (SavedStack.plug (reviewStack i) (mark (ballot enabled))) = !(enabled i) := by
  apply Bool.eq_iff_iff.mpr
  unfold reviewStack ballot
  rw [OpenHandler.Discard.probe_allows _ _ _ (permits ..), listed_review]
  simp

private theorem ask_run (vote : E → Bool) (env : E) (w : List Unit) :
    erase (mark (askEach vote w)) env = requests (w.map some) (.ret (vote env)) := by
  induction w generalizing E with
  | nil => rfl
  | cons u w ih =>
    cases u
    apply congrArg (EffectHandler.Tree.ask (some ()))
    exact funext (fun a => ih (vote ∘ Prod.fst) (env,a))

private def route (enabled : Fin n → Bool) (is : List (Fin n)) : Option (Fin n) → List Unit
  | none => []
  | some i => if i ∈ is ∧ enabled i then reviews i else []

private theorem offers_run (enabled : Fin n → Bool) (is : List (Fin n))
    (mode : Option (Fin n)) (vote : Bool) :
    erase (mark (offers enabled is)) (mode,vote) =
      requests ((route enabled is mode).map some) (.ret vote) := by
  induction is with
  | nil => cases mode <;> simp [route, offers, mark, erase, requests]
  | cons j is ih =>
    cases mode with
    | none => exact ih
    | some i =>
      by_cases same : i = j
      · subst j
        cases active : enabled i <;> simp [offers, active, mark, erase, route, requests, ask_run]
      · simpa [offers, mark, erase, route, same] using ih

theorem resume_image (enabled : Fin n → Bool) (i : Fin n) (mode : Option (Fin n)) (vote : Bool) :
    erase (SavedStack.plug (reviewStack i) (mark (ballot enabled))) (mode,vote) =
      if mode = some i ∧ enabled i then .act .close (.ret ()) else .ret () := by
  rw [reviewStack, ballot, OpenHandler.Discard.probe_execution _ _ _ _ _ _ (offers_run ..)]
  cases mode with
  | none => simp [route, reviews]
  | some j =>
    cases active : enabled j <;> by_cases eq : j = i <;>
      simp_all [route, reviews_inj, show [] ≠ reviews i by simp [reviews]]

/-- Run the actual stopping clause on the outstanding ballot. The ordinary
    mode has been fixed; its newly supplied answer has not. -/
def image (enabled : Fin n → Bool) (i : Fin n) : Option Branch.Program :=
  OpenHandler.Pending.stopImage (some ()) (SavedStack.plug (reviewStack i) (mark (ballot enabled))) none

theorem exit_image (enabled : Fin n → Bool) (i : Fin n) :
    image enabled i = if enabled i then none else some (.pure .unit) := by
  change (if quiet (SavedStack.plug (reviewStack i) (mark (ballot enabled)))
    then some (Branch.Program.pure .unit) else none) = _
  rw [installed enabled i]
  cases enabled i <;> rfl

/-- A report that supports every future review distinguishes all 2^n
    configurations, even though every normal reply is the same vote. -/
theorem distinct_reports (encode : (Fin n → Bool) → C) (read : C → Fin n → Bool)
    (correct : ∀ set i, read (encode set) i = (image set i).isSome) : Function.Injective encode := by
  intro a b same
  funext i
  have obs : (image a i).isSome = (image b i).isSome :=
    (correct a i).symm.trans (same ▸ correct b i)
  rw [exit_image, exit_image] at obs
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- The live example uses eight optional reviews. The output fields record
    the results of endpoint extraction and of running each resumed stack. -/
private def closeResult : EffectHandler.Tree (Option Unit) (Reply Answers) Unit → Option Bool
  | .ret () => some false
  | .act .close (.ret ()) => some true
  | _ => none

private def bits (f : Fin 8 → Option Bool) : Option Nat :=
  (List.finRange 8).foldlM (fun sum i => do
    return sum + (if ← f i then 2^i.val else 0)) 0

def reference (mask : Nat) : Option String := do
  let enabled := fun (i : Fin 8) => mask.testBit i.val
  let closes := fun i mode => closeResult
    (erase (SavedStack.plug (reviewStack i) (mark (ballot enabled))) (mode,true))
  let drop ← bits fun i => some (image enabled i).isSome
  let ordinary ← bits fun i => closes i none
  let matched ← bits fun i => closes i (some i)
  let other ← bits fun i => closes i (some (i+1))
  return "{\"source\":" ++ toString mask ++ ",\"discard\":" ++ toString drop ++
    ",\"ordinary\":" ++ toString ordinary ++ ",\"matched\":" ++ toString matched ++
    ",\"other\":" ++ toString other ++ "}\n"

private def recorded := include_str "../testdata/ballot-review.json"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem recorded_decisions :
    reference 165 = some recorded := by decide +kernel

#koto_audit ordinary
#koto_audit installed
#koto_audit resume_image
#koto_audit exit_image
#koto_audit distinct_reports
#koto_audit recorded_decisions

end Koto.Examples.BallotReview
