import Proof.Audit

/-! A withdrawn ballot cannot answer a follow-up. Both candidates use
    the same dispatcher when the new worker receives its ticket. -/
namespace Koto.Examples.BallotWithdrawal
open OpenHandler (Frames erase quiet)
open OpenHandler.Discard (normal path Query)
open EffectHandler (Tree)

inductive Label where | withdraw | review
  deriving DecidableEq

def Answer : Label → Type
  | .withdraw => Empty
  | .review => Bool

def reply : (a : Label) → Option (Answer a)
  | .withdraw => none
  | .review => some false

private abbrev Env := Bool × Bool
private abbrev F := Frames Label Answer
private def withdrawn (input : Env) := !input.2
private def poll : F Env Bool := .ask .review (.ret Prod.snd)
private def tailFrames : F (Env × Answer .withdraw) Bool := .ret fun env => env.1.2

def original : F Env Bool := .branch withdrawn (.ask .withdraw tailFrames) poll

def revised : F Env Bool := .branch withdrawn
  (.branch Prod.fst (.ask .withdraw tailFrames) (.ask .withdraw (OpenHandler.rename Prod.fst poll))) poll

theorem replacements (selector : Bool) (permit : D → Prop) :
    OpenHandler.Pending.Clients original revised selector selector permit permit :=
  OpenHandler.Pending.stopped_branch (fun r : Empty => r.elim) withdrawn Prod.fst tailFrames poll selector permit

/-- The new alternative survives per-path normalization. One consumer still
    cannot distinguish the two pending ballots under any typed stack. -/
theorem extra_path :
    let n := normal (fun a => (reply a).isSome)
    let w := [Label.withdraw,.review]
    w ∈ (OpenHandler.Discard.words revised).map n ∧ w ∉ (OpenHandler.Discard.words original).map n := by
  decide +kernel

/-- The generated client actually accepts one saved path and refuses the other.
    A later repetition of withdraw has no effect on this decision. -/
def compare (u v : List Label) : Option (Bool × Bool) := do
  let q ← OpenHandler.Discard.distinguish reply u v
  let source (w : List Label) := OpenHandler.Discard.mark (path (R := Answer) w (id : Unit → Unit))
  return (quiet (SavedStack.plug q.stack (source u)), quiet (SavedStack.plug q.stack (source v)))

theorem separated :
    compare [.withdraw,.review,.withdraw,.review] [.withdraw,.review,.review] = none ∧
    compare [.review,.withdraw,.review] [.withdraw,.review,.review] = some (true,false) := by
  decide +kernel

/-- A path has a known number of reviews. The only additional fact a
    successor needs is the position of the first withdrawal, if one occurs. -/
inductive History where
  | active (reviews : Nat)
  | withdrawn (before after : Nat)
  deriving DecidableEq

private def History.addReview : History → History
  | .active n => .active (n+1)
  | .withdrawn i j => .withdrawn (i+1) j

def history : List Label → History
  | [] => .active 0
  | .review::w => (history w).addReview
  | .withdraw::w => .withdrawn 0 (w.count .review)

def History.word : History → List Label
  | .active n => List.replicate n .review
  | .withdrawn i j => List.replicate i .review ++ .withdraw :: List.replicate j .review

private theorem word_add (h : History) : h.addReview.word = .review :: h.word := by
  cases h <;> simp [History.addReview,History.word,List.replicate_succ]

private theorem history_word (h : History) : history h.word = h := by
  cases h with
  | active n =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [History.word,List.replicate_succ,history,History.addReview] using congrArg History.addReview ih
  | withdrawn i j =>
    induction i with
    | zero => simp [History.word,history]
    | succ i ih => simpa [History.word,List.replicate_succ,history,History.addReview] using congrArg History.addReview ih

private def answers (a : Label) := (reply a).isSome

private theorem can_review : answers .review = true := rfl
private theorem cannot_withdraw : answers .withdraw = false := rfl

private theorem reviews_only (n : Nat) :
    normal answers (List.replicate n .review) = List.replicate n .review := by
  induction n with
  | zero => simp [normal]
  | succ n ih => simp [List.replicate_succ,normal,can_review,ih]

private theorem remaining (w : List Label) :
    w.filter (· != .withdraw) = List.replicate (w.count .review) .review := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ih,List.replicate_succ]

private theorem history_normal (w : List Label) : normal answers w = (history w).word := by
  induction w with
  | nil => simp [normal,history,History.word]
  | cons a w ih =>
    cases a with
    | review => simp [normal,can_review,history,word_add,ih]
    | withdraw => simp [normal,cannot_withdraw,history,History.word,remaining,reviews_only]

private def same (u v : List Label) :=
  OpenHandler.Discard.Clients (R := Answer) (path u (id : Unit → Unit)) (path v (id : Unit → Unit))

theorem history_exact (u v : List Label) : same u v ↔ history u = history v := by
  have classified (a : Label) : answers a = true ↔ Nonempty (Answer a) := by
    cases a with
    | withdraw =>
      constructor
      · intro bad; cases bad
      · rintro ⟨r⟩; exact r.elim
    | review => exact ⟨fun _ => ⟨false⟩,fun _ => rfl⟩
  rw [same,OpenHandler.Discard.paths_iff answers classified,history_normal,history_normal]
  exact ⟨fun eq => by simpa only [history_word] using congrArg history eq,congrArg History.word⟩

private def History.count : History → Nat
  | .active n => n
  | .withdrawn i j => i+j

private def History.slot : History → Nat
  | .active _ => 0
  | .withdrawn i _ => i+1

private theorem history_count (w : List Label) : (history w).count = w.count .review := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | withdraw => simp [history,History.count]
    | review =>
      cases h : history w <;> simp_all [history,History.count,History.addReview] <;> omega

/-- Two workers can combine summaries of successive pieces in stream order. -/
def History.join : History → History → History
  | .active n, .active m => .active (n+m)
  | .active n, .withdrawn i j => .withdrawn (n+i) j
  | .withdrawn i j, h => .withdrawn i (j+h.count)

theorem history_join (u v : List Label) : history (u ++ v) = (history u).join (history v) := by
  induction u with
  | nil => cases h : history v <;> simp [history,History.join,h]
  | cons a u ih =>
    cases a with
    | withdraw => simp [history,History.join,List.count_append,history_count]
    | review =>
      cases h : history u <;> cases j : history v <;>
        simp_all [history,History.join,History.addReview,History.count] <;> omega

/-- Zero means no withdrawal. Any positive slot is one plus the number
    of reviews before the first withdrawal. -/
def combineSlots (leftReviews left right : Nat) :=
  if left = 0 then (if right = 0 then 0 else leftReviews + right) else left

theorem combined_slot (u v : List Label) : (history (u++v)).slot =
    combineSlots (u.count .review) (history u).slot (history v).slot := by
  rw [history_join,← history_count u]
  cases history u <;> cases history v <;> simp [History.join,History.count,History.slot,combineSlots,Nat.add_assoc]

def receipt (w : List Label) (count : w.count .review = n) : Fin (n+2) :=
  ⟨(history w).slot,by
    have total := (history_count w).trans count
    cases h : history w <;> simp_all [History.slot,History.count] <;> omega⟩

private def fromSlot (n : Nat) (i : Fin (n+2)) : History :=
  if i.val = 0 then .active n else .withdrawn (i.val-1) (n-(i.val-1))

private theorem restore (h : History) (total : h.count = n) (i : Fin (n+2)) (pos : h.slot = i.val) :
    fromSlot n i = h := by
  cases h with
  | active r =>
    have z : i.val = 0 := pos.symm
    simp [fromSlot,z,← total,History.count]
  | withdrawn before after =>
    simp only [History.slot] at pos
    simp only [History.count] at total
    have nz : i.val ≠ 0 := by omega
    unfold fromSlot
    split
    next z => exact (nz z).elim
    next => congr 1 <;> omega

theorem receipt_exact (u v : List Label) (hu : u.count .review = n) (hv : v.count .review = n) :
    same u v ↔ receipt u hu = receipt v hv := by
  rw [history_exact]
  constructor
  · intro eq
    exact Fin.ext (congrArg History.slot eq)
  · intro eq
    rw [← restore (history u) ((history_count u).trans hu) (receipt u hu) rfl,
        ← restore (history v) ((history_count v).trans hv) (receipt v hv) rfl,eq]

/-- Every one of the n+2 receipts occurs. A report supporting all
    installations needs at least that many available messages. -/
theorem minimum_receipts (n k : Nat) (send : List Label → Fin k)
    (safe : ∀ u v, u.count .review = n → v.count .review = n → send u = send v → same u v) :
    n+2 ≤ k := by
  let sample := fun i : Fin (n+2) => (fromSlot n i).word
  have properties (i : Fin (n+2)) : (history (sample i)).slot = i.val ∧ (sample i).count .review = n := by
    rw [← history_count]
    simp only [sample,history_word]
    have bound := i.isLt
    by_cases z : i.val = 0 <;> simp [fromSlot,z,History.slot,History.count] <;> omega
  have inj : Function.Injective (fun i => send (sample i)) := by
    intro i j eq
    have observed := (history_exact ..).mp (safe _ _ (properties i).2 (properties j).2 eq)
    exact Fin.ext ((properties i).1.symm.trans ((congrArg History.slot observed).trans (properties j).1))
  have unique : ((List.finRange (n+2)).map fun i => send (sample i)).Nodup :=
    (List.nodup_finRange (n+2)).map (f := fun i => send (sample i)) fun _ _ ne h => ne (inj h)
  have sub : (List.finRange (n+2)).map (fun i => send (sample i)) ⊆ List.finRange k := fun x _ => List.mem_finRange x
  simpa using unique.length_le_of_subset sub

private def notices (mask : Nat) : List Label :=
  (List.finRange 8).flatMap fun i =>
    (if mask.testBit i.val then [.withdraw,.withdraw] else []) ++ (if i.val < 7 then [.review] else [])

private def firstSlot (mask : Nat) : Nat :=
  (((List.finRange 8).find? (fun i => mask.testBit i.val)).map (fun i => i.val+1)).getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem seven_reviews : ∀ mask : Fin 256,
    (history (notices mask.val)).count = 7 ∧ (history (notices mask.val)).slot = firstSlot mask.val := by
  decide +kernel

/-- Observe just the host policy used by the native example. A withdrawal
    stops. A review takes the supplied answer and returns the ballot result. -/
private def decision (p : F Env Bool) (vote review : Bool) : Option String :=
  match erase p (false,vote) with
  | .ask .withdraw _ => some "withdrawn"
  | .ask .review k => match k review with
    | .ret b => some (if b then "yes" else "no")
    | _ => none
  | _ => none

private def outcomes (p : F Env Bool) : Option String := do
  let cases := [(false,false),(false,true),(true,false),(true,true)]
  let values ← cases.mapM fun c => decision p c.1 c.2
  return "[" ++ String.intercalate "," (values.map (fun v => "\"" ++ v ++ "\"")) ++ "]"

private def reference : Option String := do
  return "{\"original\":" ++ (← outcomes original) ++ ",\"revised\":" ++ (← outcomes revised) ++ "}\n"

theorem recorded : reference = some (include_str "../testdata/withdrawal.json") := by decide +kernel

#koto_audit replacements
#koto_audit extra_path
#koto_audit separated
#koto_audit history_exact
#koto_audit history_join
#koto_audit combined_slot
#koto_audit receipt_exact
#koto_audit minimum_receipts
#koto_audit seven_reviews
#koto_audit recorded

namespace Menu
open OpenHandler.Scheduled
open OpenHandler.Discard (mark)

private def schedule : List (Sigma Answer) := List.replicate 7 ⟨.review,false⟩

/-- Each arm either has a compulsory close or offers seven reviews. An
    eight-bit mask places withdrawals in the gaps around the reviews. -/
private def arm : Option Nat → F Bool Unit
  | none => .act (fun _ => .close) (.ret fun _ => ())
  | some mask => path (notices mask) (fun _ => ())

private def ballot (left right : Option Nat) : F Bool Unit := .branch id (arm left) (arm right)

/-- The active arm can yield the same interaction tree while an edit to
    the other arm changes what the new handler can safely discard. -/
theorem chosen_path_insufficient :
    ¬ ∃ send : Tree Label Answer Unit → BitVec 9, ∀ p : F Bool Unit,
      Follows .withdraw schedule p → send (erase p true) = encode .withdraw 7 p := by
  rintro ⟨send,correct⟩
  let old := ballot (some 0) (some 0)
  let edited := ballot (some 0) (some 128)
  have before := correct old (by unfold Follows; decide +kernel)
  have after := correct edited (by unfold Follows; decide +kernel)
  have same : erase old true = erase edited true := rfl
  rw [same,after] at before
  have different : encode .withdraw 7 edited ≠ encode .withdraw 7 old := by decide +kernel
  exact different before

private def games : List (Option Nat × Option Nat) :=
  [(some 0,some 0),(some 0,some 128),(some 1,some 128),(some 18,some 128),
   (some 129,some 3),(some 16,some 4),(none,some 128),(some 0,none)]

private def number : Option Nat → String
  | none => "null"
  | some n => toString n

private def row (left right : Option Nat) : String := Id.run do
  let p := ballot left right
  let tests := List.ofFn fun i : Fin 9 =>
    quiet (SavedStack.plug (probeSlot .withdraw schedule i) (mark p))
  return "{\"arms\":[" ++ number left ++ "," ++ number right ++ "],\"receipt\":" ++
    toString (encode .withdraw 7 p).toNat ++ ",\"allows\":" ++ toString (BitVec.ofBoolListLE tests).toNat ++ "}"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem recorded : "[" ++ String.intercalate "," (games.map fun (l,r) => row l r) ++ "]\n" =
    include_str "../testdata/review-menus.json" := by decide +kernel

#koto_audit chosen_path_insufficient
#koto_audit recorded
end Menu

end Koto.Examples.BallotWithdrawal
