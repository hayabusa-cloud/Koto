import Proof.Audit

/-! A table retains its original vote. The replacement tests a proposed
    description for ordinary discard when a player can leave or time out. -/
namespace Koto.Examples.MixedBallot
open OpenHandler OpenHandler.Discard OpenHandler.MixedReplies

inductive Event where | leave | timeout | review
  deriving DecidableEq
open Event

def ReplyTo : Event → Type
  | .review => Bool
  | _ => Empty

def reply : (a : Event) → Option (ReplyTo a)
  | .review => some false
  | _ => none

private abbrev Ballot := Frames Event ReplyTo Nat Unit

private def choose (i : Nat) : List (List Event) → Ballot
  | [] => .act (fun _ => .close) (.ret fun _ => ())
  | [w] => path w (fun _ => ())
  | w::v::ws => .branch (· == i) (path w (fun _ => ())) (choose (i+1) (v::ws))

private theorem classified (w : List Event) : Classified reply w := by
  intro a ha absent value
  cases a with
  | review => contradiction
  | leave | timeout => exact Empty.elim value

private theorem supported (p : Ballot) : Supported reply p := fun w _ => classified w

private def old := [[leave,timeout,review],[review,timeout,leave]]
private def revised := old ++ [[review,leave,timeout]]

private def view (omitEvent : Event) (ws : List (List Event)) := (ws.map (List.filter (· != omitEvent))).eraseDups
private def reviewThenLeave : PathTest ReplyTo := .answer review false (.first (some leave))

/-- Every pair of event kinds and the set of possible first requests agree.
    Answering a review and then testing for leave distinguishes the ballots. -/
theorem pairwise_views :
    [leave,timeout,review].all (fun a => view a old == view a revised) = true ∧
    (old.map List.head?).eraseDups = (revised.map List.head?).eraseDups ∧
    quiet (SavedStack.plug reviewThenLeave.stack (mark (choose 0 old))) = true ∧
    quiet (SavedStack.plug reviewThenLeave.stack (mark (choose 0 revised))) = false := by decide +kernel

/-- The comparer finds that same withdrawal under the answered review. -/
theorem explains :
    (match MixedReplies.compare reply (choose 0 old) (choose 0 revised) with
     | some (.path (.answer .review _ (.first (some .leave)))) => true | _ => false) = true := by decide +kernel

/-- Inserting a review between leave and timeout on a new arm is admissible
    for discard under every typed installation. -/
theorem absorbed : Clients (choose 0 old) (choose 0 (old ++ [[leave,review,timeout]])) := by
  rw [← compare_none reply (supported _) (supported _),← Option.isNone_iff_eq_none]
  decide +kernel

private def event (i : Fin 3) : Event := [leave,timeout,review][i]
private def offered (bits : Nat) (i : Fin 3) := bits.testBit i.val
private def target := [leave,timeout,review]
private def base (l r : Nat) : Ballot := choose 0 (Publication.available event (offered l) (offered r))
private def added (p : Ballot) : Ballot := .branch (· == 0) p (path target (fun _ => ()))

private theorem choose_paths (i : Nat) : (ws : List (List Event)) →
    words (choose i ws) = ws ∧ quiet (choose i ws) = !ws.isEmpty
  | [] => by simp [choose,words,quiet]
  | [w] => by simp [choose,word_path,quiet_path]
  | w::v::ws => by
    obtain ⟨paths,ok⟩ := choose_paths (i+1) (v::ws)
    simp [choose,words,quiet,word_path,quiet_path,paths,ok]

/-- The two byte-sized reports lower the universal compatibility check to
    one bitwise union and equality on their three significant bits. -/
theorem direct (l r : Fin 8) : Clients (base l r) (added (base l r)) ↔ (l.val ||| r.val) = 7 := by
  obtain ⟨paths,ok⟩ := choose_paths 0 (Publication.available event (offered l) (offered r))
  have quietBase : quiet (base l r) = true := ok
  have empty : ∀ a ∈ [leave,timeout], ReplyTo a → False := by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> exact Empty.elim
  have inj : Function.Injective event := by
    show ∀ i j : Fin 3, event i = event j → i = j
    decide +kernel
  rw [added,add_path_iff reply _ _ _ _ quietBase (classified _)]
  change Covers reply (words (choose 0 _)) target ↔ _
  rw [paths]
  change Covers reply (Publication.available event (offered l) (offered r)) ([leave,timeout] ++ [review]) ↔ _
  rw [Publication.all_offered reply [leave,timeout] review empty (classified _) event inj (by decide +kernel)]
  exact (by decide +kernel : ∀ i j : Fin 8,
    (∀ a : Fin 3, offered i a = true ∨ offered j a = true) ↔ (i.val ||| j.val) = 7) l r

private def outcome (p : Ballot) (s : TestStack ReplyTo Unit Unit) := quiet (SavedStack.plug s (mark p))
-- The worker chooses among identity and the three tests for the proposed word.
private def installed : List (TestStack ReplyTo Unit Unit) := .done :: (requirements reply target).map PathTest.stack
private def decisions (p : Ballot) := (BitVec.ofBoolListLE (installed.map (outcome p))).toNat

/-- Check all 64 independent choices against the actual source comparer and
    all four saved stacks, including the common empty return. -/
private def row (l r : Nat) : String :=
  let p := base l r
  let q := added p
  let same := (MixedReplies.compare reply p q).isNone
  let tags := (words p).map fun w => match w with
    | [] => "0" | [.leave] => "1" | [.timeout] => "2" | [.review] => "4" | _ => "invalid"
  "{\"left\":" ++ toString l ++ ",\"right\":" ++ toString r ++ ",\"compatible\":" ++ toString same ++
    ",\"original\":" ++ toString (decisions p) ++ ",\"proposed\":" ++ toString (decisions q) ++
    ",\"arms\":[" ++ String.intercalate "," tags ++ "]}"

private def rows := (List.range 8).flatMap fun l => (List.range 8).map (row l)
-- Replay the generated data against all 64 source pairs during acceptance.
#eval show IO Unit from do
  unless "[" ++ String.intercalate "," rows ++ "]\n" == include_str "../testdata/mixed-ballots.json" do
    throw (IO.userError "mixed ballot fixture disagrees with the installed handlers")

#koto_audit pairwise_views
#koto_audit explains
#koto_audit absorbed
#koto_audit direct
end Koto.Examples.MixedBallot
