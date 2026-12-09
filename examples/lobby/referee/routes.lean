import Proof.Audit

/-! A lobby ballot can end with a movement review or a score review. Both
    routes share their first six questions. A replacement may select its
    discard test after the ballot has been handed over. -/
namespace Koto.Examples.RouteBallot
open OpenHandler OpenHandler.Discard OpenHandler.MixedSchedule

inductive Question where | withdraw | review | movement | score
  deriving DecidableEq

def Answer : Question → Type
  | .withdraw => Empty
  | .review => Bool
  | .movement => Nat
  | .score => Unit

private def route (score : Bool) : List (Sigma Answer) :=
  List.replicate 6 ⟨.review,false⟩ ++ [if score then ⟨.score,()⟩ else ⟨.movement,(0 : Nat)⟩]

/-- The first eight bits select withdrawal in a gap. The ninth admits a
    normal return. Each selected alternative is a separate branch. -/
private def alternatives (score : Bool) (mask : Nat) : List (List Question) :=
  let r := (route score).map Sigma.fst
  ((List.range 9).filter mask.testBit).map fun i =>
    if i = 8 then r else r.take i ++ .withdraw :: r.drop i

private abbrev Ballot := Frames Question Answer Nat Unit

private def choose (i : Nat) : List (List Question) → Ballot
  | [] => .act (fun _ => .close) (.ret fun _ => ())
  | [w] => path w (fun _ => ())
  | w::v::ws => .branch (· == i) (path w (fun _ => ())) (choose (i+1) (v::ws))

def ballot (movement score : Nat) : Ballot :=
  choose 0 (alternatives false movement ++ alternatives true score)

private theorem supported (p : Ballot) : Supported .withdraw p := by
  intro w hw b hb different
  cases b with
  | withdraw => exact (different rfl).elim
  | review => exact ⟨false⟩
  | movement => exact ⟨(0 : Nat)⟩
  | score => exact ⟨()⟩

/-- Both menus withdraw at the same prefixes and offer the same two routes.
    Requiring one review before the movement suffix distinguishes them. -/
private def observed (p : Ballot) (client : TestStack Answer Unit Unit) :=
  quiet (SavedStack.plug client (mark p))

private def throughReview (score : Bool) : TestStack Answer Unit Unit :=
  testThrough .withdraw ((route score).take 1) ((route score).drop 1)

theorem different :
    ¬Clients (ballot 1 2) (ballot 2 1) ∧
    observed (ballot 1 2) (throughReview false) = true ∧
    observed (ballot 2 1) (throughReview false) = false := by
  constructor
  · rw [← compareRoutes_correct .withdraw Empty.elim (supported _) (supported _)]
    decide +kernel
  · decide +kernel

/-- The added earlier withdrawal on the movement route changes its path set.
    No finite typed installation can detect it by ordinary discard. -/
theorem absorbed :
    words (ballot 2 1) ≠ words (ballot 3 1) ∧ Clients (ballot 2 1) (ballot 3 1) := by
  constructor
  · decide +kernel
  · rw [← compareRoutes_correct .withdraw Empty.elim (supported _) (supported _)]
    decide +kernel

private def clients : List (TestStack Answer Unit Unit) :=
  let m := route false
  let s := route true
  [.done] ++ ((List.range 7).map fun i => testPrefix .withdraw (m.take i)) ++
    [testPrefix .withdraw m, testPrefix .withdraw s, probeReplies m, probeReplies s] ++
    ([m,s].flatMap fun r => (List.range 8).map fun i => testThrough .withdraw (r.take i) (r.drop i))

private def games : List (Nat × Nat) :=
  [(1,2),(2,1),(3,1),(257,128),(128,256),(0,0),(0,68),(511,511)]

private def row (m s : Nat) : String :=
  let p := ballot m s
  let answers := clients.map fun c => observed p c
  "{\"arms\":[" ++ toString m ++ "," ++ toString s ++ "],\"allows\":" ++
    toString (BitVec.ofBoolListLE answers).toNat ++ "}"

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem recorded : "[" ++ String.intercalate "," (games.map fun (m,s) => row m s) ++ "]\n" =
    include_str "../testdata/route-ballots.json" := by decide +kernel

#koto_audit different
#koto_audit absorbed
#koto_audit recorded
end Koto.Examples.RouteBallot
