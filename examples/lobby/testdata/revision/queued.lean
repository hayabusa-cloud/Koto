import Binding
import Advisory
import Proof.Audit

/-! Both imported roles come from the image certificates produced by
revision.sh. Its native run consumes the same images and reports. -/
namespace Koto.QueuedReferee
open Link Link.QueuedReplacement

private def binding (peers : List Nat) : Endpoint :=
  ⟨Binding.Koto.BranchCertificate.program, Binding.Koto.BranchCertificate.initial, peers⟩

private def advisory (peers : List Nat) : Endpoint :=
  ⟨Advisory.Koto.BranchCertificate.program, Advisory.Koto.BranchCertificate.initial, peers⟩

private def routes := [1,2,1,2]

private def known (left right : Option Bool) : Inbox := fun peer =>
  ((if peer = 1 then left else if peer = 2 then right else none).map Sequence.Value.bool).toList

private def splitVote : List Port := [.recv 1 (.bool true), .recv 2 (.bool false)]

private def collectVotes (left right : Option Bool) :=
  let queues := [[],(left.map Sequence.Value.bool).toList,(right.map Sequence.Value.bool).toList]
  Collection.collect queues (binding routes) (advisory routes) (fun _ => 0)

/-- The least sufficient reports are one published left no or one
published right yes. Every other report admits the same distinguishing vote. -/
theorem reports (left right : Option Bool) :
    distinguish (known left right) (binding routes) (advisory routes) =
      if left = some false ∨ right = some true then none else some splitVote := by
  rcases left with _ | (_ | _) <;> rcases right with _ | (_ | _) <;> decide

theorem can_install (left right : Option Bool) :
    Equivalent (known left right) (binding routes) (advisory routes) ↔
      left = some false ∨ right = some true := by
  rw [← indistinguishable_iff, reports]
  split <;> simp_all

/-- Start with no reports and ask about the separating vote. A left no or
a right yes suffices on its own. Each disclosure contains one new entry. -/
theorem collected (left right : Option Bool) :
    let run := collectVotes left right
    (run.accepted,run.disclosures,run.entries) =
      if left = some false then (true,[(1,1)],1)
      else if right = some true then (true,[(2,1)],1)
      else (false,[],0) := by
  rcases left with _ | (_ | _) <;> rcases right with _ | (_ | _) <;> decide

theorem deciding_entries (left right : Bool) :
    alternatives (known (some left) (some right)) splitVote =
      (if left then [] else [(1,1)]) ++ (if right then [(2,1)] else []) := by
  cases left <;> cases right <;> decide

/-- When both votes arrive from one peer, their order alone changes the
answer. The two snapshots have identical senders, lengths and tallies. -/
theorem ordered_votes :
    let inbox (a b : Bool) : Inbox := fun i => if i = 1 then [.bool a,.bool b] else []
    let old := binding [1,1,1,1]
    let new := advisory [1,1,1,1]
    distinguish (inbox false true) old new = none ∧
      distinguish (inbox true false) old new = some [.recv 1 (.bool true),.recv 1 (.bool false)] := by
  decide

theorem second_entry :
    let snapshot : Inbox := fun i => if i = 1 then [.bool true,.bool true] else []
    alternatives snapshot [.recv 1 (.bool true),.send 2 .unit,.recv 1 (.bool false)] =
      [(1,2)] := by decide

#koto_audit reports
#koto_audit can_install
#koto_audit collected
#koto_audit deciding_entries
#koto_audit ordered_votes
#koto_audit second_entry

private def record (left right : Option Bool) : Lean.Json :=
  let witness := (distinguish (known left right) (binding routes) (advisory routes)).map
    (List.map fun p => match p with
      | .recv i (.bool b) => Lean.Json.mkObj [("peer", Lean.toJson i),("vote", Lean.toJson b)]
      | _ => Lean.toJson (reprStr p))
  let disclosures := (collectVotes left right).disclosures.map fun (i,n) =>
    Lean.Json.mkObj [("peer", Lean.toJson i),("entries", Lean.toJson n)]
  Lean.Json.mkObj [("left", Lean.toJson left),("right", Lean.toJson right),
    ("witness", Lean.toJson witness),("disclosures", Lean.toJson disclosures)]

def run (args : List String) : IO UInt32 := do
  let [old,new,out] := args | throw <| IO.userError "supply the original image, revised image and output file"
  for (read, path) in [(Binding.main,old),(Advisory.main,new)] do
    let status ← read [path]
    if status ≠ 0 then return status
  let options : List (Option Bool) := [none,some false,some true]
  let rows := options.flatMap fun l => options.map (record l)
  IO.FS.writeFile out ((Lean.toJson rows).compress ++ "\n")
  return 0
end Koto.QueuedReferee

def main := Koto.QueuedReferee.run
