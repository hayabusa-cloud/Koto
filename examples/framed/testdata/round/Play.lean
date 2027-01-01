import Segments
import Emitted

/-! The server and the player share a history. Each role uses its own
    kernel state, clock and owner across the decision to play again. -/
namespace Round
open Koto Koto.Role Koto.Link.Buffered
open BranchExecution (Event)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem server_file :
    Member0.witness = (include_str "../../../execution/round.koto").toUTF8 := by rfl

theorem player_file :
    Member1.witness = (include_str "player.koto").toUTF8 := by rfl

/-- Read the bytes of both original roles directly. Neither the generated
    table nor the host recording supplies any information to the reader. -/
theorem decoded (i : Fin files.size) :
    Text.read files[i].witness = some (files[i].resources,(logs i).member.spec) := by
  have all : ∀ j : Fin 2,
      Text.read files[j].witness = some (files[j].resources,(logs j).member.spec) :=
    by decide +kernel
  exact all i

theorem from_source (i : Fin files.size) (qs : List Poll) :
    ∃ ops next dst,
      (Text.read files[i].witness).bind (fun (_,p) => run (source p) (.again p.start) qs) =
        some (ops,next) ∧
      run (target (logs i).member.code) 0 qs = some (ops,dst) ∧
      fits (logs i).member.code (logs i).member.entries dst next = true ∧
      ops.length = qs.length :=
  Text.implements (decoded i) (logs i).checked qs

/-- Read the server file, derive the turn plan and compare it to the
    switch printed in the Go file, including retries and back edges. -/
theorem compiled :
    ∃ arms, render arms = some actual ∧ ∀ qs : List Poll, ∃ ops next dst,
      (Text.read (include_str "../../../execution/round.koto").toUTF8).bind
        (fun (_,p) => run (source p) (.again p.start) qs) = some (ops,next) ∧
      run (Switch.poll arms) 0 qs = some (ops,dst) ∧
      fits Member0.code Member0.entries dst next = true ∧ ops.length = qs.length := by
  refine ⟨_,emitted,fun qs => ?_⟩
  rw [← server_file]
  exact Switch.implements (decoded 0) Member0.checked qs

#print axioms Round.from_source
#print axioms Round.compiled

/-- All recorded values, including pending and committed releases,
    refer to the same roles used by the queue calculation. -/
theorem play {V W : Type} {P : Kernel.Program V} {codec : Kernel.Codec V}
    (agree : codec.agrees P) (I : Kernel.Interface V) (d : Kernel.Row)
    (gate : Fin files.size → Kernel.Gate V W) (clock : Fin files.size → Kernel.Clock W) :
    ∃ w q, FIFO.Trace (fun _ => width) (fun i => (logs i).member)
      empty (fun _ => 0) w ∧ drain (fun _ => width) empty w = some q ∧
      (∀ a b : Fin files.size, q (a,b) = pending (a,b)) ∧
      ∀ i : Fin files.size, let s := logs i
        localWord i w = s.bits.map Cut.Bit.port ∧
        Recursive.Executes s.member.spec s.member.entries s.loans s.events s.host ∧
        Segments.Play s.member.spec s.slots I d P codec (gate i) (clock i) s.loans
          (.again s.member.spec.start) (Execution.initial s.member.spec) s.events s.host ∧
        Installed.dispatch (EndpointTarget.table s.member.code) 0 (s.events.flatMap Event.replies) =
          some (s.pc,(s.events.flatMap Event.replies).length) := by
  obtain ⟨w,q,trace,wire,reached,queued⟩ := joint
  refine ⟨w,q,trace,wire,queued,?_⟩
  intro i
  let s := logs i
  obtain ⟨entry,safe⟩ := Execution.start (loans := s.loans) s.checked s.schema
  exact ⟨(reached i).1,
    (Recursive.exact_iff s.checked s.schema).mpr ⟨⟨_,s.driver⟩,s.owner⟩,
    Segments.reconstruct s.checked entry safe agree s.driver s.owner,Installed.erase_guards s.driver⟩

#print axioms Round.play
end Round
