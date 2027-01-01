import Proof.Audit

/-! A worker and the custodian can record different placeholder bits while
    waiting for a vote. The reader checks the fields of each poll separately.
    Here we compare the resulting packets and events. -/
namespace Koto.Pending
open BranchExecution (Event advance execute)
open Cutover (Packet deliver Run)

def reply (r : Branch.Reply) : Branch.Reply :=
  if r.observation.control = .ok then r else { r with value := false }

def event : Event → Event
  | .poll a r => .poll a (reply r)
  | .host e => .host e

def packet : Packet → Packet
  | .poll t a r => .poll t a (reply r)
  | .host e => .host e
  | .take => .take

variable (l : Lifetime.Loans)

theorem advance_map (s : BranchExecution.State) (e : Event) :
    advance l s (event e) = advance l s e := by
  cases e with
  | host => rfl
  | poll a r =>
    by_cases h : r.observation.control = .ok
    · simp [event,reply,h]
    · cases hp : s.source.program <;> simp [event,reply,h,advance,hp]

/-- Replacing placeholders preserves both rejection and the final
    endpoint and loan ledger of a successful replay. -/
theorem execute_map (s : BranchExecution.State) (es : List Event) :
    execute l s (es.map event) = execute l s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,execute,advance_map,ih]

theorem deliver_map (s : Cutover.State) (p : Packet) :
    deliver l s (packet p) =
      (deliver l s p).map (fun (s,o) => (s, o.map event)) := by
  cases p with
  | take => rfl
  | host e =>
    cases h : advance l s.endpoint (.host e) <;> simp [packet,deliver,h,event]
  | poll t a r =>
    have h := advance_map l s.endpoint (.poll a r)
    simp only [event] at h
    simp only [packet,deliver,h]
    split
    · rfl
    split
    · split <;> rfl
    · rfl

/-- Every run with placeholders erased comes from a run of the original
    packets with the same final state, including its worker ticket.
    The emitted events agree after erasing just those placeholders. -/
theorem run_iff (s t : Cutover.State) (ps : List Packet) (ys : List Event) :
    Run l s (ps.map packet) ys t ↔ ∃ xs, Run l s ps xs t ∧ xs.map event = ys := by
  constructor
  · induction ps generalizing s ys with
    | nil =>
      intro h
      cases h
      exact ⟨[], .nil, rfl⟩
    | cons p ps ih =>
      intro h
      rw [List.map_cons] at h
      cases h with
      | cons one rest =>
        rw [deliver_map] at one
        obtain ⟨⟨mid,out⟩,step,eq⟩ := Option.map_eq_some_iff.mp one
        dsimp at eq
        cases eq
        obtain ⟨tail,run,rfl⟩ := ih _ _ rest
        exact ⟨_, .cons step run, by cases out <;> simp⟩
  · rintro ⟨xs,run,rfl⟩
    induction run with
    | nil => exact .nil
    | @cons s p mid out ps es t one rest ih =>
      have step := deliver_map l s p
      rw [one] at step
      cases out <;> exact .cons step ih

#koto_audit Koto.Pending.execute_map
#koto_audit Koto.Pending.run_iff
end Koto.Pending
