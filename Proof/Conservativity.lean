import Proof.BranchExecution

/-! Sequencing embeds into finite branching without changing composition,
    polling depth, or acceptance of coupled source and lifetime reports. -/

namespace Koto.Branch

theorem embed_injective {p q : Sequence.Program} : embed p = embed q ↔ p = q := by
  induction p generalizing q <;> cases q <;> simp_all [embed]

theorem embed_then (p q : Sequence.Program) :
    embed (p.then q) = (embed p).then (embed q) := by
  induction p <;> simp_all [embed, Sequence.Program.then, Program.then]

theorem depth_embed (p : Sequence.Program) : (embed p).depth = p.actions := by
  induction p <;> simp_all [embed, Program.depth, Sequence.Program.actions]

end Koto.Branch

namespace Koto.BranchExecution

def embedState (s : Execution.State) : State :=
  ⟨⟨Branch.embed s.source.program, s.source.state⟩, s.lifetime⟩

/-- The additional Boolean is unused on embedded sequencing actions. -/
def embedEvent : Execution.Event → Event
  | .host e => .host e
  | .poll a o => .poll a ⟨o, false⟩

theorem embedState_injective {s t : Execution.State} : embedState s = embedState t ↔ s = t := by
  rcases s with ⟨⟨p, state⟩, life⟩
  rcases t with ⟨⟨q, state'⟩, life'⟩
  simp [embedState, Branch.embed_injective]

theorem observations_embed (e : Execution.Event) :
    (embedEvent e).replies.map Branch.Reply.observation = e.observations := by
  cases e <;> rfl

theorem lifetimes_embed (e : Execution.Event) :
    (embedEvent e).lifetimes = e.lifetimes := by
  cases e with
  | host => rfl
  | poll a o => cases a <;> rfl

/-- The optional result preserves rejection as well as every accepted state. -/
theorem advance_embed (loans : Lifetime.Loans) (s : Execution.State) (e : Execution.Event) :
    advance loans (embedState s) (embedEvent e) = (Execution.advance loans s e).map embedState := by
  rcases s with ⟨⟨p, state⟩, life⟩
  cases e with
  | host e =>
    by_cases allowed : Execution.HostAllowed loans state e
    · cases found : Lifetime.advance loans life e <;>
        simp [advance, Execution.advance, embedState, embedEvent, allowed, found]
    · simp [advance, Execution.advance, embedState, embedEvent, allowed]
  | poll supplied o =>
    cases p with
    | pure => rfl
    | seq a rest =>
      by_cases same : supplied = a
      · by_cases ok : o.control = .ok
        · cases action : a.advance state <;> cases retired : Execution.retire loans a life <;>
            simp [advance, Execution.advance, embedState, embedEvent, Branch.embed,
              same, ok, action, retired]
        · simp [advance, Execution.advance, embedState, embedEvent, Branch.embed, same, ok]
      · simp [advance, Execution.advance, embedState, embedEvent, Branch.embed, same]

theorem execute_embed (loans : Lifetime.Loans) (s : Execution.State) (events : List Execution.Event) :
    execute loans (embedState s) (events.map embedEvent) =
      (Execution.execute loans s events).map embedState := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, execute, Execution.execute, advance_embed]
    cases Execution.advance loans s e <;> simp_all

theorem step_embed_iff {loans : Lifetime.Loans} {s next : Execution.State} {e : Execution.Event} :
    Step loans (embedState s) (embedEvent e) (embedState next) ↔ Execution.Step loans s e next := by
  rw [← advance_iff, advance_embed, ← Execution.advance_iff]
  cases Execution.advance loans s e <;> simp [embedState_injective]

theorem run_embed_iff {loans : Lifetime.Loans} {s last : Execution.State}
    {events : List Execution.Event} :
    Run loans (embedState s) (events.map embedEvent) (embedState last) ↔
      Execution.Run loans s events last := by
  rw [← execute_iff, execute_embed, ← Execution.execute_iff]
  cases Execution.execute loans s events <;> simp [embedState_injective]

/-- An embedded report cannot acquire a genuinely branching residual. -/
theorem run_embed_origin {loans : Lifetime.Loans} {s : Execution.State} {last : State}
    {events : List Execution.Event} (run : Run loans (embedState s) (events.map embedEvent) last) :
    ∃ original, Execution.Run loans s events original ∧ last = embedState original := by
  have accepted := execute_iff.mpr run
  rw [execute_embed] at accepted
  obtain ⟨original, found, same⟩ := Option.map_eq_some_iff.mp accepted
  exact ⟨original, Execution.execute_iff.mp found, same.symm⟩

end Koto.BranchExecution
