import Proof.BranchLaws

/-! Executable replay of finite control graphs, including exact positions. -/

namespace Koto.Branch

def machineAdvance (code : Code) (m : Machine) (reply : Reply) : Option Machine :=
  (code[m.position]?).bind fun instruction =>
    match instruction with
    | .ret _ => none
    | .action a next =>
      if reply.observation.control = .ok then
        (a.advance m.state).map fun after => ⟨next, after⟩
      else some m
    | .receive yes no =>
      if reply.observation.control = .ok then
        ((Sequence.Action.recv .bool).advance m.state).map fun after =>
          ⟨if reply.value then yes else no, after⟩
      else some m

theorem machineAdvance_iff {code : Code} {m next : Machine} {reply : Reply} :
    machineAdvance code m reply = some next ↔ MachineStep code m reply next := by
  constructor
  · intro accepted
    rcases m with ⟨pc, s⟩
    rcases reply with ⟨⟨progress, ctrl⟩, value⟩
    obtain ⟨instruction, fetch, step⟩ := Option.bind_eq_some_iff.mp accepted
    cases instruction with
    | ret v => contradiction
    | action a target =>
      by_cases ok : ctrl = .ok
      · subst ctrl
        simp only [↓reduceIte] at step
        obtain ⟨after, valid, rfl⟩ := Option.map_eq_some_iff.mp step
        exact .commit fetch (Sequence.Action.advance_iff.mp valid)
      · simp only [ok, ↓reduceIte, Option.some.injEq] at step
        cases step
        exact .wait fetch (by intro v h; cases h) ok
    | receive yes no =>
      by_cases ok : ctrl = .ok
      · subst ctrl
        simp only [↓reduceIte] at step
        obtain ⟨after, valid, rfl⟩ := Option.map_eq_some_iff.mp step
        exact .receive fetch (Sequence.Action.advance_iff.mp valid)
      · simp only [ok, ↓reduceIte, Option.some.injEq] at step
        cases step
        exact .wait fetch (by intro v h; cases h) ok
  · intro step
    cases step with
    | commit fetch valid => simp [machineAdvance, fetch, Sequence.Action.advance_iff.mpr valid]
    | receive fetch valid => simp [machineAdvance, fetch, Sequence.Action.advance_iff.mpr valid]
    | @wait pc instruction ctrl s progress value fetch active pending =>
      cases instruction with
      | ret v => exact False.elim (active v rfl)
      | action a target => simp [machineAdvance, fetch, pending]
      | receive yes no => simp [machineAdvance, fetch, pending]

def machineExecute (code : Code) : Machine → List Reply → Option Machine
  | m, [] => some m
  | m, reply :: rest => (machineAdvance code m reply).bind fun next => machineExecute code next rest

theorem machineExecute_iff {code : Code} {m last : Machine} {replies : List Reply} :
    machineExecute code m replies = some last ↔ MachineRun code m replies last := by
  induction replies generalizing m with
  | nil =>
    simp only [machineExecute, Option.some.injEq]
    constructor
    · intro h; subst last; exact .nil
    · intro h; cases h; rfl
  | cons reply rest ih =>
    constructor
    · simp only [machineExecute, Option.bind_eq_some_iff]
      rintro ⟨next, step, tail⟩
      exact .cons (machineAdvance_iff.mp step) (ih.mp tail)
    · intro h
      cases h with
      | cons step tail => simp [machineExecute, machineAdvance_iff.mpr step, ih.mpr tail]

end Koto.Branch
