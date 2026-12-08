import Proof.Preservation

/-! Finite Boolean receive decisions and independently checked control graphs.
    Surface.lean supplies the source connection; physical host correspondence
    remains a premise. -/

namespace Koto.Branch

open Sequence (Action Value State Result Observation Control)

inductive Program where
  | pure (value : Value)
  | seq (action : Action) (rest : Program)
  | receive (yes no : Program)
  deriving DecidableEq, Repr

inductive Typed : Program → State → Result → Prop where
  | pure : Typed (.pure v) s ⟨v.type, s⟩
  | seq : Action.Valid a s mid → Typed p mid out → Typed (.seq a p) s out
  | receive : Action.Valid (.recv .bool) s mid →
      Typed yes mid out → Typed no mid out → Typed (.receive yes no) s out

def infer : Program → State → Option Result
  | .pure v, s => some ⟨v.type, s⟩
  | .seq a p, s => (a.advance s).bind (infer p)
  | .receive yes no, s =>
    ((Action.recv .bool).advance s).bind fun mid =>
      (infer yes mid).bind fun left =>
        (infer no mid).bind fun right =>
          if left = right then some left else none

def check (p : Program) (s : State) : Option Result :=
  if s.owned.Nodup then infer p s else none

theorem infer_sound {p : Program} {s : State} {out : Result}
    (h : infer p s = some out) : Typed p s out := by
  induction p generalizing s with
  | pure v =>
    cases Option.some.inj h
    exact .pure
  | seq a p ih =>
    obtain ⟨mid, action, tail⟩ := Option.bind_eq_some_iff.mp h
    exact .seq (Sequence.Action.advance_iff.mp action) (ih tail)
  | receive yes no iy ino =>
    simp only [infer, Option.bind_eq_some_iff] at h
    obtain ⟨mid, action, left, hl, right, hr, accepted⟩ := h
    split at accepted
    next same =>
      cases Option.some.inj accepted
      subst right
      exact .receive (Sequence.Action.advance_iff.mp action) (iy hl) (ino hr)
    next => contradiction

theorem infer_complete {p : Program} {s : State} {out : Result}
    (h : Typed p s out) : infer p s = some out := by
  induction h with
  | pure => rfl
  | seq action _ ih => simp [infer, Sequence.Action.advance_iff.mpr action, ih]
  | receive action _ _ iy ino =>
    simp [infer, Sequence.Action.advance_iff.mpr action, iy, ino]

theorem check_iff {p : Program} {s : State} {out : Result} :
    check p s = some out ↔ s.WF ∧ Typed p s out := by
  unfold check
  split
  next wf => exact ⟨fun h => ⟨wf, infer_sound h⟩, fun h => infer_complete h.2⟩
  next no =>
    constructor
    · intro h; contradiction
    · intro h; exact False.elim (no h.1)

def embed : Sequence.Program → Program
  | .pure v => .pure v
  | .seq a p => .seq a (embed p)

theorem infer_embed (p : Sequence.Program) (s : State) :
    infer (embed p) s = Sequence.infer p s := by
  induction p generalizing s with
  | pure => rfl
  | seq a p ih =>
    simp only [embed, infer, Sequence.infer]
    rw [show infer (embed p) = Sequence.infer p from funext ih]

theorem check_embed (p : Sequence.Program) (s : State) :
    check (embed p) s = Sequence.check p s := by
  simp [check, Sequence.check, infer_embed]

structure Config where
  program : Program
  state : State
  deriving DecidableEq, Repr

/-- The value of a receive is meaningful only on its successful commitment. -/
structure Reply where
  observation : Observation
  value : Bool
  deriving DecidableEq, Repr

inductive Step : Config → Reply → Config → Prop where
  | commit (valid : a.Valid s next) :
      Step ⟨.seq a p, s⟩ ⟨⟨progress, .ok⟩, value⟩ ⟨p, next⟩
  | receive (valid : (Action.recv .bool).Valid s next) :
      Step ⟨.receive yes no, s⟩ ⟨⟨progress, .ok⟩, value⟩
        ⟨if value then yes else no, next⟩
  | wait (active : ∀ v, p ≠ .pure v) (pending : ctrl ≠ .ok) :
      Step ⟨p, s⟩ ⟨⟨progress, ctrl⟩, value⟩ ⟨p, s⟩

theorem Step.preserves {c next : Config} {reply : Reply} {out : Result}
    (step : Step c reply next) (wf : c.state.WF)
    (typed : Typed c.program c.state out) : next.state.WF ∧ Typed next.program next.state out := by
  cases step with
  | commit valid =>
    cases typed with
    | seq planned tail =>
      cases planned.deterministic valid
      exact ⟨valid.preserves_wf wf, tail⟩
  | @receive s next yes no progress value valid =>
    cases typed with
    | receive planned left right =>
      cases planned.deterministic valid
      exact ⟨valid.preserves_wf wf, by cases value <;> assumption⟩
  | wait => exact ⟨wf, typed⟩

theorem Step.noncommitting {c next : Config} {reply : Reply}
    (step : Step c reply next) (pending : reply.observation.control ≠ .ok) : next = c := by
  cases step with
  | commit => exact False.elim (pending rfl)
  | receive => exact False.elim (pending rfl)
  | wait => rfl

inductive Run : Config → List Reply → Config → Prop where
  | nil : Run c [] c
  | cons : Step c reply next → Run next replies last → Run c (reply :: replies) last

inductive Instruction where
  | ret (value : Value)
  | action (action : Action) (next : Nat)
  | receive (yes no : Nat)
  deriving DecidableEq, Repr

abbrev Code := List Instruction

/-- A graph may share tails, but each represented source path is finite. -/
inductive Represents (code : Code) : Nat → Program → Prop where
  | pure : code[pc]? = some (.ret v) → Represents code pc (.pure v)
  | seq : code[pc]? = some (.action a next) → Represents code next p →
      Represents code pc (.seq a p)
  | receive : code[pc]? = some (.receive yes no) →
      Represents code yes left → Represents code no right →
      Represents code pc (.receive left right)

def matchCode (code : Code) (pc : Nat) : Program → Bool
  | .pure v => code[pc]? == some (.ret v)
  | .seq a p => match code[pc]? with
    | some (.action actual next) => actual == a && matchCode code next p
    | _ => false
  | .receive yes no => match code[pc]? with
    | some (.receive left right) => matchCode code left yes && matchCode code right no
    | _ => false

theorem matchCode_sound {code : Code} {pc : Nat} {p : Program}
    (h : matchCode code pc p = true) : Represents code pc p := by
  induction p generalizing pc with
  | pure v => exact .pure (by simpa [matchCode] using h)
  | seq a p ih =>
    simp only [matchCode] at h
    split at h <;> try contradiction
    rename_i actual next fetch
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, tail⟩
    exact .seq fetch (ih tail)
  | receive yes no iy ino =>
    simp only [matchCode] at h
    split at h <;> try contradiction
    rename_i left right fetch
    have both : matchCode code left yes = true ∧ matchCode code right no = true := by
      simpa only [Bool.and_eq_true] using h
    exact .receive fetch (iy both.1) (ino both.2)

theorem matchCode_complete {code : Code} {pc : Nat} {p : Program}
    (h : Represents code pc p) : matchCode code pc p = true := by
  induction h with
  | pure fetch => simp [matchCode, fetch]
  | seq fetch _ ih => simp [matchCode, fetch, ih]
  | receive fetch _ _ iy ino => simp [matchCode, fetch, iy, ino]

theorem matchCode_iff {code : Code} {pc : Nat} {p : Program} :
    matchCode code pc p = true ↔ Represents code pc p := ⟨matchCode_sound, matchCode_complete⟩

structure Machine where
  position : Nat
  state : State
  deriving DecidableEq, Repr

inductive MachineStep (code : Code) : Machine → Reply → Machine → Prop where
  | commit (fetch : code[pc]? = some (.action a next)) (valid : a.Valid s after) :
      MachineStep code ⟨pc, s⟩ ⟨⟨progress, .ok⟩, value⟩ ⟨next, after⟩
  | receive (fetch : code[pc]? = some (.receive yes no))
      (valid : (Action.recv .bool).Valid s after) :
      MachineStep code ⟨pc, s⟩ ⟨⟨progress, .ok⟩, value⟩
        ⟨if value then yes else no, after⟩
  | wait (fetch : code[pc]? = some instruction)
      (active : ∀ v, instruction ≠ .ret v) (pending : ctrl ≠ .ok) :
      MachineStep code ⟨pc, s⟩ ⟨⟨progress, ctrl⟩, value⟩ ⟨pc, s⟩

theorem MachineStep.source_step {code : Code} {m next : Machine} {reply : Reply} {p : Program}
    (step : MachineStep code m reply next) (rep : Represents code m.position p) :
    ∃ p', Step ⟨p, m.state⟩ reply ⟨p', next.state⟩ ∧ Represents code next.position p' := by
  cases step with
  | commit fetch valid =>
    cases rep with
    | pure found => simp_all
    | seq found tail =>
      have same := Option.some.inj (fetch.symm.trans found)
      cases same
      exact ⟨_, .commit valid, tail⟩
    | receive found => simp_all
  | @receive pc s after progress value yes no fetch valid =>
    cases rep with
    | pure found => simp_all
    | seq found => simp_all
    | receive found left right =>
      have same := Option.some.inj (fetch.symm.trans found)
      cases same
      exact ⟨_, .receive valid, by cases value <;> assumption⟩
  | wait fetch active pending =>
    refine ⟨p, .wait ?_ pending, rep⟩
    intro v same
    subst p
    cases rep with
    | pure found => exact active v (Option.some.inj (fetch.symm.trans found))

inductive MachineRun (code : Code) : Machine → List Reply → Machine → Prop where
  | nil : MachineRun code m [] m
  | cons : MachineStep code m reply next → MachineRun code next replies last →
      MachineRun code m (reply :: replies) last

theorem MachineRun.source_run {code : Code} {m last : Machine} {replies : List Reply}
    (run : MachineRun code m replies last) {p : Program}
    (rep : Represents code m.position p) :
    ∃ rest, Run ⟨p, m.state⟩ replies ⟨rest, last.state⟩ ∧ Represents code last.position rest := by
  induction run generalizing p with
  | nil => exact ⟨p, .nil, rep⟩
  | cons step _ ih =>
    obtain ⟨middle, source, represented⟩ := step.source_step rep
    obtain ⟨rest, suffix, represented'⟩ := ih represented
    exact ⟨rest, .cons source suffix, represented'⟩

theorem MachineRun.return_run {code : Code} {m last : Machine} {replies : List Reply}
    (run : MachineRun code m replies last) {p : Program} {v : Value}
    (rep : Represents code m.position p) (returned : code[last.position]? = some (.ret v)) :
    Run ⟨p, m.state⟩ replies ⟨.pure v, last.state⟩ := by
  obtain ⟨rest, source, represented⟩ := run.source_run rep
  cases represented with
  | pure found =>
    have same := Option.some.inj (returned.symm.trans found)
    cases same
    exact source
  | seq found => simp_all
  | receive found => simp_all

theorem MachineRun.preserves {code : Code} {m last : Machine} {replies : List Reply}
    (run : MachineRun code m replies last) {p : Program} {out : Result}
    (rep : Represents code m.position p) (wf : m.state.WF) (typed : Typed p m.state out) :
    last.state.WF ∧ ∃ rest, Represents code last.position rest ∧ Typed rest last.state out := by
  induction run generalizing p with
  | nil => exact ⟨wf, p, rep, typed⟩
  | cons step _ ih =>
    obtain ⟨rest, source, correspondence⟩ := step.source_step rep
    obtain ⟨wf', typed'⟩ := source.preserves wf typed
    exact ih correspondence wf' typed'

theorem checked_machine_preserves {code : Code} {p : Program} {s : State} {out : Result}
    {replies : List Reply} {last : Machine}
    (accepted : check p s = some out) (represented : matchCode code 0 p = true)
    (run : MachineRun code ⟨0, s⟩ replies last) :
    last.state.WF ∧ ∃ rest, Represents code last.position rest ∧ Typed rest last.state out :=
  run.preserves (matchCode_sound represented) (check_iff.mp accepted).1 (check_iff.mp accepted).2

theorem checked_return {code : Code} {p : Program} {s : State} {out : Result}
    {replies : List Reply} {last : Machine} {v : Value}
    (accepted : check p s = some out) (represented : matchCode code 0 p = true)
    (run : MachineRun code ⟨0, s⟩ replies last)
    (returned : code[last.position]? = some (.ret v)) :
    v.type = out.type ∧ last.state = out.state := by
  obtain ⟨_, rest, rep, typed⟩ := checked_machine_preserves accepted represented run
  cases rep with
  | pure found =>
    have same := Option.some.inj (returned.symm.trans found)
    cases same
    cases typed
    exact ⟨rfl, rfl⟩
  | seq found => simp_all
  | receive found => simp_all

namespace Examples

def source : Program := .receive (.pure (.bool true)) (.pure (.bool false))
def initial : State := ⟨[], some (.recv .bool .end)⟩
def expected : Result := ⟨.bool, ⟨[], some .end⟩⟩
def code : Code := [.receive 1 2, .ret (.bool true), .ret (.bool false)]

theorem receive_checked : check source initial = some expected := by decide
theorem graph_checked : matchCode code 0 source = true := by decide
theorem swapped_branches_rejected :
    matchCode [.receive 2 1, .ret (.bool true), .ret (.bool false)] 0 source = false := by decide
theorem mismatched_residual_rejected :
    check (.receive (.seq .close (.pure .unit)) (.pure .unit)) initial = none := by decide

theorem received_value_selected (value : Bool) :
    Step ⟨source, initial⟩ ⟨⟨1, .ok⟩, value⟩ ⟨.pure (.bool value), expected.state⟩ := by
  cases value <;> exact .receive .recv

end Examples
end Koto.Branch
