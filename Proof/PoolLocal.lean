import Proof.RolePool
import Lean.Data.Json

/-! Compile a checked admission policy to one instruction per wire bit.
    The host keeps its queues and role machines when it installs the plan. -/
namespace Koto.Role.Pool.Local
open Link Link.Buffered
open FIFO (Member Slot)

structure Instruction where
  route : Nat
  send : Bool
  withhold : List Nat
  deriving Lean.ToJson

structure Program where
  phase : Nat
  paused : Bool
  steps : List Instruction
  deriving Lean.ToJson

structure Plan where
  slots : Nat
  threshold : Nat
  remaining : Option Nat
  depth : List Nat
  roles : List Program
  deriving Lean.ToJson

variable {n : Nat} {team : Fin n → Member} {routes : List Route}

def depths (bad : List (Key n)) (i : Fin n) (j : Nat) : List Nat :=
  bad.filterMap fun (a,b,d) => if a = i ∧ b = j then some d else none

theorem mem_depths (bad : List (Key n)) (i : Fin n) (j d : Nat) :
    d ∈ depths bad i j ↔ (i,j,d) ∈ bad := by
  rw [depths, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b,c⟩,h,e⟩
    simp at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact h
  · exact fun h => ⟨(i,j,d),h,by simp⟩

def compile (team : Fin n → Member) (routes : List Route) (slots : Nat) (pause : List (Fin n))
    (root : Row n) (threshold : Nat) (bad : List (Key n)) : Plan :=
  ⟨slots, threshold, root.remaining, root.cut.depth.map Prod.snd, List.ofFn fun i =>
    ⟨phase root.cut i, decide (i ∈ pause), (team i).slots.zipIdx.map fun (op,j) =>
      ⟨routes.idxOf (lane i op), op.1, depths bad i j⟩⟩⟩

def Plan.initial (plan : Plan) (routes : List Route) : Cut :=
  ⟨plan.roles.map Program.phase, routes.zip plan.depth⟩

def Instruction.allows (op : Instruction) (threshold depth : Nat) : Bool :=
  decide (min threshold depth ∉ op.withhold)

theorem erase_test (r : Nat) (send : Bool) (t d : Nat) :
    Instruction.allows ⟨r,send,[]⟩ t d = true := by
  simp [Instruction.allows]

/-- Routing and admission are independent of how the worker accounts for slots. -/
def Plan.dispatch {α : Type} (plan : Plan) (routes : List Route) (s : Cut) (i : Fin n)
    (perform : Nat → Slot → Option α) : Option α := do
  let role ← plan.roles[i.val]?
  if role.paused then none else
  let op ← role.steps[phase s i]?
  let r ← routes[op.route]?
  if op.allows plan.threshold (load s.depth r) then
    let peer := if op.send then r.2 else r.1
    perform role.steps.length (op.send,peer)
  else none

theorem dispatch_eq {α : Type} (layout : Layout team routes) (slots : Nat) (pause : List (Fin n))
    (root : Row n) (t : Nat) (bad : List (Key n)) (s : Cut) (i : Fin n)
    (perform : Nat → Slot → Option α) :
    (compile team routes slots pause root t bad).dispatch routes s i perform =
      if permit bad i (phase s i) (limit (queued team) t s i) then
        if i ∈ pause then none else
        (team i).slots[phase s i]?.bind (perform (team i).slots.length)
      else none := by
  by_cases paused : i ∈ pause
  · simp [Plan.dispatch, compile, i.isLt, paused]
  cases e : (team i).slots[phase s i]? with
  | none => simp [Plan.dispatch, compile, i.isLt, paused, e]
  | some op =>
    have h := List.idxOf_lt_length_iff.mpr (layout.2 i op (List.mem_of_getElem? e))
    simp [Plan.dispatch, compile, i.isLt, paused, limit, queued, permit, e,
      List.getElem?_eq_getElem h, List.getElem_idxOf h, Instruction.allows, mem_depths]
    rcases op with ⟨dir,peer⟩
    cases dir <;> simp [lane]

def Plan.run (plan : Plan) (routes : List Route) : Delta n :=
  fun s i => plan.dispatch routes s i (commitBit s i plan.slots)

theorem run_eq (layout : Layout team routes) (slots : Nat) (pause : List (Fin n))
    (root : Row n) (t : Nat) (bad : List (Key n)) :
    (compile team routes slots pause root t bad).run routes =
      restrict (step team slots pause) (limit (queued team) t) (permit bad) := by
  funext s i
  exact dispatch_eq layout slots pause root t bad s i (commitBit s i slots)

end Koto.Role.Pool.Local
