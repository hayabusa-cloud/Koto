import Proof.BranchMachine

/-! A finite endpoint projected into read-only target data. The driver owns
    the program counter, the full reply and the concrete host resources. -/
namespace Koto.EndpointTarget
open Sequence Branch

structure Row where
  offer : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr

def valueTag : Value → Nat
  | .unit => 0 | .bool false => 1 | .bool true => 2

def actionTag : Action → Nat
  | .send v => 3 + valueTag v
  | .recv .unit => 6
  | .recv .bool => 7
  | .close => 8
  | .release r => 9 + r.name

def row (pc : Nat) : Instruction → Row
  | .ret v => ⟨valueTag v, pc, pc⟩
  | .action a dst => ⟨actionTag a, dst, dst⟩
  | .receive yes no => ⟨actionTag (.recv .bool), yes, no⟩

def table (code : Code) := code.mapIdx row

theorem fetch (code : Code) (pc : Nat) : (table code)[pc]? = (code[pc]?).map (row pc) := by
  simp [table, List.getElem?_mapIdx]

variable {code : Code} {pc : Nat}

theorem fetch_some (h : code[pc]? = some i) : (table code)[pc]? = some (row pc i) := by
  rw [fetch, h]; rfl

def Row.next (r : Row) (pc : Nat) (commit received : Bool) : Nat :=
  if commit then (if received then r.yes else r.no) else pc

theorem step_position (h : MachineStep code m reply m') :
    ∃ r, (table code)[m.position]? = some r ∧
      r.next m.position (reply.observation.control == .ok) reply.value = m'.position := by
  cases h with
  | commit fetched _ =>
    exact ⟨_,fetch_some fetched,by simp [row, Row.next]⟩
  | receive fetched _ =>
    exact ⟨_,fetch_some fetched,by simp [row, Row.next]⟩
  | wait fetched _ pending =>
    exact ⟨_,fetch_some fetched,by simp [Row.next, pending]⟩

theorem ret_offer (h : code[pc]? = some (.ret v)) :
    (table code)[pc]? = some ⟨valueTag v,pc,pc⟩ := by simp [fetch, h, row]

theorem action_offer (h : code[pc]? = some (.action a dst)) :
    (table code)[pc]? = some ⟨actionTag a,dst,dst⟩ := by simp [fetch, h, row]

theorem receive_offer (h : code[pc]? = some (.receive yes no)) :
    (table code)[pc]? = some ⟨7,yes,no⟩ := by simp [fetch, h, row, actionTag]

end Koto.EndpointTarget
