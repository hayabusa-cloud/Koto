import Pair

open Koto.Port

-- Each of ten calls waits twice before the host commits. At poll 29 the last
-- action owes a commit and has no retries left. Moving cannot renew it.
def through29 : List Bool :=
  (List.replicate 9 [false,false,true]).flatten ++ [false,false]

theorem boundary :
    through29.length = 29 ∧ charge (credits 2 plan) = 30 ∧
    meter (credits 2 plan) through29 = some [0] ∧
    meter (credits 2 plan) (through29 ++ [true]) = some [] ∧
    meter (credits 2 plan) (through29 ++ [false]) = none := by decide

-- All five actions of the player use the full allowance. The authority
-- changes while delegation is stalled. The rank survives the move.
def action (w : Nat) (v : Option Nat) : List Event :=
  [.poll w false none, .poll w false none, .poll w true v]

def before : List Event :=
  action 0 none ++ action 0 (some 6) ++ [.poll 0 false none, .move 0 0,
    .poll 1 false none, .poll 1 true none] ++ action 1 (some 2) ++
    [.poll 1 false none, .poll 1 false none]

def player := ports.headD ⟨[],[]⟩
def left (es : List Event) :=
  (run (fun _ => []) (start player) es).map fun c => remaining (erase c)

theorem last_call :
    (attempts before).length = 14 ∧ left before = some 1 ∧
    left (before ++ [.poll 1 true none]) = some 0 ∧
    left (before ++ [.poll 0 true none]) = none ∧
    meter (List.replicate 5 2) ((attempts before).map Prod.fst) = some [0] := by decide

#print axioms boundary
#print axioms last_call

-- In local commit counts the only cross-role prerequisites are the
-- player's turn, the offer of its frame, and the court's reply.
theorem positions_iff : ∀ p c : Fin 6,
    Cut.closed (Cut.graph plan) [p.val,c.val] = true ↔
    (1 ≤ c.val → 2 ≤ p.val) ∧ (2 ≤ c.val → 3 ≤ p.val) ∧ (4 ≤ p.val → 3 ≤ c.val) := by
  decide

theorem transfer_gap :
    Cut.locations ports plan tickets [2,1] 1 = [.held 0 ⟨.buffer,0⟩] ∧
    Cut.locations ports plan tickets [3,1] 1 = [.transit 0 2 1 1] ∧
    Cut.locations ports plan tickets [3,2] 1 = [.held 1 ⟨.buffer,0⟩] ∧
    Cut.locations ports plan tickets [5,5] 1 = [] := by decide

-- Each local prefix exists. Combining them would give two usable claims.
theorem premature_accept :
    Cut.locations ports plan tickets [2,2] 1 = [.held 0 ⟨.buffer,0⟩,.held 1 ⟨.buffer,0⟩] ∧
    Cut.closed (Cut.graph plan) [2,2] = false := by decide

#print axioms positions_iff
#print axioms transfer_gap
#print axioms premature_accept
