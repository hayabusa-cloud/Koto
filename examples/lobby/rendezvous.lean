import Proof.Audit
import Proof.CallWindow

namespace Koto.Link.CallWindow

#koto_audit receipt_condition
#koto_audit source_run
#koto_audit exists_iff
#koto_audit cut_iff
#koto_audit cut_run
#koto_audit optional_disjoint

namespace TwoTables

private def player (table : Nat) (vote : Bool) : Endpoint :=
  ⟨.seq (.send (.bool vote)) (.seq .close (.pure .unit)),
    ⟨[], some (.send .bool .end)⟩, [table]⟩

private def table (player : Nat) : Endpoint :=
  ⟨.receive (.seq .close (.pure (.bool true))) (.seq .close (.pure (.bool false))),
    ⟨[], some (.recv .bool .end)⟩, [player]⟩

private def initial (r : Fin 4) : Endpoint :=
  #v[player 1 true, table 0, player 3 false, table 2][r]

private def finalState (r : Fin 4) : Endpoint :=
  let result : Sequence.Value := #v[.unit, .bool true, .unit, .bool false][r]
  ⟨.pure result, ⟨[], none⟩, []⟩

private def ballot (i : Fin 6) : Event :=
  #v[.wire 0 1 (.bool true), .wire 2 3 (.bool false),
     .localAction 0, .localAction 1, .localAction 2, .localAction 3][i]

private theorem compose : Run initial ((List.finRange 6).map ballot) finalState := by
  apply (compose_iff ..).mpr
  decide

private def calls (role : Nat) (i : Fin 6) : Window :=
  match i.val, role with
  | 0, 0 => ⟨1,7⟩
  | 0, 1 => ⟨3,8⟩
  | 1, 2 => ⟨2,9⟩
  | 1, 3 => ⟨4,10⟩
  | _, _ => ⟨11,12⟩

private theorem serial : Serial 4 ballot calls := by unfold Serial; decide

private def votesAtFive (a b : Bool) (i : Fin 6) : Bool :=
  #v[a,b,false,false,false,false][i]

/-- All four combinations of the two ballots extend to accepted source
    executions. Both receivers still return the votes their own players sent. -/
theorem four_cuts (a b : Bool) :
    ∃ p, Fits ballot calls p ∧ Run initial ((ordered p).map ballot) finalState ∧
      ∀ i, votesAtFive a b i = true ↔ p i ≤ 5 := by
  apply (cut_iff ballot calls compose serial (by unfold Admissible; decide) 5 _).mpr
  cases a <;> cases b <;> decide

/-- Make just one sender return at time two. Its peer enters at three.
    The very same votes, peers and complete reference now admit no timing. -/
theorem early_send :
    let bare r (i : Fin 6) := if r = 0 ∧ i = 0 then ⟨1,2⟩ else calls r i
    ¬ ∃ p, Fits ballot bare p := by
  dsimp only
  rintro ⟨p, fits⟩
  have bounds := fits 0
  change 3 ≤ p 0 ∧ p 0 ≤ 2 at bounds
  omega

#koto_audit four_cuts
#koto_audit early_send

end TwoTables

end Koto.Link.CallWindow
