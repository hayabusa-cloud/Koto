import Proof.Preservation

namespace Koto.Sequence.Examples

def socket : Resource := ⟨.fd, 1⟩

def exchange : Program :=
  .seq (.send (.bool true))
    (.seq (.recv .unit) (.seq .close (.seq (.release socket) (.pure .unit))))

def initial : State := ⟨[socket], some (.send .bool (.recv .unit .end))⟩

def finished : Result := ⟨.unit, ⟨[], none⟩⟩

theorem exchange_checked : check exchange initial = some finished := by decide

theorem exchange_completes :
    ∃ v os, v.type = finished.type ∧
      Run ⟨exchange, initial⟩ os ⟨.pure v, finished.state⟩ ∧
      os.length = exchange.actions ∧ ∀ o ∈ os, o.control = .ok :=
  successful_completion (check_iff.mp exchange_checked).2

theorem duplicate_authority_rejected :
    check (.pure .unit) ⟨[socket, socket], none⟩ = none := by decide

theorem missing_authority_rejected :
    check (.seq (.release socket) (.pure .unit)) ⟨[], none⟩ = none := by decide

theorem double_release_rejected :
    check (.seq (.release socket) (.seq (.release socket) (.pure .unit)))
      ⟨[socket], none⟩ = none := by decide

theorem wrong_payload_rejected :
    check (.seq (.send .unit) (.pure .unit)) initial = none := by decide

theorem wrong_direction_rejected :
    check (.seq (.recv .bool) (.pure .unit)) initial = none := by decide

theorem premature_close_rejected :
    check (.seq .close (.pure .unit)) initial = none := by decide

theorem closed_endpoint_rejected :
    check (.seq (.send .unit) (.pure .unit)) ⟨[], none⟩ = none := by decide

theorem return_keeps_authority :
    check (.pure (.bool true)) ⟨[socket], none⟩ =
      some ⟨.bool, ⟨[socket], none⟩⟩ := by decide

theorem blocked_keeps_pending :
    Step ⟨exchange, initial⟩ ⟨0, .wouldBlock⟩ ⟨exchange, initial⟩ :=
  .wait (by decide)

theorem live_progress_keeps_pending :
    Step ⟨exchange, initial⟩ ⟨7, .errMore⟩ ⟨exchange, initial⟩ :=
  .wait (by decide)

theorem recoverable_failure_keeps_pending :
    Step ⟨exchange, initial⟩ ⟨0, .fail 1⟩ ⟨exchange, initial⟩ :=
  .wait (by decide)

end Koto.Sequence.Examples
