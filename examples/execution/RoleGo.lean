import Proof.EndpointGo

/-! A blocked receive retains its old position. A later commit decides
    the result using its own bit and returns the progress of that call. -/
namespace SwitchExample
open Koto Role.Switch

private def code : Branch.Code := [.receive 1 2,.ret (.bool true),.ret (.bool false)]

example (progress : Nat) (placeholder : Bool) :
    step (lower code) ⟨⟨progress,.wouldBlock⟩,placeholder⟩ 0 =
      some (7,⟨0,none⟩,⟨progress,.wouldBlock⟩) := rfl

example (progress : Nat) : step (lower code) ⟨⟨progress,.ok⟩,false⟩ 0 =
    some (7,⟨2,some (.bool false)⟩,⟨progress,.ok⟩) := rfl

end SwitchExample
