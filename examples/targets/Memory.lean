import Proof.EndpointHost

/-! A true vote takes address 1. Redirecting that one operand to address
    2 leaves a readable table but changes the result of the very same poll. -/
namespace Vote
open Koto Koto.EndpointMemory

def code : Branch.Code := [.receive 1 2,.ret (.bool true),.ret (.bool false)]

def redirect (ext : String) (bytes : ByteArray) : ByteArray :=
  if ext == "wasm" then
    -- The final 36 bytes are the three rows. The yes cell starts at byte 4.
    bytes.set! (bytes.size - 32) 2
  else
    ((String.fromUTF8! bytes).replace "7, 1, 2," "7, 2, 2,").toUTF8

def check (ext : String) : Bool := Id.run do
  let .ok bytes := EndpointRender.render ext code | return false
  let changed := redirect ext bytes
  let yes : Branch.Reply := ⟨⟨0,.ok⟩,true⟩
  let wait : Branch.Reply := ⟨⟨0,.wouldBlock⟩,false⟩
  let some d := EndpointDriver.install ext 3 bytes | return false
  let binary := ext == "wasm"
  let bad : BranchExecution.Event := .poll (.release ⟨.fd,EndpointABI.invalid - 9⟩) yes
  return recover ext 3 bytes == some (EndpointTarget.table code) &&
    execute ext 3 bytes [wait] == some 0 &&
    execute ext 3 bytes [wait,yes] == some 1 &&
    execute ext 3 changed [wait,yes] == some 2 &&
    execute ext 3 bytes [wait,yes,yes] == none &&
    d 0 (.next 0 1) == some (0,if binary then [0] else []) &&
    d 0 (.next 2 4294967295) == some (1,if binary then [0,8] else [1]) &&
    d 3 .offer == some (EndpointABI.invalid,if binary then [0] else []) &&
    (EndpointHost.next d (fun _ => .fd) 3 bad).isNone &&
    -- Four cell reads. Wasm also reads the count on all five calls.
    EndpointDriver.observe ext 3 bytes [wait,yes] == some (2,if binary then 9 else 4) &&
    EndpointDriver.observe ext 3 changed [wait,yes] == some (1,if binary then 9 else 4) &&
    (EndpointDriver.observe ext 3 bytes [wait,yes,yes]).isNone

#guard ["go","hpp","cs","ts","wasm"].all check

-- Keep the data unchanged. Reverse the two immediates of the select
-- instruction, or change the out-of-range return in a text driver.
def driverChange (ext : String) : Bool := Id.run do
  let .ok bytes := EndpointRender.render ext code | return false
  if ext == "wasm" then
    let i := bytes.data.toList.idxOf (0x1b : UInt8)
    let other := (bytes.set! (i-5) 8).set! (i-3) 4
    let yes : Branch.Reply := ⟨⟨0,.ok⟩,true⟩
    return recover ext 3 other == some (EndpointTarget.table code) &&
      execute ext 3 other [yes] == some 1 &&
      EndpointDriver.observe ext 3 other [yes] == some (1,6)
  let other := ((String.fromUTF8! bytes).replace "return -1" "return -2").toUTF8
  return recover ext 3 other == some (EndpointTarget.table code) &&
    (EndpointDriver.install ext 3 other).isNone

#guard ["go","hpp","cs","ts","wasm"].all driverChange

end Vote
