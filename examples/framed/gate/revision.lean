import GateClient
import GateRevision

namespace Gate
open Koto.Role

/-- Reuse the original client proof without unfolding the revised step. -/
theorem revision (vs : List Visit) {ops : List Nat} {pc : Nat}
    (execution : run (target Candidate.code) 0 (polls vs) = some (ops, pc)) :
    ops = (expected false vs).1 :=
  client Required.conforms vs execution

#print axioms revision
end Gate
