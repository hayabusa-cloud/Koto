import Proof.PortNative

/-! Charges for the generated four-byte service. An input and its control
    reservation can outlive an output. Keep the two pools separate, even
    though the runtime constructor takes their sum and a control reserve. -/
namespace Koto.Port.Native.Policy

structure Budget where
  ordinary : Nat
  control : Nat
  bytes : Nat
  blocks : Nat
  records : Nat
  spans : Nat
  requests : Nat
  controlRequests : Nat
  receipts : Nat
  waiters : Nat
  deriving DecidableEq, Repr

def Budget.Fits (a b : Budget) : Prop :=
  a.ordinary ≤ b.ordinary ∧ a.control ≤ b.control ∧
  a.bytes ≤ b.bytes ∧ a.blocks ≤ b.blocks ∧ a.records ≤ b.records ∧
  a.spans ≤ b.spans ∧ a.requests ≤ b.requests ∧
  a.controlRequests ≤ b.controlRequests ∧ a.receipts ≤ b.receipts ∧ a.waiters ≤ b.waiters

-- The framed provider reserves the maximum header and a possible span
-- across two input blocks, even for a one-byte header on the wire.
def charge (framed : Bool) (inputs controls pending copies : Nat) : Budget :=
  let blocks := (if framed then 2 else 1) * inputs + copies
  { ordinary := inputs + pending + copies, control := controls
    bytes := 8192 * blocks + (if framed then 8 else 0) * copies, blocks
    records := pending + copies, spans := 2 * pending + (if framed then 2 else 1) * copies
    requests := 2 * inputs, controlRequests := 2 * controls
    receipts := copies, waiters := pending }

def budget (framed : Bool) (residents outputs : Nat) : Budget :=
  charge framed residents residents (if framed then residents else 0) outputs

def Covers (framed : Bool) (n : Nat) (rs : List Row) (room : Budget) : Prop :=
  ∀ inputs controls pending, inputs ≤ n → controls ≤ n → pending ≤ (if framed then n else 0) →
    ∀ again xs ys, Capacity.reserve rs none again 0 rs = xs ++ ys →
      (charge framed inputs controls pending xs.sum.toNat).Fits room

/-- Exact for independent input, control and assembly occupancy and the
    reservation policy of Capacity.reserve. No simultaneous physical
    reachability or service-time assumption is needed. -/
theorem exact (framed : Bool) (n : Nat) (rs : List Row) (room : Budget) :
    Covers framed n rs room ↔ (budget framed n (Capacity.demand rs none)).Fits room := by
  constructor
  · intro cover
    have all (k : Nat) (zs : List Row) :
        Capacity.reserve rs none (fun _ => true) k zs = zs.map (Capacity.change rs none) := by
      induction zs generalizing k <;> simp_all [Capacity.reserve,Capacity.change]
    obtain ⟨xs,ys,eq,peak⟩ := Capacity.attained (rs.map (Capacity.change rs none))
    specialize cover n n _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => true) xs ys
      ((all 0 rs).trans eq)
    rw [peak] at cover
    exact cover
  · intro bound i c m hi hc hm again xs ys cut
    have limit := (Capacity.allLosses rs none _).mpr (Nat.le_refl _) again xs ys cut
    cases framed <;> simp [budget,charge,Budget.Fits] at bound hm ⊢ <;> omega

-- Replay constructs this expression independently of the Go emitter.
def render (framed : Bool) (n copies : Nat) : String :=
  let b := budget framed n copies
  "urex.PolicyOptions[int]{\n" ++
  s!"\t\tResidents: {n}, Outbound: {n}, Inbound: {n},\n" ++
  s!"\t\tReservations: {b.ordinary + b.control}, ControlReservations: {b.control},\n" ++
  "\t\tBudget: urex.Resources{\n" ++
  s!"\t\t\tBytes: {b.bytes}, Blocks: {b.blocks},\n" ++
  s!"\t\t\tRecords: {b.records}, Receipts: {b.receipts}, Waiters: {b.waiters},\n" ++
  s!"\t\t\tSpans: {b.spans}, Requests: {b.requests + b.controlRequests},\n" ++
  "\t\t},\n\t\tControlReserve: urex.Resources{Requests: " ++
  toString b.controlRequests ++ "},\n\t}"

end Koto.Port.Native.Policy
