import Proof.DiscoveryPlacement
import Proof.ReplayJSON

/-! Compare the Go host's first messages and later answers with the
    checked arithmetic on the two independently compiled tables. -/
open Koto.Discovery.Placement

namespace Koto.Gallery.Direct

/-- Even one forced label rules out saving a bit on a power-of-two
    domain, for any placement and any deterministic first message. -/
theorem width {α : Type} {inputs : List α} {empty : α} {bits raw : Nat}
    (distinct : inputs.Nodup) (card : inputs.length = 2^raw) (present : empty ∈ inputs)
    (send : α → Fin (2^bits) × Bool)
    (recovers : ∀ x ∈ inputs, ∀ y ∈ inputs, send x = send y → x = y)
    (forced : ∀ y ∈ inputs, (send empty).1 = (send y).1 → empty = y) :
    raw ≤ bits := by
  have cap := Discovery.Pairing.capacity (single := [empty]) (code := send)
    distinct (by simp) recovers (by simpa using present)
    (by simpa using forced)
  rw [card,List.length_singleton] at cap
  apply Classical.byContradiction
  intro shorter
  have le : 2^(bits+1) ≤ (2:Nat)^raw :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at le
  omega

def pack (x y : Nat) : BitVec 16 :=
  (BitVec.ofNat 16 x <<< 5) + BitVec.ofNat 16 y

def unpack (m : BitVec 16) := ((m >>> 5).toNat,(m &&& 31#16).toNat)

theorem word {x y : Nat} (hx : x < 32) (hy : y < 32) :
    (pack x y).toNat < 2^10 ∧ unpack (pack x y) = (x,y) := by
  have val : (pack x y).toNat = x * 32 + y := by
    simp only [pack,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have mask : (31#16).toNat = 2^5 - 1 := by decide
  simp only [unpack,BitVec.toNat_ushiftRight,BitVec.toNat_and,mask,val,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Prod.mk.injEq]
  omega

/-- The observer may learn both keys at once. Publishers observe just
    their original labels and, when needed, the recovered reports. -/
theorem observations {a b : Table} (ca : a.check = true) (cb : b.check = true)
    (ka : a.keys = 32) (kb : b.keys = 32) {x y : Nat} (hx : x < 32) (hy : y < 32) :
    let m := encode a b x y
    let keys := unpack (pack x y)
    (a.first keys.1, b.first keys.2) = project a b m.1 ∧ keys = read a b m.1 m.2 := by
  have h : x < a.keys := ka.symm ▸ hx
  have k : y < b.keys := kb.symm ▸ hy
  dsimp only
  rw [(word hx hy).2, (project_encode ca cb h k).2.1, decode_encode ca cb h k]
  exact ⟨rfl,rfl⟩

#print axioms width
#print axioms word
#print axioms observations
end Koto.Gallery.Direct

private def readTable (path : System.FilePath) : IO Table := do
  let json ← IO.ofExcept <| Koto.ReplayJSON.parse (← IO.FS.readFile path)
  let applied ← IO.ofExcept <| json.getObjVal? "applied"
  let rollout ← IO.ofExcept <| applied.getObjVal? "rollout"
  let receipts ← IO.ofExcept <| rollout.getObjVal? "receipts"
  let labels ← IO.ofExcept <| receipts.getObjValAs? (List Nat) "labels"
  let slots ← IO.ofExcept <| receipts.getObjValAs? (List (Nat × Nat)) "followup"
  let t : Table := ⟨labels,slots⟩
  unless t.check do throw <| IO.userError s!"invalid table in {path}"
  return t

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected the gallery directory"
  let root : System.FilePath := dir
  let a ← readTable (root / "shared-paired-rollout.json")
  let b ← readTable (root / "lily-paired-rollout.json")
  let bytes ← IO.FS.readFile (root / "packets.json")
  let packets : Array (Nat × Nat) ← IO.ofExcept <| Lean.fromJson? (← IO.ofExcept <| Koto.ReplayJSON.parse bytes)
  unless a.keys == 32 && b.keys == 32 && joint a b == 560 && separate a b == 640 && !leftFull a b do
    throw <| IO.userError "unexpected placement"
  unless packets.size == a.keys * b.keys do throw <| IO.userError "incomplete report pairs"
  for h : i in [:packets.size] do
    let x := i / b.keys
    let y := i % b.keys
    let (m,bit) := encode a b x y
    unless packets[i] == (m,bit.toNat) && project a b m == (a.first x,b.first y) &&
        read a b m bit == (x,y) do
      throw <| IO.userError s!"different encoding for report keys {x} and {y}"
  IO.println s!"Checked {packets.size} report pairs, {joint a b} joint labels, {separate a b} separate labels."
