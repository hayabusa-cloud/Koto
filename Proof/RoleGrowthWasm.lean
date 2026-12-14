import Proof.RoleGrowthImage

/-! One counted loop over the first block and one final straight-line
    block. Only the value and the remaining count live across a back edge. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth.Wasm
open Koto.UtilityBytes

-- Locals 0 and 1 hold the externref and the unsigned i32 count.
-- block, loop, local.get 1, i32.eqz, br_if 1, local.get 0
private def enter : Bytes := [0x02,0x40,0x03,0x40,0x20,1,0x45,0x0d,1,0x20,0]
-- local.set 0, local.get 1, i32.const 1, i32.sub, local.set 1, br 0, end, end
private def back : Bytes := [0x21,0,0x20,1,0x41,1,0x6b,0x21,1,0x0c,0,0x0b,0x0b]

private def loop (calls : List Nat) : Bytes :=
  if calls.isEmpty then [] else enter ++ (callBytes calls ++ back)

def body (p : Growth Nat) : Bytes :=
  0 :: (loop p.increment ++ (0x20 :: 0 :: (callBytes p.finish ++ [0x0b])))

private def types : Bytes := [2,0x60,1,0x6f,1,0x6f,0x60,2,0x6f,0x7f,1,0x6f]

def sections (n : Nat) (p : Growth Nat) : List (UInt8 × Bytes) :=
  let imports := WasmBinary.uleb n ++ (List.range n).flatMap UtilityTarget.Wasm.importEntry
  let exportFn := [1] ++ WasmBinary.name "KotoApply" ++ [0] ++ WasmBinary.uleb n
  [(1,types),(2,imports),(3,[1,1]),(7,exportFn),(10,1 :: WasmBinary.sized (body p))]

def encode (n : Nat) (p : Growth Nat) : Except String ByteArray :=
  let ss := sections n p
  if n < 2^32 && ss.all (fun s => s.2.length < 2^32) then
    let b : Bytes := [0,0x61,0x73,0x6d,1,0,0,0] ++
      ss.flatMap (fun (id,data) => WasmBinary.sectionBytes id data)
    .ok ⟨b.toArray⟩
  else .error "counted utility exceeds WebAssembly u32 encoding"

/-- The closing local.set is only recognized at an instruction boundary.
    A multi-byte function index can itself end in the byte 0x21. -/
private def readLoop : Nat → Bytes → Option (List Nat × Bytes)
  | _, 0x21 :: 0 :: 0x20 :: 1 :: 0x41 :: 1 :: 0x6b :: 0x21 :: 1 :: 0x0c :: 0 :: 0x0b :: 0x0b :: tail =>
    some ([],tail)
  | k+1, 0x10 :: rest => do
    let (i,tail) ← unsigned 32 rest
    let (ids,more) ← readLoop k tail
    return (i :: ids,more)
  | _, _ => none

private def readBlocks (b : Bytes) : Option (List Nat × Bytes) :=
  match b with
  | 0x02 :: 0x40 :: 0x03 :: 0x40 :: 0x20 :: 1 :: 0x45 :: 0x0d :: 1 :: 0x20 :: 0 :: rest =>
    readLoop rest.length rest
  | _ => some ([],b)

private def readBody : Bytes → Option (Growth Nat)
  | 0 :: rest => do
    let (ids,0x20 :: 0 :: calls) ← readBlocks rest | none
    return ⟨ids,← consumeCalls calls.length calls⟩
  | _ => none

private theorem loop_write (ids : List Nat) (f : Nat) (tail : Bytes) (le : ids.length ≤ f)
    (fits : ∀ i ∈ ids, i < 2^32) :
    readLoop f (callBytes ids ++ (back ++ tail)) = some (ids,tail) := by
  induction ids generalizing f with
  | nil => cases f <;> rfl
  | cons i ids ih =>
    cases f with
    | zero => simp at le
    | succ f =>
      have rest := ih f (by simpa using le) (fun j m => fits j (by simp [m]))
      change readLoop (f+1) ((0x10 :: (WasmBinary.uleb i ++ callBytes ids)) ++ _) = _
      rw [List.cons_append,List.append_assoc,readLoop,unsigned_uleb _ _ _ (fits i (by simp))]
      simp [rest]

private theorem blocks_write (ids : List Nat) (tail : Bytes) (fits : ∀ i ∈ ids, i < 2^32) :
    readBlocks (loop ids ++ (0x20 :: tail)) = some (ids,0x20 :: tail) := by
  cases ids with
  | nil => rfl
  | cons i ids =>
    have le := call_length (i :: ids)
    have proof := loop_write (i :: ids) _ (0x20 :: tail)
      (show (i :: ids).length ≤ (callBytes (i :: ids) ++ (back ++ (0x20 :: tail))).length from
        by rw [List.length_append]; omega) fits
    rw [loop,ite_eq_right (by simp),List.append_assoc,List.append_assoc]
    exact proof

theorem body_write (p : Growth Nat) (fits : ∀ i ∈ p.period, i < 2^32) :
    readBody (body p) = some p := by
  have size := call_length p.finish
  have valid := decode_calls p.finish (callBytes p.finish ++ [0x0b]).length
    (by rw [List.length_append]; omega) (fun i m => fits i (by simp [period,m]))
  rw [body,readBody,blocks_write _ _ (fun i m => fits i (by simp [period,m]))]
  simp only [Option.bind,Bind.bind,valid]
  rfl

private def fields : List Bytes → Option (Nat × Growth Nat)
  | [t,imports,[1,1],exports,1::code] => do
    if t != types then none else
    let rows ← importTable imports
    let n ← readExport exports
    if n != rows.length || rows != (List.range rows.length).map field then none else
    let (bs,[]) ← sized code | none
    let plan ← readBody bs
    if plan.period.all (· < n) then some (n,plan) else none
  | _ => none

def decode (bytes : ByteArray) : Option (Nat × Growth Nat) :=
  match bytes.data.toList with
  | 0 :: 0x61 :: 0x73 :: 0x6d :: 1 :: 0 :: 0 :: 0 :: rest =>
    (readSections [1,2,3,7,10] rest).bind fields
  | _ => none

private theorem fields_write (n : Nat) (p : Growth Nat) (fits : n < 2^32)
    (inside : ∀ i ∈ p.period, i < n) (sizes : ∀ s ∈ sections n p, s.2.length < 2^32) :
    fields ((sections n p).map Prod.snd) = some (n,p) := by
  have im := sizes (2,WasmBinary.uleb n ++ (List.range n).flatMap UtilityTarget.Wasm.importEntry)
    (by simp [sections])
  have co := sizes (10,1 :: WasmBinary.sized (body p)) (by simp [sections])
  simp only [List.length_append] at im
  simp only [WasmBinary.sized,List.length_cons,List.length_append] at co
  have slice := sized_write (body p) [] (by omega)
  rw [List.append_nil] at slice
  have cb := body_write p (fun i h => Nat.lt_trans (inside i h) fits)
  simp only [sections,List.map_cons,List.map_nil,fields]
  rw [table_write _ fits (by omega)]
  dsimp only [Bind.bind,Option.bind]
  rw [export_write _ fits]
  simp [slice,cb]
  exact inside

/-- Check the block boundary as well as every import index. In particular
    moving the last loop call into the finish changes the decoded program. -/
theorem decode_encode {p : Growth Nat} (inside : ∀ i ∈ p.period, i < n)
    (image : encode n p = .ok bytes) : decode bytes = some (n,p) := by
  unfold encode at image
  dsimp only at image
  split at image
  next bound =>
    have limits := Bool.and_eq_true_iff.mp bound
    have sizes : ∀ s ∈ sections n p, s.2.length < 2^32 := by
      simpa using List.all_eq_true.mp limits.2
    have sec := readSections_write (sections n p) (by simp [sections]) sizes
    have root := fields_write n p (of_decide_eq_true limits.1) inside sizes
    change readSections [1,2,3,7,10] _ = some _ at sec
    cases image
    simp only [decode,List.cons_append,List.nil_append]
    rw [sec]
    exact root
  next => cases image

end Koto.RecursiveFunctions.Usage.Roles.Growth.Wasm
