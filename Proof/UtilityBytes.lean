import Proof.UtilityTarget

/-! Decoding the unsigned fields and instructions of emitted utility modules. -/
namespace Koto.UtilityBytes

abbrev Bytes := List UInt8

/-- The unsigned integer production, with its remaining bit width. -/
def unsigned (bits : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      if b.toNat < 2^bits then some (b.toNat, rest) else none
    else if 7 < bits then
      (unsigned (bits - 7) rest).map fun (q, tail) => (b.toNat - 128 + 128*q, tail)
    else none

private theorem octet (n : Nat) (h : n < 256) : n.toUInt8.toNat = n := by
  change n % 256 = n
  exact Nat.mod_eq_of_lt h

theorem unsigned_uleb (bits n : Nat) (tail : Bytes) (fits : n < 2^bits) :
    unsigned bits (WasmBinary.uleb n ++ tail) = some (n, tail) := by
  rw [WasmBinary.uleb]
  split
  next small =>
    simp [unsigned,octet n (by omega),small,fits]
  next large =>
    have wide : 7 < bits := by
      by_cases h : bits ≤ 7
      · have lim := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      · omega
    have factor : 2^bits = 128 * 2^(bits-7) := by
      conv => lhs; rw [show bits = 7+(bits-7) by omega, Nat.pow_add]
    have rest := unsigned_uleb (bits-7) (n/128) tail
      (Nat.div_lt_of_lt_mul (factor ▸ fits))
    have low : n % 128 < 128 := Nat.mod_lt _ (by decide)
    have recovers := Nat.mod_add_div n 128
    have reduced : (128+n%128) % 256 = 128+n%128 := Nat.mod_eq_of_lt (by omega)
    simp [unsigned,reduced,wide,rest,recovers,show ¬128+n%128 < 128 by omega]
termination_by n

def sized (bytes : Bytes) : Option (Bytes × Bytes) := do
  let (n, rest) ← unsigned 32 bytes
  let (body, tail) := rest.splitAt n
  if body.length = n then return (body, tail) else none

theorem sized_write (body tail : Bytes) (fits : body.length < 2^32) :
    sized (WasmBinary.sized body ++ tail) = some (body,tail) := by
  simp [sized,WasmBinary.sized,List.append_assoc,unsigned_uleb _ _ _ fits]

private theorem unsigned_remaining {bits n : Nat} {bytes tail : Bytes}
    (h : unsigned bits bytes = some (n, tail)) : tail.length ≤ bytes.length := by
  induction bytes generalizing bits n with
  | nil => simp [unsigned] at h
  | cons b rest ih =>
    rw [unsigned] at h
    split at h
    · split at h <;> cases h
      simp
    · split at h
      · obtain ⟨⟨v, t⟩, parsed, same⟩ := Option.map_eq_some_iff.mp h
        cases same
        exact Nat.le_succ_of_le (ih parsed)
      · cases h

private theorem sized_remaining {bytes body tail : Bytes}
    (h : sized bytes = some (body, tail)) : tail.length ≤ bytes.length := by
  unfold sized at h
  cases read : unsigned 32 bytes with
  | none => simp [read] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [read, Bind.bind, Option.bind, List.splitAt_eq] at h
    split at h <;> cases h
    have := unsigned_remaining read
    simp only [List.length_drop]
    omega

def readSection (id : UInt8) : Bytes → Option (Bytes × Bytes)
  | b :: rest => if b = id then sized rest else none
  | [] => none

theorem section_write (id : UInt8) (body tail : Bytes) (fits : body.length < 2^32) :
    readSection id (WasmBinary.sectionBytes id body ++ tail) = some (body,tail) := by
  simp [readSection,WasmBinary.sectionBytes,sized_write _ _ fits]

def consumeCalls : Nat → Bytes → Option (List Nat)
  | _, [0x0b] => some []
  | fuel+1, 0x10 :: rest => do
    let (i, tail) ← unsigned 32 rest
    return i :: (← consumeCalls fuel tail)
  | _, _ => none

def callBytes (calls : List Nat) : Bytes := calls.flatMap (fun i => 0x10 :: WasmBinary.uleb i)

theorem decode_calls (calls : List Nat) (fuel : Nat) (bound : calls.length ≤ fuel)
    (fits : ∀ i ∈ calls, i < 2^32) :
    consumeCalls fuel (callBytes calls ++ [0x0b]) = some calls := by
  induction calls generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons i more ih =>
    cases fuel with
    | zero => simp at bound
    | succ f =>
      have smaller := ih f (by simpa using bound) (fun j h => fits j (by simp [h]))
      have hi := fits i (by simp)
      simp only [callBytes,List.flatMap_cons,List.cons_append,List.append_assoc]
      rw [consumeCalls]
      unfold callBytes at smaller
      simp [unsigned_uleb _ _ _ hi,smaller]

private def validCustom (payload : Bytes) : Bool :=
  match sized payload with
  | some (name, _) => decide (ByteArray.mk name.toArray).IsValidUTF8
  | none => false

/-- Skip consecutive well-formed custom sections at a section boundary. -/
def afterCustomSections (bytes : Bytes) : Option Bytes :=
  match bytes with
  | [] => some []
  | id :: bs =>
    if id = 0 then
      match _h : sized bs with
      | none => none
      | some (payload, tail) => if validCustom payload then afterCustomSections tail else none
    else some (id :: bs)
termination_by bytes.length
decreasing_by exact Nat.lt_succ_of_le (sized_remaining _h)

private theorem standard_head (id : UInt8) (bs : Bytes) (std : id ≠ 0) :
    afterCustomSections (id :: bs) = some (id :: bs) := by
  rw [afterCustomSections, ite_eq_right std]

/-- Match standard sections in order. A missing field may have a specified
    default. Once its identifier is present, its own length must decode. -/
private def readLayout (missing : UInt8 → Option Bytes) : List UInt8 → Bytes → Option (List Bytes)
  | [], bytes => do
    let [] ← afterCustomSections bytes | none
    return []
  | id :: ids, bytes => do
    let front ← afterCustomSections bytes
    let (payload, tail) ← if front.head? = some id then sized front.tail
      else (missing id).map (fun value => (value, front))
    (readLayout missing ids tail).map (payload :: ·)

/-- Read exactly the required standard sections, with custom metadata at any boundary. -/
def readSections (ids : List UInt8) (bytes : Bytes) : Option (List Bytes) :=
  readLayout (fun _ => none) ids bytes

private theorem layout_front (missing : UInt8 → Option Bytes) (ids : List UInt8)
    {a b : Bytes} (same : afterCustomSections a = afterCustomSections b) :
    readLayout missing ids a = readLayout missing ids b := by
  cases ids <;> simp only [readLayout,same]

/-- Adding named metadata leaves the next standard section or error unchanged. -/
theorem afterCustomSections_insert (name : String) (data tail : Bytes)
    (fits : (WasmBinary.name name ++ data).length < 2^32) :
    afterCustomSections (WasmBinary.sectionBytes 0 (WasmBinary.name name ++ data) ++ tail) =
      afterCustomSections tail := by
  have nameFits : name.toUTF8.data.toList.length < 2^32 := by
    simp only [WasmBinary.name,WasmBinary.sized,List.length_append] at fits
    omega
  change afterCustomSections (0 :: (WasmBinary.sized _ ++ tail)) = _
  rw [afterCustomSections, ite_eq_left rfl, sized_write _ _ fits]
  have nameRead := sized_write name.toUTF8.data.toList data nameFits
  change sized (WasmBinary.name name ++ data) = some (_, data) at nameRead
  simp [validCustom,nameRead,String.toUTF8,name.isValidUTF8]

/-- At every section boundary, inserting named metadata preserves the result
    for the entire remaining stream, including rejection. -/
theorem readSections_custom (ids : List UInt8) (name : String) (data tail : Bytes)
    (fits : (WasmBinary.name name ++ data).length < 2^32) :
    readSections ids (WasmBinary.sectionBytes 0 (WasmBinary.name name ++ data) ++ tail) =
      readSections ids tail :=
  layout_front _ ids (afterCustomSections_insert name data tail fits)

private theorem layout_field (missing : UInt8 → Option Bytes) {id : UInt8} (std : id ≠ 0)
    (ids : List UInt8) (payload tail : Bytes) (fits : payload.length < 2^32) :
    readLayout missing (id :: ids) (WasmBinary.sectionBytes id payload ++ tail) =
      (readLayout missing ids tail).map (payload :: ·) := by
  change readLayout missing (id :: ids) (id :: (WasmBinary.sized payload ++ tail)) = _
  rw [readLayout,standard_head id _ std]
  simp [sized_write _ _ fits]

private theorem sections_write (missing : UInt8 → Option Bytes) (ss : List (UInt8 × Bytes))
    (std : ∀ s ∈ ss, s.1 ≠ 0)
    (fits : ∀ s ∈ ss, s.2.length < 2^32) :
    readLayout missing (ss.map Prod.fst) (ss.flatMap (fun (id, data) => WasmBinary.sectionBytes id data)) =
      some (ss.map Prod.snd) := by
  induction ss with
  | nil => simp [readLayout,afterCustomSections]
  | cons s ss ih =>
    rcases s with ⟨id,data⟩
    have nonzero := std (id, data) (by simp)
    change id ≠ 0 at nonzero
    simp only [List.map_cons,List.flatMap_cons]
    rw [layout_field missing nonzero _ _ _ (fits (id,data) (by simp))]
    rw [ih (fun x h => std x (by simp [h])) (fun x h => fits x (by simp [h]))]
    rfl

theorem readSections_write (ss : List (UInt8 × Bytes)) (std : ∀ s ∈ ss, s.1 ≠ 0)
    (fits : ∀ s ∈ ss, s.2.length < 2^32) :
    readSections (ss.map Prod.fst) (ss.flatMap (fun (id, data) => WasmBinary.sectionBytes id data)) =
      some (ss.map Prod.snd) := sections_write _ ss std fits

private def expectU32 (expected : Nat) (bs : Bytes) : Option Bytes := do
  let (n, rest) ← unsigned 32 bs
  if n = expected then some rest else none

@[simp] private theorem expect_zero (bs : Bytes) : expectU32 0 (0 :: bs) = some bs := rfl
@[simp] private theorem expect_one (bs : Bytes) : expectU32 1 (1 :: bs) = some bs := rfl

abbrev ImportName := Bytes × Bytes

def readImports : Nat → Bytes → Option (List ImportName × Bytes)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (modName, rest) ← sized bs
    let (fieldName, 0 :: desc) ← sized rest | none
    let rest ← expectU32 0 desc
    let (more, tail) ← readImports n rest
    return ((modName,fieldName) :: more,tail)

def field (i : Nat) := ("roles".toUTF8.data.toList,("role" ++ toString i).toUTF8.data.toList)

private theorem imports_write (ids : List Nat) (tail : Bytes)
    (fits : (ids.flatMap UtilityTarget.Wasm.importEntry).length < 2^32) :
    readImports ids.length (ids.flatMap UtilityTarget.Wasm.importEntry ++ tail) =
      some (ids.map field,tail) := by
  induction ids generalizing tail with
  | nil => rfl
  | cons i more ih =>
    simp only [List.flatMap_cons,List.length_append] at fits
    have below : (more.flatMap UtilityTarget.Wasm.importEntry).length < 2^32 := by omega
    have nameFits : ("role" ++ toString i).toUTF8.data.toList.length < 2^32 := by
      have sub : ("role" ++ toString i).toUTF8.data.toList.length ≤ (UtilityTarget.Wasm.importEntry i).length := by
        change _ ≤ (WasmBinary.name "roles" ++ WasmBinary.name ("role" ++ toString i) ++ [0,0]).length
        simp [WasmBinary.name,WasmBinary.sized]
        omega
      omega
    have modFits : "roles".toUTF8.data.toList.length < 2^32 := by decide
    change readImports (more.length+1)
      (((WasmBinary.name "roles" ++ WasmBinary.name ("role" ++ toString i) ++ [0,0]) ++ _) ++ tail) = _
    simp only [readImports,WasmBinary.name,List.append_assoc,List.cons_append,List.nil_append]
    rw [sized_write _ _ modFits]
    dsimp only [Bind.bind,Option.bind]
    rw [sized_write _ _ nameFits]
    have rows := ih tail below
    change (readImports more.length (more.flatMap UtilityTarget.Wasm.importEntry ++ tail)).bind _ = _
    rw [rows]
    rfl

def importTable (bs : Bytes) : Option (List ImportName) := do
  let (n, rest) ← unsigned 32 bs
  let (rows, []) ← readImports n rest | none
  return rows

theorem table_write (n : Nat) (fits : n < 2^32)
    (size : ((List.range n).flatMap UtilityTarget.Wasm.importEntry).length < 2^32) :
    importTable (WasmBinary.uleb n ++ (List.range n).flatMap UtilityTarget.Wasm.importEntry) =
      some ((List.range n).map field) := by
  have rows := imports_write (List.range n) [] size
  simp only [List.length_range,List.append_nil] at rows
  simp [importTable,unsigned_uleb _ _ _ fits,rows]

def readExport (bs : Bytes) : Option Nat := do
  let entries ← expectU32 1 bs
  let (name, 0 :: desc) ← sized entries | none
  let (index, tail) ← unsigned 32 desc
  if name = "KotoApply".toUTF8.data.toList && tail.isEmpty then some index else none

theorem export_write (n : Nat) (fits : n < 2^32) :
    readExport ([1] ++ WasmBinary.name "KotoApply" ++ [0] ++ WasmBinary.uleb n) = some n := by
  have hn : "KotoApply".toUTF8.data.toList.length < 2^32 := by decide
  have idx := unsigned_uleb 32 n [] fits
  simp only [List.append_nil] at idx
  simp only [List.append_assoc,List.cons_append,List.nil_append,readExport,expect_one,
    Bind.bind,Option.bind,WasmBinary.name]
  rw [sized_write _ _ hn]
  change (unsigned 32 (WasmBinary.uleb n)).bind _ = _
  rw [idx]
  simp

def readCode (bs : Bytes) : Option (List Nat) := do
  let entries ← expectU32 1 bs
  let (body, []) ← sized entries | none
  let 0x20 :: index ← expectU32 0 body | none
  let instrs ← expectU32 0 index
  consumeCalls instrs.length instrs

theorem call_length (calls : List Nat) : calls.length ≤ (callBytes calls).length := by
  induction calls with
  | nil => exact Nat.le_refl 0
  | cons i more ih =>
    unfold callBytes at *
    simp only [List.flatMap_cons,List.cons_append,List.length_cons,List.length_append] at *
    omega

private theorem code_write (calls : List Nat) (fits : ∀ i ∈ calls, i < 2^32)
    (size : (UtilityTarget.Wasm.body calls).length < 2^32) :
    readCode (1 :: WasmBinary.sized (UtilityTarget.Wasm.body calls)) = some calls := by
  have slice := sized_write (UtilityTarget.Wasm.body calls) [] size
  simp only [List.append_nil] at slice
  have enough : calls.length ≤ (callBytes calls ++ [0x0b]).length := by
    have := call_length calls
    simp only [List.length_append,List.length_cons,List.length_nil]; omega
  simp only [readCode,expect_one,Bind.bind,Option.bind,slice]
  exact decode_calls calls _ enough fits

private def readFields : List Bytes → Option (Nat × List Nat)
  | [types, imports, functions, exports, code] => do
    let 0x60 :: params ← expectU32 1 types | none
    let 0x6f :: results ← expectU32 1 params | none
    let [0x6f] ← expectU32 1 results | none
    let decl ← expectU32 1 functions
    let [] ← expectU32 0 decl | none
    let rows ← importTable imports
    let n ← readExport exports
    if n != rows.length || rows != (List.range rows.length).map field then none else
    let calls ← readCode code
    if calls.all (· < n) then some (n,calls) else none
  | _ => none

/-- An omitted import section denotes the zero-length import vector. -/
private def utilityDefault (id : UInt8) : Option Bytes :=
  if id = 2 then some [0] else none

/-- Recognize exactly the calling convention used here. Read the import
    count and names, exported function index and unary calls from the file. -/
def read (bytes : ByteArray) : Option (Nat × List Nat) :=
  match bytes.data.toList with
  | 0 :: 0x61 :: 0x73 :: 0x6d :: 1 :: 0 :: 0 :: 0 :: rest =>
    (readLayout utilityDefault [1,2,3,7,10] rest).bind readFields
  | _ => none

/-- All decoded call indices refer to declared imports, including
    modules produced outside Koto. -/
theorem read_bounds (hit : read bytes = some (count,slots)) : ∀ a ∈ slots, a < count := by
  unfold read at hit
  split at hit <;> try contradiction
  obtain ⟨ss,_,h⟩ := Option.bind_eq_some_iff.mp hit
  unfold readFields at h
  split at h <;> try contradiction
  repeat' first
    | contradiction
    | simp only [Bind.bind,Option.bind_eq_some_iff] at h
    | split at h
    | (rcases h with ⟨_,_,h⟩)
  simpa using (by assumption : (slots.all (· < count)) = true)

/-- Before the function section, writing out the empty import vector preserves
    the result for any remaining bytes, including an ill-formed function body. -/
theorem read_omitted_imports (types suffix rest : Bytes) (fits : types.length < 2^32)
    (next : afterCustomSections suffix = some (3 :: rest)) :
    let file := fun (s : Bytes) => ByteArray.mk
      (([0,0x61,0x73,0x6d,1,0,0,0] ++ WasmBinary.sectionBytes 1 types ++ s).toArray)
    read (file suffix) = read (file (WasmBinary.sectionBytes 2 [0] ++ suffix)) := by
  have same : readLayout utilityDefault [3,7,10] suffix =
      readLayout utilityDefault [3,7,10] (3 :: rest) := by
    apply layout_front
    rw [next,standard_head 3 rest (by decide)]
  have absent : readLayout utilityDefault [2,3,7,10] suffix =
      (readLayout utilityDefault [3,7,10] (3 :: rest)).map ([0] :: ·) := by
    rw [readLayout,next]
    rfl
  simp only [List.cons_append,List.nil_append,read]
  rw [layout_field _ (by decide : (1 : UInt8) ≠ 0) _ _ _ fits,
    layout_field _ (by decide : (1 : UInt8) ≠ 0) _ _ _ fits,
    layout_field _ (by decide : (2 : UInt8) ≠ 0) _ _ _ (by decide),absent,same]

private theorem fields_write (n : Nat) (calls : List Nat) (fits : n < 2^32)
    (inside : ∀ i ∈ calls, i < n)
    (sizes : ∀ s ∈ UtilityTarget.Wasm.sections n calls, s.2.length < 2^32) :
    readFields ((UtilityTarget.Wasm.sections n calls).map Prod.snd) = some (n,calls) := by
  have im := sizes (2,WasmBinary.uleb n ++ (List.range n).flatMap UtilityTarget.Wasm.importEntry)
    (by simp [UtilityTarget.Wasm.sections])
  have co := sizes (10,1 :: WasmBinary.sized (UtilityTarget.Wasm.body calls))
    (by simp [UtilityTarget.Wasm.sections])
  simp only [List.length_append] at im
  simp only [WasmBinary.sized,List.length_cons,List.length_append] at co
  have cb := code_write calls (fun i h => Nat.lt_trans (inside i h) fits) (by omega)
  simp only [UtilityTarget.Wasm.sections,List.map_cons,List.map_nil,readFields]
  rw [table_write _ fits (by omega)]
  dsimp only [Bind.bind,Option.bind]
  rw [export_write _ fits]
  simp [cb]
  exact inside

/-- The import count and all call indices round trip even when two
    different imports will be bound to the same callback. -/
theorem read_wasm {n : Nat} {calls : List Nat} {bytes : ByteArray}
    (inside : ∀ i ∈ calls, i < n) (rendered : UtilityTarget.wasm n calls = .ok bytes) :
    read bytes = some (n, calls) := by
  let ss := UtilityTarget.Wasm.sections n calls
  unfold UtilityTarget.wasm at rendered
  by_cases bound : (decide (n < 2^32) && ss.all (fun s => s.2.length < 2^32)) = true
  · have limits := Bool.and_eq_true_iff.mp bound
    have sizes : ∀ s ∈ ss, s.2.length < 2^32 := by simpa using List.all_eq_true.mp limits.2
    have std : ∀ s ∈ ss, s.1 ≠ 0 := by
      simp [ss,UtilityTarget.Wasm.sections]
    have sec := sections_write utilityDefault ss std sizes
    have root := fields_write n calls (of_decide_eq_true limits.1) inside sizes
    change readLayout utilityDefault [1,2,3,7,10] _ = some _ at sec
    rw [ite_eq_left bound] at rendered
    cases rendered
    simp only [read,List.cons_append,List.nil_append]
    rw [sec]
    exact root
  · rw [ite_eq_right bound] at rendered
    cases rendered

/-- Every successful native rendering decodes to the original binding count
    and every issued slot, including repeated calls through the same import. -/
theorem read_render {word : List String} {bytes : ByteArray}
    (rendered : UtilityTarget.render "wasm" word = .ok bytes) :
    read bytes = some ((UtilityTarget.bindings word).length, UtilityTarget.instructions word) := by
  let n := (UtilityTarget.bindings word).length
  let calls := UtilityTarget.instructions word
  have inside : ∀ i ∈ calls, i < n := by
    intro i hi
    obtain ⟨name,mem,rfl⟩ := List.mem_map.mp hi
    exact List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr mem)
  exact read_wasm inside rendered

/-- The independently decoded indices recover each source name in order. -/
theorem names_render {word : List String} {bytes : ByteArray}
    (rendered : UtilityTarget.render "wasm" word = .ok bytes) :
    (read bytes).map (fun (_, calls) => calls.map (fun i => (UtilityTarget.bindings word)[i]?)) =
      some (word.map some) := by
  simp [read_render rendered,UtilityTarget.decode]

/-- The module can be reused across two installations exactly when their
    import counts and positional call sequences agree. Role names are supplied
    by the installation. -/
theorem binary_eq_iff {left right : List String} {a b : ByteArray}
    (ha : UtilityTarget.render "wasm" left = .ok a)
    (hb : UtilityTarget.render "wasm" right = .ok b) :
    a = b ↔ (UtilityTarget.bindings left).length = (UtilityTarget.bindings right).length ∧
      UtilityTarget.instructions left = UtilityTarget.instructions right := by
  constructor
  · rintro rfl
    exact Prod.mk.inj (Option.some.inj ((read_render ha).symm.trans (read_render hb)))
  · rintro ⟨arity,slots⟩
    change UtilityTarget.wasm _ _ = .ok a at ha
    change UtilityTarget.wasm _ _ = .ok b at hb
    rw [arity,slots] at ha
    exact Except.ok.inj (ha.symm.trans hb)


private abbrev DistinctOn (f : String → String) (word : List String) :=
  ∀ x ∈ word, ∀ y ∈ word, f x = f y → x = y

private theorem renameBindings (f : String → String) (word : List String) (keep : DistinctOn f word) :
    (word.map f).eraseDups = word.eraseDups.map f := by
  cases word with
  | nil => rfl
  | cons x xs =>
    let tail := xs.filter (fun y => !(y == x))
    have mapped : (xs.map f).filter (fun z => !(z == f x)) = tail.map f := by
      rw [List.filter_map]
      apply congrArg (List.map f)
      apply List.filter_congr
      intro y hy
      by_cases equal : y = x
      · subst y; simp
      · have different : f y ≠ f x := fun h => equal (keep y (by simp [hy]) x (by simp) h)
        simp [Function.comp_apply,beq_false_of_ne equal,beq_false_of_ne different]
    have included {y : String} (hy : y ∈ tail) : y ∈ x :: xs :=
      List.mem_cons_of_mem x (List.mem_filter.mp hy).1
    have later := renameBindings f tail (fun a ha b hb => keep a (included ha) b (included hb))
    simp only [List.map_cons,List.eraseDups_cons]
    rw [mapped,later]
termination_by word.length
decreasing_by
  subst_vars
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem renameIndex (f : String → String) (xs : List String) (x : String)
    (keep : ∀ y ∈ xs, f y = f x → y = x) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y more ih =>
    by_cases equal : y = x
    · subst y; simp
    · have different : f y ≠ f x := fun h => equal (keep y (by simp) h)
      simp [List.idxOf_cons,equal,different,ih (fun a ha => keep a (by simp [ha]))]

/-- Sharing machine code after a relabelling is possible exactly when no two
    distinct invoked roles were merged. A declaration absent from the word
    places no constraint on the relabelling. -/
theorem rename_iff {word : List String} {f : String → String} {a b : ByteArray}
    (old : UtilityTarget.render "wasm" word = .ok a)
    (updated : UtilityTarget.render "wasm" (word.map f) = .ok b) :
    a = b ↔ ∀ x ∈ word, ∀ y ∈ word, f x = f y → x = y := by
  rw [binary_eq_iff old updated]
  constructor
  · intro same x hx y hy equal
    have each : ∀ s ∈ word, (UtilityTarget.bindings word).idxOf s =
        (UtilityTarget.bindings (word.map f)).idxOf (f s) := by
      apply List.map_inj_left.mp
      simpa only [UtilityTarget.instructions,List.map_map,Function.comp_def] using same.2
    have slots : (UtilityTarget.bindings word).idxOf x = (UtilityTarget.bindings word).idxOf y := by
      rw [each x hx,each y hy,equal]
    have recover (s : String) (hs : s ∈ word) :
        (UtilityTarget.bindings word)[(UtilityTarget.bindings word).idxOf s]? = some s := by
      have atSlot := List.idxOf_lt_length_of_mem (List.mem_eraseDups.mpr hs)
      exact (List.getElem?_eq_getElem atSlot).trans (congrArg some (List.getElem_idxOf atSlot))
    exact Option.some.inj ((recover x hx).symm.trans ((congrArg
      (fun i : Nat => (UtilityTarget.bindings word)[i]?) slots).trans (recover y hy)))
  · intro keep
    have names : UtilityTarget.bindings (word.map f) = (UtilityTarget.bindings word).map f :=
      renameBindings f word keep
    constructor
    · simp [names]
    · simp only [UtilityTarget.instructions,names,List.map_map]
      apply List.map_congr_left
      intro x hx
      exact (renameIndex f _ x (fun y hy => keep y (List.mem_eraseDups.mp hy) x hx)).symm

end Koto.UtilityBytes
