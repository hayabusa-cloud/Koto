import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import Std.Data.TreeMap.Raw.WF

/-! Keep all members of each JSON object until we know that building the
    lookup table preserved every occurrence. -/
namespace Koto.ReplayJSON
open Lean (Json)
open Std.TreeMap (Raw)

def object (fields : List (String × Json)) : Except String Json :=
  let table := Raw.ofList fields compare
  if table.size = fields.length then .ok (.obj table)
  else .error "duplicate field in JSON object"

private theorem size_iff (fields : List (String × Json)) :
    (Raw.ofList fields compare).size = fields.length ↔ (fields.map Prod.fst).Nodup := by
  suffices ∀ xs : List (String × Json), (Raw.ofList xs.reverse compare).size = xs.reverse.length ↔
      (xs.reverse.map Prod.fst).Nodup from by simpa using this fields.reverse
  intro xs
  induction xs with
  | nil => simp
  | cons field xs ih =>
    obtain ⟨name, value⟩ := field
    rw [List.reverse_cons, Raw.ofList_eq_insertMany_empty, Raw.insertMany_append,
        Raw.insertMany_list_singleton, ← Raw.ofList_eq_insertMany_empty,
        Raw.size_insert Raw.WF.ofList, Raw.contains_ofList]
    have bound := Raw.size_ofList_le (l := xs.reverse) (cmp := compare)
    have last (names : List String) :
        (names ++ [name]).Nodup ↔ names.Nodup ∧ name ∉ names := by
      simp [List.nodup_append]
      grind
    simp only [List.contains_iff_mem, List.length_append, List.length_singleton, List.map_append,
      List.map_cons, List.map_nil, last]
    split
    next present =>
      simp only [present, not_true, and_false, iff_false]
      exact Nat.ne_of_lt (Nat.lt_succ_of_le bound)
    next fresh =>
      simp only [Nat.add_right_cancel_iff, ih, fresh, not_false_eq_true, and_true]

/-- An object is accepted exactly when its decoded names are distinct.
    On success it has Lean's usual JSON representation. -/
theorem object_iff {fields : List (String × Json)} {j : Json} :
    object fields = .ok j ↔ (fields.map Prod.fst).Nodup ∧ j = Json.mkObj fields := by
  simp only [object, size_iff, Json.mkObj]
  split <;> simp_all [eq_comm]

/-- Every occurrence in an accepted object can be read back with its original value. -/
theorem lookup {fields : List (String × Json)} {j v : Json} {name : String}
    (ok : object fields = .ok j) (member : (name, v) ∈ fields) :
    j.getObjVal? name = .ok v := by
  obtain ⟨distinct, rfl⟩ := object_iff.mp ok
  have keys : fields.Pairwise (fun a b => ¬compare a.1 b.1 = .eq) := by
    simpa only [List.Nodup, List.pairwise_map, Std.LawfulEqOrd.compare_eq_iff_eq] using distinct
  have hit := Raw.getElem?_ofList_of_mem (k' := name) (by simp) keys member
  simp [Json.mkObj, Json.getObjVal?, Raw.get?_eq_getElem?, hit]
  rfl

open Std.Internal.Parsec Std.Internal.Parsec.String

private def items (stop : Char) (item : Parser α) : Parser (Array α) := do
  skip
  ws
  let mut xs := #[]
  if (← peek!) != stop then
    repeat
      xs := xs.push (← item)
      if (← peek!) != ',' then break
      skip
      ws
  skipString (String.singleton stop)
  ws
  return xs

private partial def value (field : String → String) : Parser Json := do
  match ← peek! with
  | '[' => return .arr (← items ']' (value field))
  | '{' =>
    let fields ← items '}' do
      skipString "\""
      let key ← Json.Parser.str
      ws
      skipString ":"
      ws
      return (field key, ← value field)
    match object fields.toList with
    | .ok j => return j
    | .error msg => fail msg
  | _ => Json.Parser.anyCore

-- Lean's string parser replaces unpaired surrogates with U+FFFD. Check the
-- original escapes before that substitution can merge two distinct names.
private def checkEscapes : Parser Unit := do
  repeat
    if ← isEof then break
    if (← any) != '\\' then continue
    if (← any) != 'u' then continue
    let mut code : UInt16 := 0
    for _ in [:4] do
      code := code * 16 + (← Json.Parser.hexChar)
    if 0xD800 ≤ code && code < 0xE000 then
      if code ≥ 0xDC00 then fail "unpaired low surrogate"
      discard <| attempt (Json.Parser.finishSurrogatePair code) <|> fail "unpaired high surrogate"

private def read (field : String → String) (text : String) : Except String Json := do
  if text.contains "\\u" then Parser.run checkEscapes text
  Parser.run (ws *> value field <* eof) text

/-- Preserve exact names, including user-supplied map keys. -/
def parse (text : String) : Except String Json := read id text

-- Go matches the lowercase ASCII field names of these records by simple
-- case folding, preserving separators. Only long s and the Kelvin sign
-- fold to ASCII from outside ASCII.
private def fieldName (key : String) : String :=
  key.map fun
  | '\u017f' => 's'
  | '\u212a' => 'k'
  | c => c.toLower

/-- Match record fields before checking uniqueness. Use only when every
    object in the document is a record with fixed field names. -/
def parseRecords (text : String) : Except String Json := read fieldName text

/-- Match just the outer fields, leaving keys in nested maps exact. -/
def record (o : Json) : Except String Json := do
  object ((← o.getObj?).toList.map fun (k,v) => (fieldName k,v))

/-- The linker joins a relative reference to the manifest directory before
    opening the file. A canceled directory need not exist. Absolute references
    go directly to the filesystem, including any symbolic links. -/
def inputPath (manifest : System.FilePath) (name : String) : System.FilePath := Id.run do
  let ref := System.FilePath.mk name
  if ref.isAbsolute then return ref
  let path := (manifest.parent.getD ".") / ref
  let (root, parts) := path.components.splitAt (if path.isAbsolute then 1 else 0)
  let mut kept : List String := []
  for part in parts do
    match part, kept with
    | "", _ | ".", _ => continue
    | "..", [] => if root.isEmpty then kept := [".."]
    | "..", ".." :: _ => kept := ".." :: kept
    | "..", _ :: rest => kept := rest
    | _, _ => kept := part :: kept
  if kept.isEmpty then return System.mkFilePath (root ++ [if root.isEmpty then "." else ""])
  return System.mkFilePath (root ++ kept.reverse)

end Koto.ReplayJSON
