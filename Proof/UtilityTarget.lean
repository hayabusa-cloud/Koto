import Proof.Artifact
import Proof.RoleImage
import Proof.WasmBinary

/-! A completed utility passes its value through a statically known word of
    callbacks. The native calling convention numbers the distinct names
    in order of first use. Programmers choose the representation of the value. -/
namespace Koto.UtilityTarget

def bindings (word : List String) : List String := word.eraseDups

theorem distinct (word : List String) : (bindings word).Nodup := by
  cases word with
  | nil => exact .nil
  | cons r rest =>
    rw [bindings, List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct _⟩
termination_by word.length
decreasing_by
  have := List.length_filter_le (fun (s : String) => !(s == r)) rest
  simp only [List.length_cons]
  omega

def instructions (word : List String) : List Nat :=
  word.map ((bindings word).idxOf ·)

theorem decode (word : List String) :
    (instructions word).map (fun i => (bindings word)[i]?) = word.map some := by
  unfold instructions
  rw [List.map_map]
  apply List.map_congr_left
  intro role occurs
  have present : role ∈ bindings word := List.mem_eraseDups.mpr occurs
  have valid := List.idxOf_lt_length_of_mem present
  simp [List.getElem?_eq_getElem valid, List.getElem_idxOf valid]

theorem call_count (word : List String) : (instructions word).length = word.length := by
  simp [instructions]

def run (host : String → α → α) : List String → α → α
  | [], x => x
  | r :: rs, x => run host rs (host r x)

theorem run_append (host : String → α → α) (u v : List String) (x : α) :
    run host (u ++ v) x = run host v (run host u x) := by
  induction u generalizing x <;> simp_all [run]

private theorem records (word seen : List String) :
    run (fun r past => r :: past) word seen = word.reverse ++ seen := by
  induction word generalizing seen with
  | nil => rfl
  | cons r rest ih => simp [run,ih,List.append_assoc]

/-- A host that returns its reverse call history witnesses any difference
    in order or multiplicity between two straight-line implementations. -/
theorem word_iff (left right : List String) :
    (∀ f : String → List String → List String, run f left [] = run f right []) ↔ left = right := by
  constructor
  · intro all
    have h := all (fun r past => r :: past)
    simpa [records] using congrArg List.reverse h
  · rintro rfl f
    rfl

theorem run_agrees {f g : String → α → α} (word : List String) (x : α)
    (agree : ∀ r ∈ word, ∀ v, f r v = g r v) : run f word x = run g word x := by
  induction word generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [run,agree r (by simp) x]
    exact ih _ (fun s h => agree s (by simp [h]))

private theorem identity_run (word : List String) (x : α) :
    run (fun _ v => v) word x = x := by
  induction word <;> simp_all only [run]

private theorem visited (r : String) (word : List String) (x : Bool) :
    run (fun s v => if s = r then true else v) word x = true ↔ x = true ∨ r ∈ word := by
  induction word generalizing x with
  | nil => simp [run]
  | cons s rest ih =>
    simp only [run, ih, List.mem_cons]
    by_cases same : s = r
    · subst s; simp
    · simp [same,Ne.symm same]

/-- Every independent binding needed by the compiled word can be distinguished
    with a Boolean value, even when the same name occurs multiple times. -/
theorem least (keep : String → Prop) (word : List String) :
    (∀ f g : String → Bool → Bool, (∀ r, keep r → ∀ v, f r v = g r v) →
      run f word false = run g word false) ↔ ∀ r ∈ bindings word, keep r := by
  classical
  constructor
  · intro all r present
    by_cases kept : keep r
    · exact kept
    · have eq := all (fun _ v => v) (fun s v => if s = r then true else v) (by
        intro s hs v
        have diff : s ≠ r := fun e => kept (e ▸ hs)
        simp [diff])
      have seen := (visited r word false).mpr (Or.inr (List.mem_eraseDups.mp present))
      rw [identity_run,seen] at eq
      cases eq
  · intro kept f g same
    exact run_agrees word false (fun r h => same r (kept r (List.mem_eraseDups.mpr h)))

private def role (n : Nat) := "role" ++ toString n

private def value (n : Nat) := "value" ++ toString n

private def params (fixed : String) (rest : List String) :=
  String.intercalate ", " (fixed :: rest)

/-- Direct calls, optionally preceded by a counted block. Both parts
    share the same binding indices. An empty block needs no loop. -/
def text (ext : String) (n : Nat) (calls : List Nat) (counted : Option (List Nat) := none) :
    Except String String := do
  let slots := List.range n
  let countParam (ty : String) := if counted.isSome then ", " ++ ty else ""
  let loopCalls := counted.getD []
  let lines (ids : List Nat) (indent last : String) := String.join (ids.map fun i =>
    indent ++ "value = " ++ role i ++ "(value)" ++ last ++ "\n")
  let repeatLines (indent : String) := if loopCalls.isEmpty then "" else
    indent ++ "while (round > 0) {\n" ++ indent ++ "    --round;\n" ++
    lines loopCalls (indent ++ "    ") ";" ++ indent ++ "}\n"
  match ext with
  | "go" =>
    let args := params ("value T" ++ countParam "round uint32") (slots.map fun i => role i ++ " func(T) T")
    let loop := if loopCalls.isEmpty then "" else
      "\tfor range round {\n" ++ lines loopCalls "\t\t" "" ++ "\t}\n"
    return "// Code generated by Koto.\npackage endpoint\n\nfunc KotoApply[T any](" ++ args ++
      ") T {\n" ++ loop ++ lines calls "\t" "" ++ "\treturn value\n}\n"
  | "cs" =>
    let args := params ("T value" ++ countParam "uint round") (slots.map fun i => "System.Func<T, T> " ++ role i)
    return "public static class KotoUtility {\n    public static T KotoApply<T>(" ++ args ++
      ") {\n" ++ repeatLines "        " ++ lines calls "        " ";" ++ "        return value;\n    }\n}\n"
  | "ts" =>
    let args := params ("value: T" ++ countParam "round: number") (slots.map fun i => role i ++ ": (value: T) => T")
    let check := if counted.isSome then
      "    if ((round >>> 0) !== round) throw new RangeError('expected a uint32 round');\n" else ""
    return "export function KotoApply<T>(" ++ args ++ "): T {\n" ++ check ++ repeatLines "    " ++
      lines calls "    " ";" ++ "    return value;\n}\n"
  | "hpp" =>
    let types := params "class T" (slots.map fun i => "class R" ++ toString i)
    let args := params ("T value0" ++ countParam "std::uint32_t round")
      (slots.map fun i => "R" ++ toString i ++ "&& " ++ role i)
    let steps (ids : List Nat) (indent last : String) :=
      let count := ids.length
      String.join (ids.zipIdx.map fun (r,i) =>
        let statement := if i + 1 == count then last else "T " ++ value (i+1) ++ " = "
        indent ++ statement ++ role r ++ "(std::move(" ++ value i ++ "));\n")
    let loop := if loopCalls.isEmpty then "" else
      "    while (round > 0) {\n        --round;\n" ++ steps loopCalls "        " "value0 = " ++ "    }\n"
    let body := if calls.isEmpty then "    return value0;\n" else steps calls "    " "return "
    let header := if counted.isSome then "#include <cstdint>\n" else ""
    return "#pragma once\n" ++ header ++ "#include <utility>\n\nnamespace koto {\ntemplate<" ++ types ++
      ">\nstatic inline T KotoApply(" ++ args ++ ") {\n" ++ loop ++ body ++ "}\n}\n"
  | _ => throw "select .go, .hpp, .cs, .ts or .wasm"

namespace Wasm

def importEntry (i : Nat) : List UInt8 :=
  WasmBinary.name "roles" ++ WasmBinary.name (role i) ++ [0,0]

def body (calls : List Nat) : List UInt8 :=
  [0,0x20,0] ++ calls.flatMap (fun i => 0x10 :: WasmBinary.uleb i) ++ [0x0b]

def sections (n : Nat) (calls : List Nat) : List (UInt8 × List UInt8) :=
  let imports := WasmBinary.uleb n ++ (List.range n).flatMap importEntry
  let exportFn := [1] ++ WasmBinary.name "KotoApply" ++ [0] ++ WasmBinary.uleb n
  [(1,[1,0x60,1,0x6f,1,0x6f]),(2,imports),(3,[1,0]),(7,exportFn),
    (10,1 :: WasmBinary.sized (body calls))]

end Wasm

/-- One externref parameter and result. The code uses only local.get, call
    and end. The encoded function indices refer to imports in binding order. -/
def wasm (n : Nat) (calls : List Nat) : Except String ByteArray :=
  let sections := Wasm.sections n calls
  if n < 2^32 && sections.all (fun s => s.2.length < 2^32) then
    let bytes : List UInt8 := [0,0x61,0x73,0x6d,1,0,0,0] ++
      sections.flatMap (fun (id,data) => WasmBinary.sectionBytes id data)
    .ok ⟨bytes.toArray⟩
  else .error "utility exceeds WebAssembly u32 encoding"

def render (ext : String) (word : List String) : Except String ByteArray := do
  let n := (bindings word).length
  let calls := instructions word
  if ext == "wasm" then wasm n calls else return (← text ext n calls).toUTF8

open RecursiveFunctions.Usage (Source)
open RecursiveFunctions.Usage

def save (path : String) (word : List String) : IO UInt32 := do
  let bytes ← IO.ofExcept (render ((System.FilePath.mk path).extension.getD "") word)
  Koto.Artifact.writeBytes path bytes
  return 0

def replayIdentity (original : ByteArray) (s : Source) (fuel : Nat)
    (_ : (Identity.specialization s fuel).isSome = true) (args : List String) : IO UInt32 := do
  let [input,output] := args | throw <| IO.userError "supply the source and output paths"
  Identity.checkSource input original s
  save output []

def replayRoles (original : ByteArray) (names : List String) (s : Source) (fuel : Nat)
    (_ : Roles.admitted names s fuel false = true) (args : List String) : IO UInt32 := do
  let [input,output] := args | throw <| IO.userError "supply the source and output paths"
  Roles.checkSource input original names s
  save output (Roles.protocol names s fuel)

end Koto.UtilityTarget
