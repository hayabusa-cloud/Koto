import Proof.Artifact
import Proof.PortNative
import Proof.PortExchange
import Proof.WasmBinary

/-! Callers inspect one offer and commit it once. The static program is
    compiled into the methods. Only the address and input registers vary. -/
namespace Koto.Port.Target

def opcode : Op → Nat
  | .ret .. => 0 | .send .. => 1 | .recv .. => 2 | .close => 3
  | .release .. => 4 | .acquire .. => 5 | .delegate .. => 6 | .accept .. => 7

def slot : Op → Nat
  | .send _ _ (some r) _ | .recv _ _ (some r) | .release r
  | .acquire r | .delegate r | .accept r => r.name+1
  | _ => 0

def size : Op → Nat
  | .ret n _ | .recv _ n _ | .send _ n _ _ => n
  | _ => 0

def fields (a : Op) : List Word :=
  [.lit (opcode a), .lit (slot a), .lit (size a),
    match a with | .send _ _ _ e | .ret _ e => e | _ => .lit 0]

def names := ["KotoOffer", "KotoSlot", "KotoSize", "KotoValue"]

abbrev Address := Op × Nat

def offsets (p : Interface) := p.code.zipIdx

def reg (p : Interface) (pc : Nat) := registers (p.code.take pc)

/-- Number of initialized registers required to evaluate the word, even
    when the target evaluates both arms of a choice. -/
def required : Word → Nat
  | .lit _ => 0
  | .input i => i + 1
  | .offset _ x | .field _ _ x | .payload _ _ x => required x
  | .pair _ x y => max (required x) (required y)
  | .choose _ x a b => max (required x) (max (required a) (required b))

private theorem valid_reads {sizes : List Nat} {w : Word} (ok : w.valid sizes) :
    required w ≤ sizes.length := by
  induction w with
  | lit => exact Nat.zero_le _
  | input i =>
    by_cases h : i < sizes.length
    · exact h
    · simp [Word.valid, Word.width, List.getElem?_eq_none (Nat.le_of_not_gt h)] at ok
  | offset _ _ ih | payload _ _ _ ih =>
    rw [Word.valid] at ok
    exact ih (Bool.and_eq_true_iff.mp ok).2
  | field _ _ _ ih =>
    rw [Word.valid] at ok
    exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  | pair _ _ _ left right =>
    rw [Word.valid] at ok
    simp only [Bool.and_eq_true] at ok
    exact Nat.max_le.mpr ⟨left ok.2.1.2, right ok.2.2⟩
  | choose _ _ _ _ test left right =>
    rw [Word.valid] at ok
    simp only [Bool.and_eq_true] at ok
    exact Nat.max_le.mpr ⟨test ok.2.1.1, Nat.max_le.mpr ⟨left ok.2.1.2, right ok.2.2⟩⟩

private theorem prefix_reads {c : Context} {before after : List Op} {a : Op}
    (ok : checked c (before ++ a :: after)) :
    ∀ w ∈ fields a, required w ≤ c.sizes.length + registers before := by
  induction before generalizing c with
  | nil =>
    cases a <;> simp [fields, required, registers] <;>
      simp only [List.nil_append, checked, Bool.and_eq_true] at ok
    · exact valid_reads ok.1.1.2
    · exact valid_reads ok.1.2
  | cons op rest ih =>
    cases op <;> simp only [List.cons_append, checked, Bool.and_eq_true] at ok
    case ret => simp at ok
    all_goals simpa [registers, List.filter_cons, reads, Nat.add_assoc, Nat.add_comm 1] using ih ok.2

/-- Every offered field reads only earlier receives. A receive defines
    the next logical register, independently of its physical cell. -/
theorem register_bounds {p : Interface} {before after : List Op} {a : Op}
    (valid : p.valid) (atOp : p.code = before ++ a :: after) :
    (∀ w ∈ fields a, required w ≤ reg p before.length) ∧
    reg p before.length + (if reads a then 1 else 0) ≤ registers p.code := by
  have ok := (Bool.and_eq_true_iff.mp valid).2
  rw [atOp] at ok
  simp only [reg, atOp, List.take_left]
  constructor
  · simpa using prefix_reads (before := before) ok
  · cases h : reads a <;> simp [registers, h]

private theorem below_required {w : Word} {i : Nat} (h : i ∈ w.inputs) :
    i < required w := by
  induction w <;> simp [Word.inputs,required] at * <;> grind

private theorem operand {a : Op} {w : Word} {i : Nat}
    (field : w ∈ fields a) (h : i ∈ w.inputs) : i ∈ a.inputs := by
  cases a <;> simp [fields] at field <;> rcases field with rfl | rfl | rfl | rfl <;>
    simp [Op.inputs,Word.inputs] at * <;> assumption

/-- At every accepted history, including moves and waits, the static address
    selects the right store and all four offer fields read the same ranks. -/
theorem compact {p : Interface} {l : Layout} {loans es d}
    (valid : p.valid) (ok : l.valid p.code) (h : run loans (start p) es = some d) :
    ∃ m before, l.play (l.initial p) (attempts es) = some m ∧
      p.code = before ++ d.rest ∧ m.rest = d.rest ∧ m.n = reg p before.length ∧
      m.bank.length = l.width ∧
      ∀ a xs, d.rest = a :: xs → ∀ w ∈ fields a,
        (∀ i ∈ w.inputs, l.addr i < l.width) ∧ (w.rename l.addr).eval m.bank = w.eval d.data := by
  obtain ⟨m,ran,rep⟩ := Layout.replay ok h
  obtain ⟨before,code,len⟩ := address (direct h)
  change p.code = before ++ d.rest at code
  change 0 + registers before = d.data.length at len
  rw [Nat.zero_add] at len
  have count : reg p before.length = d.data.length := by
    rw [reg,code,List.take_left,len]
  refine ⟨m,before,ran,code,rep.rest,rep.count.trans count.symm,rep.size,?_⟩
  intro a xs pos w field
  rw [pos] at code
  have bound := (register_bounds valid code).1 w field
  rw [count] at bound
  have earlier (i) (hi : i ∈ w.inputs) := Nat.lt_of_lt_of_le (below_required hi) bound
  have same (i) (hi : i ∈ w.inputs) : m.bank[l.addr i]? = d.data[i]? := by
    apply rep.agree
    · rw [rep.count]
      exact earlier i hi
    · rw [rep.rest]
      change i ∈ d.rest.flatMap Op.inputs
      rw [pos]
      exact List.mem_append_left _ (operand field hi)
  refine ⟨?_,Word.eval_rename same⟩
  intro i hi
  rw [← rep.size]
  have eq := (same i hi).trans (List.getElem?_eq_getElem (earlier i hi))
  exact (List.getElem?_eq_some_iff.mp eq).choose

def Layout.field (l : Layout) (op : Op) (k : Nat) :=
  ((fields op)[k]?.getD (.lit 0)).rename l.addr

def invalid := 4294967295

/-- External role numbers start at one. Local operations have no peer. -/
def peerCode : Option Nat → Nat
  | none => 0
  | some j => j+1

def routing (i : Nat) (plan : List Beat) :=
  (Native.rows i plan).map fun row => peerCode row.2

theorem routeAt {p : Interface} {i : Nat} {plan : List Beat}
    (proj : project i plan = p.code)
    {l es d a rest} (h : run l (start p) es = some d) (next : d.rest = a :: rest) :
    ∃ j, (Native.rows i plan)[p.code.length - d.rest.length]? = some (a,j) ∧
      (routing i plan)[p.code.length - d.rest.length]? = some (peerCode j) := by
  obtain ⟨j,atRow⟩ := Native.rowAt proj h next
  exact ⟨j,atRow,by simp [routing,atRow]⟩

/-- The peer guard precedes even the check for a malformed payload. -/
def checked (expected supplied : Nat) (m : Direct) (r : Reply) : Option Direct :=
  if supplied = expected then invoke m r else some m

theorem specialize (expected supplied : Option Nat) (m : Direct) (r : Reply) :
    checked (peerCode expected) (peerCode supplied) m r =
      if supplied = expected then invoke m r else some m := by
  cases expected <;> cases supplied <;> simp [checked,peerCode]

def checkedAt (pc position expected supplied : Nat) (m : Direct) (r : Reply) : Option Direct :=
  if position = pc then checked expected supplied m r else some m

theorem position_guard (pc position : Nat) (expected supplied : Option Nat) (m : Direct) (r : Reply) :
    checkedAt pc position (peerCode expected) (peerCode supplied) m r =
      if (position,supplied) = (pc,expected) then invoke m r else some m := by
  by_cases eq : position = pc <;> simp [checkedAt,specialize,eq]

/-- Local instructions cannot be committed by a network completion.
    The reserved value is also the fallback on a poisoned endpoint. -/
def checkedExchange (tag : Option Nat) (received expected supplied : Nat) (m : Direct) (r : Reply) :=
  if received ≠ invalid ∧ received = tag.getD invalid then checked expected supplied m r else some m

theorem exchange_guard (tag : Option Nat) (received : Nat) (expected supplied : Option Nat)
    (m : Direct) (r : Reply) (fits : ∀ n ∈ tag, n < invalid) :
    checkedExchange tag received (peerCode expected) (peerCode supplied) m r =
      if tag = some received ∧ supplied = expected then invoke m r else some m := by
  cases tag with
  | none => simp [checkedExchange]
  | some n =>
    have ne := Nat.ne_of_lt (fits n rfl)
    by_cases eq : received = n
    · subst received
      simp [checkedExchange,ne,specialize]
    · simp [checkedExchange,eq,Ne.symm eq]

namespace Text

def pc (t : String) := if t == "go" then "s.pc" else if t == "ts" then "this.pc" else "pc"
def cell (t : String) (i : Nat) :=
  (if t == "go" then "s." else if t == "ts" then "this." else "") ++ "data[" ++ toString i ++ "]"

def lit (t : String) (n : Nat) :=
  if t == "go" then "uint32(" ++ toString n ++ ")"
  else if t == "ts" then toString n else toString n ++ "u"

def word (t : String) : Word → String
  -- compact covers reads in both arms. Stores use the bare cell.
  | .input i => cell t i ++ (if t == "ts" then "!" else "")
  | .lit n => lit t n
  | .offset n x => "(" ++ lit t n ++ " + " ++ word t x ++ ")"
  | .pair n x y => "(" ++ word t x ++ " * " ++ lit t n ++ " + " ++ word t y ++ ")"
  | .field n m x =>
    let q := "(" ++ word t x ++ " / " ++ lit t n ++ ")"
    "(" ++ (if t == "ts" then "Math.floor" else "") ++ q ++ " % " ++ lit t m ++ ")"
  | .payload n m x =>
    (if t == "ts" then "this." else "") ++ "kotoSub(" ++ word t x ++ ", " ++ lit t n ++ ", " ++ lit t m ++ ")"
  | .choose n x a b =>
    (if t == "ts" then "this." else "") ++ "kotoPick(" ++ word t x ++ ", " ++ lit t n ++ ", " ++
      word t a ++ ", " ++ word t b ++ ")"

def fn (t name : String) (params : List String) (body : String) (helper := false) :=
  let args := String.intercalate ", " <| params.map fun p =>
    match t with
    | "go" => p ++ " uint32"
    | "ts" => p ++ ": number"
    | "cs" => "uint " ++ p
    | _ => if p.isEmpty then "std::uint32_t" else "std::uint32_t " ++ p
  let method := name ++ "(" ++ args ++ ")"
  let head := match t with
    | "go" => (if helper then "func " else "func (s *Endpoint) ") ++ method ++ " uint32"
    | "ts" => method ++ ": number"
    | "cs" => (if helper then "private static " else "public ") ++ "uint " ++ method
    | _ => "std::uint32_t " ++ method
  head ++ " {\n" ++ body ++ "}\n"

def dispatch (t : String) (p : Interface) (branch : Address → String) (fallback : Nat) :=
  "    switch " ++ (if t == "go" then pc t else "(" ++ pc t ++ ")") ++ " {\n" ++
  String.join ((offsets p).map fun a => "    case " ++ toString a.2 ++ ": " ++ branch a ++ "\n") ++
  "    }\n    return " ++ toString fallback ++ ";\n"

def commit (t : String) (p : Interface) (l : Layout) (a : Address) :=
  let (op,i) := a
  let store := match op with
    | .recv _ n _ =>
      let bad := (if t == "ts" then "(reply >>> 0) !== reply || " else "") ++ "reply >= " ++ lit t n
      let dest := l.addr (reg p i)
      "if (" ++ bad ++ ") { " ++ pc t ++ " = " ++ lit t invalid ++ "; return 0; }; " ++
        (if dest < l.width then cell t dest ++ " = reply; " else "")
    | _ => ""
  if calls op == 0 then "return 0;" else store ++ pc t ++ " = " ++ toString (i+1) ++ "; return 1;"

def render (t : String) (p : Interface) (l : Layout) (routes : Option (List Nat) := none)
    (tags : List (Option Nat) := []) (pkg := "koto") : String :=
  let count := l.width
  let bank := if count == 0 then "" else
    match t with
    | "go" => s!"    data [{count}]uint32\n"
    | "ts" => s!"private data = new Uint32Array({count});\n"
    | "cs" => s!"private readonly uint[] data = new uint[{count}];\n"
    | _ => s!"    std::array<std::uint32_t, {count}> data\{};\n"
  -- Each translation unit can contain a different definition of Endpoint.
  let (first,last) := match t with
    | "go" => ("package " ++ pkg ++ "\n\ntype Endpoint struct {\n    pc uint32\n" ++ bank ++ "}\n\n","")
    | "ts" => ("export class Endpoint {\nprivate pc = 0;\n" ++ bank,"}\n")
    | "cs" => ("public sealed class Endpoint {\nprivate uint pc;\n" ++ bank,"}\n")
    | _ => ("#pragma once\n#include <array>\n#include <cstdint>\nnamespace koto {\nnamespace {\nclass Endpoint {\n    std::uint32_t pc{};\n" ++ bank ++ "public:\n","};\n}\n}\n")
  let reply := match t, registers p.code with
    | "hpp", 0 => ""
    | "ts", 0 => "_reply"
    | _, _ => "reply"
  let helpers :=
    fn t "kotoSub" ["v","n","m"] "    if (v < n) { return 0; };\n    return (v - n) % m;\n" true ++
    fn t "kotoPick" ["v","n","x","y"] "    if (v < n) { return x; };\n    return y;\n" true
  let (peer,params,branch) := match routes with
    | none => ("", [reply], commit t p l)
    | some rs =>
      let id := fun (a : Address) => lit t (rs[a.2]?.getD invalid)
      let get := fn t "KotoPeer" [] (dispatch t p (fun a => "return " ++ id a ++ ";") invalid)
      let ne := if t == "ts" then " !== " else " != "
      (get, ["peer",reply], fun a =>
        "if (peer" ++ ne ++ id a ++ ") { return 0; }; " ++ commit t p l a)
  let receiver := if t == "go" then "s." else if t == "ts" then "this." else ""
  let ne := if t == "ts" then " !== " else " != "
  let guarded := fun method arg test => fn t method [arg,"peer","reply"]
      ("    if (" ++ test ++ ") { return 0; };\n    return " ++ receiver ++
       "KotoCommit(peer, reply);\n")
  let atPosition := if routes.isSome then
    guarded "KotoCommitAt" "position" ("position" ++ ne ++ pc t) else ""
  let tagged := if tags.isEmpty then "" else
    fn t "KotoExchange" [] (dispatch t p (fun a =>
      "return " ++ lit t (tags[a.2]?.join.getD invalid) ++ ";") invalid) ++
    guarded "KotoCommitExchange" "exchange"
      ("exchange == " ++ lit t invalid ++ " || exchange" ++ ne ++ receiver ++ "KotoExchange()")
  first ++ helpers ++ fn t "KotoPosition" [] ("    return " ++ pc t ++ ";\n") ++
    String.join (names.zipIdx.map fun (name,k) => fn t name []
      (dispatch t p (fun (op,_) => "return " ++ word t (l.field op k) ++ ";") invalid)) ++
    peer ++ fn t "KotoCommit" params (dispatch t p branch 0) ++ atPosition ++ tagged ++ last

end Text

namespace Wasm
open WasmBinary

-- A fixed five-byte signed LEB preserves the bit pattern above 2^31.
def const32 (n : Nat) : List UInt8 :=
  0x41 :: ((List.range 4).map fun i => (128 + (n / 128^i) % 128).toUInt8) ++
    [(n / 128^4 + (if n < 2^31 then 0 else 112)).toUInt8]

def word : Word → List UInt8
  | .lit n => const32 n
  | .input i => 0x23 :: uleb (i+1)
  | .offset n v => word v ++ const32 n ++ [0x6a]
  | .pair n a b => word a ++ const32 n ++ [0x6c] ++ word b ++ [0x6a]
  | .field n m v => word v ++ const32 n ++ [0x6e] ++ const32 m ++ [0x70]
  | .payload n m v =>
    word v ++ [0x22,0] ++ const32 n ++ [0x6b] ++ const32 m ++ [0x70,0x41,0,0x20,0] ++
      const32 n ++ [0x4f,0x1b]
  | .choose n v a b => word a ++ word b ++ word v ++ const32 n ++ [0x49,0x1b]

def body (code : List UInt8) := sized ([1,1,0x7f] ++ code ++ [0x0b])
def dispatch (p : Interface) (branch : Address → List UInt8) (fallback : Nat) :=
  body ((offsets p).flatMap (fun (op,i) =>
    [0x23,0] ++ const32 i ++ [0x46,0x04,0x40] ++ branch (op,i) ++ [0x0f,0x0b]) ++ const32 fallback)

def commit (p : Interface) (l : Layout) (reply : UInt8) (a : Address) : List UInt8 :=
  let (op,i) := a
  let store := match op with
    | .recv _ n _ =>
      let dest := l.addr (reg p i)
      [0x20,reply] ++ const32 n ++ [0x4f,0x04,0x40] ++ const32 invalid ++
        [0x24,0,0x41,0,0x0f,0x0b] ++
        (if dest < l.width then [0x20,reply,0x24] ++ uleb (dest+1) else [])
    | _ => []
  if calls op == 0 then const32 0 else store ++ const32 (i+1) ++ [0x24,0,0x41,1]

def render (p : Interface) (l : Layout) (routes : Option (List Nat) := none)
    (tags : List (Option Nat) := []) : ByteArray :=
  let (extra,peer,branch) := match routes with
    | none => ([], [], commit p l 0)
    | some rs =>
      let id := fun (a : Address) => const32 (rs[a.2]?.getD invalid)
      (["KotoPeer"], dispatch p id invalid, fun a =>
        [0x20,0] ++ id a ++ [0x47,0x04,0x40,0x41,0,0x0f,0x0b] ++ commit p l 1 a)
  let base := ["KotoPosition"] ++ names ++ extra
  let gettersNames := base ++ if tags.isEmpty then [] else ["KotoExchange"]
  let guards := (if routes.isSome then ["KotoCommitAt"] else []) ++
    if tags.isEmpty then [] else ["KotoCommitExchange"]
  let methods := gettersNames ++ ["KotoCommit"] ++ guards
  let guardType := if routes.isSome then [0x60,3,0x7f,0x7f,0x7f,1,0x7f] else []
  let guarded := fun test => body (test ++ [0x04,0x40,0x41,0,0x0f,0x0b,
                                            0x20,1,0x20,2,0x10] ++ uleb gettersNames.length)
  let positionGuard := if routes.isSome then guarded [0x20,0,0x23,0,0x47] else []
  let tagGetter := if tags.isEmpty then [] else
    dispatch p (fun a => const32 (tags[a.2]?.join.getD invalid)) invalid
  -- Reject the sentinel or a mismatch with the KotoExchange getter.
  let tagGuard := if tags.isEmpty then [] else
    guarded ([0x20,0] ++ const32 invalid ++ [0x46,0x20,0,0x10] ++ uleb base.length ++ [0x47,0x72])
  let arity := if routes.isSome then 2 else 1
  let n := uleb methods.length
  let entries := methods.zipIdx.flatMap fun (n,i) => name n ++ [0] ++ uleb i
  let count := l.width + 1
  let globals : List UInt8 := (List.replicate count [0x7f,1,0x41,0,0x0b]).flatten
  let getters := names.zipIdx.flatMap fun (_,k) =>
    dispatch p (fun (op,_) => word (l.field op k)) invalid
  let binary : List UInt8 := [0,97,115,109,1,0,0,0] ++
    sectionBytes 1 ([if routes.isSome then 3 else 2,0x60,0,1,0x7f,0x60] ++
      uleb arity ++ List.replicate arity 0x7f ++ [1,0x7f] ++ guardType) ++
    sectionBytes 3 (n ++ List.replicate gettersNames.length 0 ++ [1] ++ List.replicate guards.length 2) ++
    sectionBytes 6 (uleb count ++ globals) ++
    sectionBytes 7 (n ++ entries) ++
    sectionBytes 10 (n ++ body [0x23,0] ++ getters ++ peer ++ tagGetter ++
      dispatch p branch 0 ++ positionGuard ++ tagGuard)
  ⟨binary.toArray⟩
end Wasm

def write (p : Interface) (l : Layout) (out : System.FilePath)
    (routes : Option (List Nat) := none) (tags : List (Option Nat) := []) (pkg := "koto") : IO Unit := do
  unless p.valid do throw <| IO.userError "invalid protocol"
  unless l.valid p.code do throw <| IO.userError "invalid protocol storage"
  if let some rs := routes then
    unless rs.length == p.code.length && rs.all (· < invalid) do
      throw <| IO.userError "invalid protocol routing"
  unless tags.isEmpty do
    let some rs := routes | throw <| IO.userError "missing protocol routing"
    unless tags.length == rs.length && (tags.zip rs).all (fun (tag,peer) =>
        tag.isSome == (peer != 0) && tag.all (· < invalid)) do
      throw <| IO.userError "invalid protocol exchanges"
  match out.extension with
  | some "wasm" => Koto.Artifact.writeBytes out (Wasm.render p l routes tags)
  | some t =>
    unless ["go","hpp","cs","ts"].contains t do throw <| IO.userError "unknown target"
    Koto.Artifact.writeText out (Text.render t p l routes tags pkg)
  | none => throw <| IO.userError "missing target extension"

end Koto.Port.Target
