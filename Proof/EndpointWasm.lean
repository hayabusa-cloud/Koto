import Proof.EndpointABI

/-! The emitted Wasm fragment has two pure functions, one private page,
    and tail-position if expressions with one i32 result. The decoder
    reads both bodies and the active segment from the module. -/
namespace Koto.EndpointWasm
open EndpointABI EndpointTarget EndpointRender UtilityBytes

inductive Op where
  | get (i : Nat)
  | const (n : Nat)
  | load (offset : Nat)
  | less | mul | add | select
  deriving Repr, DecidableEq

inductive Code where
  | done
  | step (op : Op) (rest : Code)
  | branch (yes no : Code)
  deriving Repr, DecidableEq

/-- Single-byte local indices, signed constants and load offsets suffice
    for both exports. Each successful read consumes its terminator. -/
def parse : Nat → UInt8 → Bytes → Option (Code × Bytes)
  | 0, _, _ => none
  | n+1, stop, bytes => do
    let more := fun op rest => (parse n stop rest).map fun (k,t) => (Code.step op k,t)
    match bytes with
    | 0x20 :: i :: t => guard (i < 128); more (.get i.toNat) t
    | 0x41 :: k :: t =>
      guard (k < 128)
      more (.const (if k < 64 then k.toNat else 2^32 - 128 + k.toNat)) t
    | 0x28 :: 2 :: k :: t => guard (k < 128); more (.load k.toNat) t
    | 0x49 :: t => more .less t
    | 0x6c :: t => more .mul t
    | 0x6a :: t => more .add t
    | 0x1b :: t => more .select t
    | 0x04 :: 0x7f :: t =>
      let (yes,a) ← parse n 0x05 t
      let (no,b :: tail) ← parse n 0x0b a | none
      guard (b = stop)
      return (.branch yes no,tail)
    | b :: t => guard (b = stop); return (.done,t)
    | [] => none

def functionCode (bytes : Bytes) : Option Code := do
  let 0 :: body := bytes | none
  let (code,[]) ← parse 20 0x0b body | none
  return code

def functions : Bytes → Option (Code × Code)
  | 2 :: rest => do
    let (a,tail) ← sized rest
    let (b,[]) ← sized tail | none
    return (← functionCode a, ← functionCode b)
  | _ => none

structure Instance where
  offer : Code
  next : Code
  data : Bytes

def fields : List Bytes → Option Instance
  | [types,funcs,mem,exports,code,1 :: 0 :: 0x41 :: 0 :: 0x0b :: payload] => do
    guard (types = [2,0x60,1,0x7f,1,0x7f,0x60,3,0x7f,0x7f,0x7f,1,0x7f])
    guard (funcs = [2,0,1])
    guard (mem = [1,1,1,1])
    guard (exports = [2,9] ++ "KotoOffer".toUTF8.data.toList ++ [0,0,8] ++
      "KotoNext".toUTF8.data.toList ++ [0,1])
    let (a,b) ← functions code
    let (data,[]) ← sized payload | none
    guard (data.length ≤ 65536)
    return ⟨a,b,data⟩
  | _ => none

def decode (bytes : ByteArray) : Option Instance := do
  let 0 :: 97 :: 115 :: 109 :: 1 :: 0 :: 0 :: 0 :: rest := bytes.data.toList | none
  fields (← readSections [1,3,5,7,10,11] rest)

def load (data : Bytes) (addr : Nat) : Option Nat :=
  (EndpointMemory.word (data.drop addr)).map Prod.fst

/-- The top of the operand stack is on the left. An unsuccessful read or
    malformed stack has no result. Branch bodies start with an empty stack. -/
def eval (data : Bytes) (args : List Nat) : Code → List Nat → Option Result
  | .done, [x] => some (x,[])
  | .step (.get i) k, s => args[i]?.bind fun v => eval data args k (v :: s)
  | .step (.const n) k, s => eval data args k (n :: s)
  | .step (.load off) k, a :: s => do
    let v ← load data (a+off)
    let (r,reads) ← eval data args k (v :: s)
    return (r,(a+off) :: reads)
  | .step .mul k, b :: a :: s => eval data args k (a*b % 2^32 :: s)
  | .step .add k, b :: a :: s => eval data args k ((a+b) % 2^32 :: s)
  | .step .less k, b :: a :: s => eval data args k ((if a < b then 1 else 0) :: s)
  | .step .select k, c :: b :: a :: s => eval data args k ((if c = 0 then b else a) :: s)
  | .branch y n, [c] => if c = 0 then eval data args n [] else eval data args y []
  | _, _ => none

def Instance.call (m : Instance) (pc : Nat) : Call → Option Result
  | .offer => eval m.data [pc] m.offer []
  | .next c b => eval m.data [pc,c,b] m.next []

private def guarded (body : Code) : Code :=
  .step (.get 0) (.step (.const 0) (.step (.load 0) (.step .less
    (.branch body (.step (.const invalid) .done)))))

private def address (tail : Code) : Code := .step (.get 0) (.step (.const 12) (.step .mul tail))

private def offerCode := guarded (address (.step (.load 4) .done))

private def nextCode := guarded (.step (.get 1) (.branch
  (address (.step (.const 4) (.step (.const 8) (.step (.get 2) (.step .select
    (.step .add (.step (.load 4) .done))))))) (.step (.get 0) .done)))

private theorem parsed : functions bodies = some (offerCode,nextCode) := by decide +kernel

private def compiled (rs : List Row) : Instance :=
  ⟨offerCode,nextCode,memory rs⟩

private theorem export_names :
    [2] ++ WasmBinary.name "KotoOffer" ++ [0,0] ++ WasmBinary.name "KotoNext" ++ [0,1] =
    [2,9] ++ "KotoOffer".toUTF8.data.toList ++ [0,0,8] ++ "KotoNext".toUTF8.data.toList ++ [0,1] :=
  by decide +kernel

private theorem init (rs : List Row) (fit : fits rs = true) :
    fields ((sections (memory rs)).map Prod.snd) = some (compiled rs) := by
  have := table_bounds fit
  have len : (memory rs).length < 65536 := by rw [EndpointMemory.size]; omega
  have pages1 : pages (memory rs) = 1 := by unfold pages; rw [EndpointMemory.size]; omega
  have data := sized_write (memory rs) [] (by omega)
  rw [List.append_nil] at data
  have small : (memory rs).length ≤ 65536 := by omega
  simp only [sections,List.map_cons,List.map_nil,pages1,export_names]
  simp [fields,guard,parsed,show WasmBinary.uleb 1 = [1] by decide +kernel, data,small,compiled]

private theorem init_bytes (bytes : Bytes) :
    decode ⟨([0,97,115,109,1,0,0,0] ++ bytes).toArray⟩ =
      (readSections [1,3,5,7,10,11] bytes).bind fields := by
  unfold decode
  change (match ([0,97,115,109,1,0,0,0] ++ bytes).toArray.toList with
    | 0 :: 97 :: 115 :: 109 :: 1 :: 0 :: 0 :: 0 :: rest =>
      (readSections [1,3,5,7,10,11] rest).bind fields
    | _ => none) = _
  rw [List.toList_toArray]
  rfl

private theorem assemble (ss : List (UInt8 × Bytes)) (m : Instance)
    (ids : ss.map Prod.fst = [1,3,5,7,10,11])
    (std : ∀ s ∈ ss, s.1 ≠ 0) (small : ∀ s ∈ ss, s.2.length < 2^32)
    (init : fields (ss.map Prod.snd) = some m) :
    decode ⟨(([0,97,115,109,1,0,0,0] : Bytes) ++ ss.flatMap
      fun (id,payload) => WasmBinary.sectionBytes id payload).toArray⟩ = some m := by
  rw [init_bytes,← ids,readSections_write _ std small]
  exact init

private theorem loaded {rs : List Row} (fit : fits rs = true) :
    decode (wasm rs) = some (compiled rs) := by
  have := table_bounds fit
  have len : (memory rs).length < 65536 := by rw [EndpointMemory.size]; omega
  have std : ∀ s ∈ sections (memory rs), s.1 ≠ 0 := by
    intro s mem
    simp only [sections,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  exact assemble (sections (memory rs)) _ rfl std (EndpointMemory.sections_fit len) (init rs fit)

private def triple (r : Row) : Bytes := little r.offer ++ little r.yes ++ little r.no

private theorem at_row {rs : List Row} {pc : Nat} (row : rs[pc]? = some r) :
    ∃ rest, (memory rs).drop (12*pc+4) = triple r ++ rest := by
  refine ⟨(rs.drop (pc+1)).flatMap triple,?_⟩
  change (little rs.length ++ rs.flatMap triple).drop (12*pc+4) = _
  rw [Nat.add_comm,show 4 = (little rs.length).length from rfl,List.drop_length_add_append]
  induction rs generalizing pc with
  | nil => simp at row
  | cons a rs ih =>
    cases pc with
    | zero => cases row; rfl
    | succ pc =>
      rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, show 12 = (triple a).length from rfl,
        List.drop_length_add_append]
      exact ih row


private theorem loads {rs : List Row} (fit : fits rs = true) {pc : Nat}
    (h : rs[pc]? = some r) :
    load (memory rs) (12*pc+4) = some r.offer ∧
    load (memory rs) (12*pc+8) = some r.yes ∧
    load (memory rs) (12*pc+12) = some r.no := by
  obtain ⟨_,len,all⟩ := table_bounds fit
  obtain ⟨o,y,n⟩ := all _ (List.mem_of_getElem? h)
  obtain ⟨tail,drop⟩ := at_row h
  have d1 := congrArg (List.drop 4) drop
  have d2 := congrArg (List.drop 8) drop
  rw [List.drop_drop,show 12*pc+4+4 = 12*pc+8 by omega] at d1
  rw [List.drop_drop,show 12*pc+4+8 = 12*pc+12 by omega] at d2
  change _ = little r.yes ++ (little r.no ++ tail) at d1
  change _ = little r.no ++ tail at d2
  change _ = little r.offer ++ (little r.yes ++ (little r.no ++ tail)) at drop
  unfold load
  rw [drop,d1,d2,EndpointMemory.little_word _ (by omega),
    EndpointMemory.little_word _ (by omega),EndpointMemory.little_word _ (by omega)]
  exact ⟨rfl,rfl,rfl⟩

private theorem count {rs : List Row} (fit : fits rs = true) :
    load (memory rs) 0 = some rs.length := by
  have := table_bounds fit
  rw [load,List.drop_zero,memory,EndpointMemory.little_word _ (by omega)]
  rfl

private def prefixRead (addr : Nat) (r : Result) : Result := (r.1,addr :: r.2)

private theorem test (d : Bytes) (args : List Nat) (pc n : Nat) (b : Code)
    (head : load d 0 = some n) :
    eval d (pc :: args) (guarded b) [] =
      if pc < n then (eval d (pc :: args) b []).map (prefixRead 0)
      else some (invalid,[0]) := by
  by_cases h : pc < n
  · simp [guarded,eval,h,head,Nat.not_le.mpr h]
    cases eval d (pc :: args) b [] with
    | none => rfl
    | some p => cases p; rfl
  · simp [guarded,eval,h,head,Nat.le_of_not_lt h]


private theorem implements {rs : List Row} (fit : fits rs = true) :
    Implements .wasm rs (compiled rs).call := by
  intro pc q
  have count := count fit
  obtain ⟨_,len,_⟩ := table_bounds fit
  unfold spec
  cases row : rs[pc]? with
  | none =>
    have h := List.getElem?_eq_none_iff.mp row
    cases q <;>
      simp only [compiled,Instance.call,offerCode,nextCode,test _ _ _ _ _ count,
        ite_eq_right (Nat.not_lt.mpr h)] <;> rfl
  | some r =>
    have h := (List.getElem?_eq_some_iff.mp row).choose
    have mul : pc * 12 % 2^32 = 12*pc := by rw [Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have add1 : (12*pc + 4) % 2^32 = 12*pc + 4 := Nat.mod_eq_of_lt (by omega)
    have add2 : (12*pc + 8) % 2^32 = 12*pc + 8 := Nat.mod_eq_of_lt (by omega)
    obtain ⟨o,y,n⟩ := loads fit row
    cases q with
    | offer =>
      rw [show 12*pc + 4 = 4 + 4*(3*pc) by omega] at o
      simp [compiled,Instance.call,offerCode,test _ _ _ _ _ count,h,address,eval,mul,
        show 12*pc + 4 = 4 + 4*(3*pc) by omega,o,answer,reads,Storage.header,Storage.address,prefixRead]
    | next c b =>
      simp only [compiled,Instance.call,nextCode,test _ _ _ _ _ count,ite_eq_left h]
      by_cases hc : c = 0
      · subst c; simp [eval,reads,Storage.header,prefixRead,answer,Row.next]
      simp only [eval,address,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.bind_some,mul]
      by_cases hb : b = 0 <;>
        simp [hc,hb,add1,add2,y,n,reads,Storage.header,prefixRead,answer,Row.next,
          Storage.address,show 4 + 4*(3*pc+2) = 12*pc+12 by omega,
          show 4 + 4*(3*pc+1) = 12*pc+8 by omega]

theorem correct {rs : List Row} (fit : fits rs = true) :
    ∃ m, decode (wasm rs) = some m ∧ Implements .wasm rs m.call :=
  ⟨_,loaded fit,implements fit⟩


end Koto.EndpointWasm
