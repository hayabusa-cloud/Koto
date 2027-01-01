import Proof.EndpointRender
import Proof.Surface
import Proof.UtilityBytes

/-! Read the actual numeric payload of a portable endpoint. The reader
    takes a format, a row count and bytes. It does not receive a graph.
    This is a left inverse on compiler output, not a validator for
    user-written programs or for the surrounding instruction templates. -/
namespace Koto.EndpointMemory
open EndpointRender EndpointTarget

private def decimal (n : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    if c = ',' then some (n,rest)
    else if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then decimal (10*n + (c.toNat - 48)) rest
    else none

private theorem digit (d n : Nat) (lt : d < 10) (rest : List Char) :
    decimal n (d.digitChar :: rest) = decimal (10*n + d) rest := by
  have h : ∀ k : Fin 10, k.val.digitChar ≠ ',' ∧ k.val.digitChar.toNat = k.val + 48 := by decide
  obtain ⟨a,b⟩ := h ⟨d,lt⟩
  change d.digitChar ≠ ',' at a
  change d.digitChar.toNat = d + 48 at b
  rw [decimal,ite_eq_right a,ite_eq_left (by omega),b,Nat.add_sub_cancel]

private theorem digits (n : Nat) (rest : List Char) :
    decimal 0 (n.repr.toList ++ rest) = decimal n rest := by
  by_cases small : n < 10
  · rw [Nat.repr_of_lt small,String.toList_singleton]
    simpa using digit n 0 small rest
  · rw [Nat.repr_of_ge (by omega),String.toList_append,String.toList_singleton,
        List.append_assoc,digits,List.singleton_append,digit _ _ (by omega)]
    congr 1
    omega
termination_by n

private def textRows (spaces : Nat) : Nat → List Char → Option (List Row)
  | 0,_ => some []
  | n+1,cs => do
    let (o,a) ← decimal 0 (cs.drop spaces)
    let (y,b) ← decimal 0 a.tail
    let (z,c) ← decimal 0 b.tail
    return ⟨o,y,z⟩ :: (← textRows spaces n c.tail)

def text (t : Template) (count : Nat) (bytes : ByteArray) : Option (List Row) := do
  let s ← String.fromUTF8? bytes
  textRows t.indent.length count (s.toList.drop t.before.length)

private theorem comma (n : Nat) (cs : List Char) :
    decimal 0 (n.repr.toList ++ ',' :: cs) = some (n,cs) := by
  rw [digits,decimal,ite_eq_left rfl]

private theorem lines (t : Template) (rs : List Row) (tail : List Char) :
    textRows t.indent.length rs.length ((String.join (rs.map t.line)).toList ++ tail) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,textRows,List.map_cons,String.toList_join,List.flatMap_cons]
    simp only [Template.line,String.toList_append,Nat.toString_eq_repr,List.append_assoc,
      show ", ".toList = [',',' '] from rfl,show ",\n".toList = [',','\n'] from rfl,
      List.cons_append,List.nil_append,List.drop_left' (String.length_toList (s := t.indent)),
      comma,Option.bind_eq_bind,Option.bind_some,List.tail_cons]
    rw [String.toList_join] at ih
    simp [ih]

theorem text_emit (t : Template) (rs : List Row) :
    text t rs.length (t.emit rs) = some rs := by
  have utf (s : String) : String.fromUTF8? s.toUTF8 = some s := by
    rw [String.fromUTF8?,String.toUTF8,dite_eq_left s.isValidUTF8]
    rfl
  simp only [text,Template.emit,utf,Option.bind_eq_bind,Option.bind_some,String.toList_append,
    List.append_assoc,List.drop_left' (String.length_toList (s := t.before)),lines]

open UtilityBytes (Bytes)

def word : Bytes → Option (Nat × Bytes)
  | a :: b :: c :: d :: rest =>
    some (a.toNat + b.toNat*256 + c.toNat*65536 + d.toNat*16777216,rest)
  | _ => none

theorem little_word {n : Nat} (rest : Bytes) (fits : n < 2^32) :
    word (little n ++ rest) = some (n,rest) := by
  change some (n%256 + n/256%256*256 + n/65536%256*65536 + n/16777216%256*16777216,rest) = _
  congr 2
  omega

private def binaryRows : Nat → Bytes → Option (List Row)
  | 0,_ => some []
  | n+1,bs => do
    let (o,a) ← word bs
    let (y,b) ← word a
    let (z,c) ← word b
    return ⟨o,y,z⟩ :: (← binaryRows n c)

private def readData (count : Nat) (segment : Bytes) : Option (List Row) := do
  let (data,_) ← UtilityBytes.sized segment
  let (n,body) ← word data
  guard (n = count)
  binaryRows count body

private def segment (count : Nat) : List Bytes → Option (List Row)
  | [_,_,_,_,_,seg] => readData count (seg.drop 5)
  | _ => none

def binary (count : Nat) (bytes : ByteArray) : Option (List Row) :=
  (UtilityBytes.readSections [1,3,5,7,10,11] (bytes.data.toList.drop 8)).bind (segment count)

private theorem prepend {n : Nat} {x a b c : Bytes} {o i j : Nat}
    (first : word x = some (o,a)) (second : word a = some (i,b))
    (third : word b = some (j,c)) (more : binaryRows n c = some rows) :
    binaryRows (n+1) x = some (⟨o,i,j⟩ :: rows) := by
  simp [binaryRows,first,second,third,more]

private theorem row_first (r : Row) (tail : Bytes) (small : r.offer < 2^32) :
    word ((little r.offer ++ little r.yes ++ little r.no) ++ tail) =
      some (r.offer,little r.yes ++ (little r.no ++ tail)) := by
  rw [List.append_assoc,List.append_assoc,little_word _ small]

private theorem words (rs : List Row)
    (small : ∀ r ∈ rs, r.offer < 2^32 ∧ r.yes < 2^32 ∧ r.no < 2^32) :
    binaryRows rs.length (rs.flatMap fun r => little r.offer ++ little r.yes ++ little r.no) =
      some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨o,y,z⟩ := small r (by simp)
    exact prepend (row_first r _ o) (little_word _ y) (little_word _ z)
      (ih (fun q h => small q (List.mem_cons_of_mem _ h)))

theorem size (rs : List Row) : (memory rs).length = 4 + 12*rs.length := by
  let f := fun r : Row => little r.offer ++ little r.yes ++ little r.no
  have h : (rs.flatMap f).length = 12*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append,ih,show (f r).length = 12 from rfl]
      omega
  rw [memory,List.length_append,h]
  rfl

private theorem short {n : Nat} (h : n < 65536) : (WasmBinary.uleb n).length ≤ 3 := by
  rw [WasmBinary.uleb]
  split
  · simp
  · rw [List.length_cons,WasmBinary.uleb]
    split
    · simp
    · rw [List.length_cons,WasmBinary.uleb,ite_eq_left (by omega)]
      simp

theorem sections_fit {data : Bytes} (bound : data.length < 65536) :
    ∀ s ∈ sections data, s.2.length < 2^32 := by
  have page : pages data < 128 := by unfold pages; omega
  have width : (WasmBinary.uleb (pages data)).length = 1 := by
    rw [WasmBinary.uleb,ite_eq_left page]; rfl
  intro s mem
  simp only [sections,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · simp only [List.length_append,List.length_cons,List.length_nil,width]; decide
  · decide +kernel
  · decide +kernel
  · have := short bound
    simp only [WasmBinary.sized,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem read_sized (data body : Bytes) (n : Nat) (len : data.length < 2^32)
    (header : word data = some (n,body)) :
    readData n (WasmBinary.sized data) = binaryRows n body := by
  have parsed := UtilityBytes.sized_write data [] len
  rw [List.append_nil] at parsed
  simp [readData,parsed,header,guard]

private theorem read_section (data : Bytes) (n : Nat) :
    segment n ((sections data).map Prod.snd) = readData n (WasmBinary.sized data) := rfl

theorem binary_emit (rs : List Row) (ok : fits rs = true) :
    binary rs.length (wasm rs) = some rs := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have small : ∀ r ∈ rs, r.offer < 2^32 ∧ r.yes < 2^32 ∧ r.no < 2^32 := by
    intro r h
    have := ok.2 r h
    omega
  have len : (memory rs).length < 65536 := by rw [size]; omega
  have nonzero : ∀ s ∈ sections (memory rs), s.1 ≠ 0 := by
    intro s mem
    simp only [sections,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  have decoded := UtilityBytes.readSections_write _ nonzero (sections_fit len)
  unfold binary wasm
  simp only [show ∀ (t : Bytes), ([0,97,115,109,1,0,0,0] ++ t).drop 8 = t
    from fun _ => rfl]
  rw [show [1,3,5,7,10,11] = (sections (memory rs)).map Prod.fst from rfl, decoded]
  have head := little_word (rs.flatMap fun r => little r.offer ++ little r.yes ++ little r.no)
    (show rs.length < 2^32 by omega)
  exact (read_section _ _).trans
    ((read_sized (memory rs) _ _ (by omega) head).trans (words rs small))

def recover (ext : String) (count : Nat) (bytes : ByteArray) : Option (List Row) :=
  if ext == "wasm" then binary count bytes
  else (template ext).bind fun t => text t count bytes

theorem recover_render {code : Branch.Code} (made : render ext code = .ok bytes) :
    fits (table code) = true ∧ recover ext code.length bytes = some (table code) := by
  have len : code.length = (table code).length := by simp [table]
  unfold render at made
  dsimp only at made
  split at made
  · rename_i ok
    refine ⟨ok,?_⟩
    rw [len]
    unfold recover
    split at made
    · rename_i w
      cases made
      rw [ite_eq_left w]
      exact binary_emit _ ok
    · rename_i w
      rw [ite_eq_right w]
      split at made
      · rename_i t eq
        cases made
        rw [eq]
        exact text_emit _ _
      · contradiction
  · contradiction

open Branch

/-- The host stops when the offer is a return tag. A retry retains the
    current address, including when the reply carries a Boolean. -/
def advance (rows : List Row) (pc : Nat) (q : Reply) : Option Nat := do
  let r ← rows[pc]?
  guard (3 ≤ r.offer)
  return r.next pc (q.observation.control == .ok) q.value

def drive (rows : List Row) (pc : Nat) : List Reply → Option Nat
  | [] => some pc
  | q :: qs => (advance rows pc q).bind fun j => drive rows j qs

def execute (ext : String) (count : Nat) (bytes : ByteArray) (qs : List Reply) :=
  (recover ext count bytes).bind fun rows => drive rows 0 qs

private theorem active (a : Sequence.Action) : 3 ≤ actionTag a := by
  cases a with
  | recv t => cases t <;> decide
  | release => simp [actionTag]; omega
  | _ => simp [actionTag]

private theorem follows {code : Code} (step : MachineStep code m q n) :
    advance (table code) m.position q = some n.position := by
  cases step with
  | commit found _ =>
    simp [advance,action_offer found,guard,active,Row.next]
  | receive found _ =>
    simp [advance,receive_offer found,guard,Row.next]
  | @wait pc i _ _ _ _ found more held =>
    have high : 3 ≤ (row pc i).offer := by
      cases i with
      | ret v => exact False.elim (more _ rfl)
      | action => exact active _
      | receive => exact (by decide : 3 ≤ 7)
    simp [advance,fetch_some found,guard,high,Row.next,held]

private theorem possible {c : Config} {code : Code} {pc : Nat}
    (ty : Typed c.program c.state out) (rep : Represents code pc c.program)
    (took : advance (table code) pc q = some j) : ∃ d, Step c q d := by
  rcases c with ⟨p,s⟩
  rcases q with ⟨⟨progress,ctrl⟩,bit⟩
  change Typed p s out at ty
  change Represents code pc p at rep
  cases ty with
  | pure =>
    cases rep with
    | pure found =>
      have small (v : Sequence.Value) : ¬3 ≤ valueTag v := by
        cases v with
        | unit => decide
        | bool b => cases b <;> decide
      simp [advance,ret_offer found,guard,small] at took
      contradiction
  | seq ok _ =>
    by_cases h : ctrl = .ok
    · subst ctrl; exact ⟨_,.commit ok⟩
    · exact ⟨_,.wait (by intro v bad; cases bad) h⟩
  | receive ok _ _ =>
    by_cases h : ctrl = .ok
    · subst ctrl; exact ⟨_,.receive ok⟩
    · exact ⟨_,.wait (by intro v bad; cases bad) h⟩

private theorem machine {code : Code} (r : MachineRun code m qs n) :
    drive (table code) m.position qs = some n.position := by
  induction r with
  | nil => rfl
  | cons h _ ih => rw [drive,follows h]; exact ih

private theorem source {c : Config} {code : Code} (wf : c.state.WF)
    (ty : Typed c.program c.state out) (rep : Represents code pc c.program)
    (ran : drive (table code) pc qs = some dst) :
    ∃ d, Run c qs d ∧ Represents code dst d.program ∧ d.state.WF ∧ Typed d.program d.state out := by
  induction qs generalizing c pc with
  | nil =>
    cases Option.some.inj ran
    exact ⟨c,.nil,rep,wf,ty⟩
  | cons q _ ih =>
    obtain ⟨i,head,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨d,step⟩ := possible ty rep head
    obtain ⟨j,h,next⟩ := step.machine_step rep
    have pos : i = j := Option.some.inj (head.symm.trans (follows h))
    subst j
    obtain ⟨valid,body⟩ := step.preserves wf ty
    obtain ⟨e,rest,f⟩ := ih valid body next tail
    exact ⟨e,.cons step rest,f⟩

/-- Every successful readout of the emitted table has an actual typed
    source residual at that address, and every source prefix can run. -/
theorem execution {code : Code} (made : render ext code = .ok bytes)
    (ok : check p s = some out) (image : matchCode code 0 p = true) (qs : List Reply) :
    (∀ dst, execute ext code.length bytes qs = some dst →
      ∃ d, Run ⟨p,s⟩ qs d ∧ Represents code dst d.program ∧ d.state.WF ∧ Typed d.program d.state out) ∧
    (∀ d, Run ⟨p,s⟩ qs d → ∃ dst, execute ext code.length bytes qs = some dst ∧
      Represents code dst d.program) := by
  have rep := matchCode_sound image
  simp only [execute,(recover_render made).2,Option.bind_some]
  constructor
  · intro dst ran
    exact source (c := ⟨p,s⟩) (check_iff.mp ok).1 (check_iff.mp ok).2 rep ran
  · intro d h
    obtain ⟨dst,run,ends⟩ := h.machine_run rep
    exact ⟨dst,machine run,ends⟩

/-- Last native cell and past-the-end byte offset for an in-range row.
    The Wasm address includes the four-byte count field. -/
theorem bounds {code : Code} (made : render ext code = .ok bytes) (atPC : pc < code.length) :
    3*pc + 2 < 3*code.length ∧ 3*pc + 2 < 2^31 ∧ 12*pc + 16 ≤ (memory (table code)).length ∧
    (memory (table code)).length ≤ 65536 := by
  have ok := (recover_render made).1
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  have length : (table code).length = code.length := by simp [table]
  rw [size]
  omega

def offer (ext : String) (count : Nat) (bytes : ByteArray) (pc : Nat) :=
  (recover ext count bytes).bind fun rs => rs[pc]?.map Row.offer

private theorem tag_injective {v w : Sequence.Value} (h : valueTag v = valueTag w) : v = w := by
  cases v with
  | unit => cases w with
    | unit => rfl
    | bool b => cases b <;> contradiction
  | bool a => cases w with
    | unit => cases a <;> contradiction
    | bool b => cases a <;> cases b <;> first | rfl | contradiction

private theorem returns {code : Code} (made : render ext code = .ok bytes)
    (rep : Represents code pc p) (observed : offer ext code.length bytes pc = some (valueTag v)) :
    p = .pure v := by
  have small : valueTag v < 3 := by
    cases v with
    | unit => decide
    | bool b => cases b <;> decide
  simp only [offer,(recover_render made).2,Option.bind_some] at observed
  cases rep with
  | pure found =>
    rw [ret_offer found] at observed
    exact congrArg _ (tag_injective (Option.some.inj observed))
  | @seq _ _ _ a found _ =>
    rw [action_offer found] at observed
    have eq : actionTag a = valueTag v := Option.some.inj observed
    have := active a
    omega
  | receive found _ _ =>
    rw [receive_offer found] at observed
    have eq : 7 = valueTag v := Option.some.inj observed
    omega

/-- A return read from a generated payload comes from the named source,
    in the resource state and with the value type inferred before emission. -/
theorem surface_return {code : Code} (made : render ext code = .ok bytes)
    (specialized : Surface.specialize src env = some p)
    (ok : check p s = some out) (image : matchCode code 0 p = true)
    (ran : execute ext code.length bytes qs = some pc)
    (observed : offer ext code.length bytes pc = some (valueTag v)) :
    v.type = out.type ∧ ∃ rest localEnv,
      Surface.Run ⟨src,env,s⟩ qs ⟨rest,localEnv,out.state⟩ ∧ Surface.Returns rest localEnv v := by
  obtain ⟨⟨p',state⟩,trace,rep,_,ty⟩ := (execution made ok image qs).1 pc ran
  have ret : p' = .pure v := returns made rep observed
  subst p'
  obtain ⟨rest,localEnv,r,h⟩ := Surface.Specializes.source_run trace
    (Surface.specialize_sound specialized)
  change Typed (.pure v) state out at ty
  cases ty
  exact ⟨rfl,rest,localEnv,r,h.source_return⟩

end Koto.EndpointMemory
