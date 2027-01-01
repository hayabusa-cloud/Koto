import Proof.Artifact
import Proof.UtilityBytes

/-! Static bindings for a WebAssembly utility whose call instructions are fixed. -/
namespace Koto.UtilityBinding

abbrev Table := Array (Option String)

/-- Unassigned imports may be filled by the host. Every assigned name is fixed. -/
def Extends (partialTable installed : Table) : Prop :=
  partialTable.size = installed.size ∧
    ∀ (i : Nat) (name : String), partialTable[i]? = some (some name) → installed[i]? = some (some name)

theorem Extends.refl (table : Table) : Extends table table := ⟨rfl,fun _ _ h => h⟩

/-- Each instruction must select exactly the role at the same source position. -/
def Matches (table : Table) (slots : List Nat) (roles : List String) : Prop :=
  slots.map (fun i => table[i]?) = roles.map (fun r => some (some r))

private def put (table : Table) (i : Nat) (role : String) : Option Table :=
  if h : i < table.size then
    if table[i] = none ∨ table[i] = some role then some (table.set i (some role) h) else none
  else none

private theorem set_extends (start installed : Table) (i : Nat) (role : String) (h : i < start.size)
    (ok : start[i] = none ∨ start[i] = some role) :
    Extends (start.set i (some role) h) installed ↔
      Extends start installed ∧ installed[i]? = some (some role) := by
  constructor
  · rintro ⟨size,kept⟩
    have chosen := kept i role (by simp)
    refine ⟨⟨by simpa using size, ?_⟩,chosen⟩
    intro j name entry
    by_cases ij : i = j
    · subst j
      have found : start[i] = some name := by simpa [h] using entry
      simp only [found,reduceCtorEq,Option.some.injEq,false_or] at ok
      simpa [ok] using chosen
    · exact kept j name (by simpa [Array.getElem?_set_ne,ij] using entry)
  · rintro ⟨⟨size,kept⟩,chosen⟩
    refine ⟨by simpa using size, ?_⟩
    intro j name entry
    by_cases ij : i = j
    · subst j
      simp only [Array.getElem?_set_self,Option.some.injEq] at entry
      simpa [← entry] using chosen
    · exact kept j name (by simpa [Array.getElem?_set_ne,ij] using entry)

private theorem put_spec (start installed : Table) (i : Nat) (role : String) :
    (∃ next, put start i role = some next ∧ Extends next installed) ↔
      Extends start installed ∧ installed[i]? = some (some role) := by
  by_cases h : i < start.size
  · by_cases ok : start[i] = none ∨ start[i] = some role
    · simpa [put,h,ok] using set_extends start installed i role h ok
    · simp only [put,h,↓reduceDIte,ok,↓reduceIte,reduceCtorEq,false_and,exists_false,false_iff]
      rintro ⟨⟨_,kept⟩,chosen⟩
      cases e : start[i] with
      | none => exact ok (.inl e)
      | some old =>
        have used := kept i old (by simp [h,e])
        exact ok (.inr (e.trans (Option.some.inj (used.symm.trans chosen))))
  · simp only [put,h,↓reduceDIte,reduceCtorEq,false_and,exists_false,false_iff]
    rintro ⟨⟨size,_⟩,chosen⟩
    have outside : ¬ i < installed.size := size ▸ h
    simp [outside] at chosen

/-- Traverse the instructions and source roles together. A repeated import can
    only select the name already assigned at its first occurrence. -/
def fill (table : Table) : List Nat → List String → Option Table
  | [], [] => some table
  | i :: slots, role :: roles => (put table i role).bind (fun next => fill next slots roles)
  | _, _ => none

theorem fill_spec (start installed : Table) (slots : List Nat) (roles : List String) :
    (∃ result, fill start slots roles = some result ∧ Extends result installed) ↔
      Extends start installed ∧ Matches installed slots roles := by
  induction slots generalizing start roles with
  | nil => cases roles <;> simp [fill,Matches]
  | cons i slots ih =>
    cases roles with
    | nil => simp [fill,Matches]
    | cons r roles =>
      have step := put_spec start installed i r
      cases e : put start i r with
      | none =>
        simp [e] at step
        simp [fill,e,Matches]
        intro previous equal
        exact (step previous equal).elim
      | some next =>
        simp [e] at step
        simpa [fill,e,Matches,step,and_assoc] using ih next roles

def infer (bytes : ByteArray) (roles : List String) : Option Table := do
  let (n, slots) ← UtilityBytes.read bytes
  fill (Array.replicate n none) slots roles

def Realizes (bytes : ByteArray) (roles : List String) (installed : Table) : Prop :=
  match UtilityBytes.read bytes with
  | some (n,slots) => installed.size = n ∧ Matches installed slots roles
  | none => False

theorem empty_extends (n : Nat) (installed : Table) :
    Extends (Array.replicate n none) installed ↔ installed.size = n := by
  simp [Extends,Array.getElem?_replicate,eq_comm]

/-- All legal static installations are exactly the extensions of the inferred
    binding. This covers successful installations, conflicts and invalid files. -/
theorem principal (bytes : ByteArray) (roles : List String) (installed : Table) :
    (∃ result, infer bytes roles = some result ∧ Extends result installed) ↔
      Realizes bytes roles installed := by
  cases decoded : UtilityBytes.read bytes with
  | none => simp [infer,Realizes,decoded]
  | some layout =>
    obtain ⟨n,slots⟩ := layout
    simpa [infer,Realizes,decoded,empty_extends] using
      fill_spec (Array.replicate n none) installed slots roles

theorem inferred_realizes {bytes : ByteArray} {roles : List String} {result : Table}
    (ok : infer bytes roles = some result) : Realizes bytes roles result :=
  (principal ..).mp ⟨result,ok,.refl _⟩

theorem bindings_iff {bytes : ByteArray} {roles : List String} {result : Table}
    (ok : infer bytes roles = some result) (installed : Table) :
    Realizes bytes roles installed ↔ Extends result installed := by
  simpa [ok] using (principal bytes roles installed).symm

theorem position {table : Table} {slots : List Nat} {roles : List String}
    (matchRows : Matches table slots roles) (i : Nat) :
    slots[i]?.map (fun slot => table[slot]?) = roles[i]?.map (fun r => some (some r)) := by
  simpa [List.getElem?_map] using
    congrArg (fun xs : List (Option (Option String)) => xs[i]?) matchRows

/-- Two distinguishable roles already suffice to force one import per call
    position if every word over the vocabulary must fit one module. -/
theorem universal_iff (n : Nat) (slots : List Nat) (allowed : String → Prop)
    (two : ∃ a b, allowed a ∧ allowed b ∧ a ≠ b) :
    (∀ roles : List String, roles.length = slots.length →
      (∀ r ∈ roles, allowed r) →
      ∃ table : Table, table.size = n ∧ Matches table slots roles) ↔
    slots.Nodup ∧ ∀ i ∈ slots, i < n := by
  obtain ⟨a,b,ha,hb,different⟩ := two
  constructor
  · intro all
    constructor
    · apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro p q hp hq equal
      apply Classical.byContradiction
      intro diff
      let roles := (List.range slots.length).map (fun k => if k = p then a else b)
      obtain ⟨table,_,fits⟩ := all roles (by simp [roles]) (by
        intro r hr
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
        split <;> assumption)
      have first := position fits p
      have second := position fits q
      simp [roles,hp] at first
      simp [roles,hq,Ne.symm diff] at second
      rw [equal,second] at first
      exact different (Option.some.inj (Option.some.inj first)).symm
    · intro slot occurs
      obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp occurs
      obtain ⟨table,size,fits⟩ := all (List.replicate slots.length a) (by simp)
        (fun _ h => (List.eq_of_mem_replicate h) ▸ ha)
      have row := position fits p
      simp [hp] at row
      apply Classical.byContradiction
      intro outside
      have missing : ¬ slots[p] < table.size := size ▸ outside
      simp [missing] at row
  · rintro ⟨distinct,bounded⟩ roles length _
    let table : Table := ((List.range n).map (fun slot => roles[slots.idxOf slot]?)).toArray
    refine ⟨table,by simp [table],?_⟩
    apply List.ext_getElem (by simpa using length.symm)
    intro p hp hq
    have inside : p < slots.length := by simpa using hp
    have inRoles : p < roles.length := by simpa using hq
    have slot := bounded _ (List.getElem_mem inside)
    simp [table,slot,distinct.idxOf_getElem p inside,inRoles]

theorem universal_import_bound (n : Nat) (slots : List Nat) (allowed : String → Prop)
    (two : ∃ a b, allowed a ∧ allowed b ∧ a ≠ b)
    (all : ∀ roles : List String, roles.length = slots.length →
      (∀ r ∈ roles, allowed r) →
      ∃ table : Table, table.size = n ∧ Matches table slots roles) : slots.length ≤ n := by
  obtain ⟨distinct,bounded⟩ := (universal_iff n slots allowed two).mp all
  have subset : slots ⊆ List.range n := fun _ h => List.mem_range.mpr (bounded _ h)
  simpa using distinct.length_le_of_subset subset

/-- Recheck both captured files before writing the binding table in import order. -/
def replay (expected : ByteArray) (table : Table) (checkSource : String → IO Unit)
    (args : List String) : IO UInt32 := do
  let [source, wasm, output] := args | throw <| IO.userError "supply the source, module and output paths"
  checkSource source
  unless (← IO.FS.readBinFile wasm) == expected do
    throw <| IO.userError "module bytes differ from the certificate"
  Koto.Artifact.writeText output ((Lean.toJson table).compress ++ "\n")
  return 0

end Koto.UtilityBinding
