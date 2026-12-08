import Proof.RelocationTable

/-! A host may retain an earlier checkpoint while the service view changes.
    The observation key contains everything actually available to its decoder.
    A row can retain a history or request identity for a rejection witness. -/
namespace Koto.Checkpoint

variable {R K A : Type}

/-- A partial decoder answers every obligation at the cut. -/
def Serves (due : K → A → Prop) (read : K → Option A) :=
  ∀ k a, due k a → read k = some a

theorem exists_decoder (due : K → A → Prop) :
    (∃ read, Serves due read) ↔ ∀ k a b, due k a → due k b → a = b := by
  classical
  constructor
  · rintro ⟨read, ok⟩ k a b ha hb
    exact Option.some.inj ((ok k a ha).symm.trans (ok k b hb))
  · intro unique
    let read (k : K) := if h : ∃ a, due k a then some h.choose else none
    refine ⟨read, fun k a h => ?_⟩
    have available : ∃ b, due k b := ⟨a,h⟩
    simp [read, available, unique k _ a available.choose_spec h]

variable [DecidableEq K] [DecidableEq A]

def decode (rows : List R) (key : R → K) (answer : R → A) (k : K) : Option A :=
  (rows.find? (fun r => decide (key r = k))).map answer

/-- Return two original rows that agree on all available inputs and owe
    different answers. This search and its witnesses belong at installation. -/
def collision (rows : List R) (key : R → K) (answer : R → A) : Option (R × R) :=
  rows.findSome? fun r =>
    (rows.find? (fun s => decide (key r = key s ∧ answer r ≠ answer s))).map (r, ·)

theorem collision_sound {rows : List R} {key : R → K} {answer : R → A}
    (found : collision rows key answer = some pair) :
    pair.1 ∈ rows ∧ pair.2 ∈ rows ∧ key pair.1 = key pair.2 ∧ answer pair.1 ≠ answer pair.2 := by
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨s, hs, eq⟩ := Option.map_eq_some_iff.mp h
  subst pair
  have differs := List.find?_some hs
  exact ⟨hr, List.mem_of_find?_eq_some hs, of_decide_eq_true differs⟩

theorem no_collision (rows : List R) (key : R → K) (answer : R → A) :
    collision rows key answer = none ↔
      ∀ r ∈ rows, ∀ s ∈ rows, key r = key s → answer r = answer s := by
  simp [collision, List.findSome?_eq_none_iff, List.find?_eq_none]

theorem decode_row {rows : List R} {key : R → K} {answer : R → A}
    (ok : collision rows key answer = none) (member : r ∈ rows) :
    decode rows key answer (key r) = some (answer r) := by
  unfold decode
  cases hit : rows.find? (fun s => decide (key s = key r)) with
  | none =>
    have impossible := List.find?_eq_none.mp hit r member
    simp at impossible
  | some s =>
    have matched := List.find?_some hit
    have equal := (no_collision ..).mp ok s (List.mem_of_find?_eq_some hit) r member
      (of_decide_eq_true matched)
    simp [equal]

/-- Exhaustiveness ties the finite rows to the real contract. Both sides
    matter: omitting a reachable row or inventing an obligation can change
    the answer to the existence question. -/
theorem check_exact (rows : List R) (key : R → K) (answer : R → A)
    (due : K → A → Prop) (covers : ∀ k a, due k a ↔
      ∃ r ∈ rows, key r = k ∧ answer r = a) :
    collision rows key answer = none ↔ ∃ read, Serves due read := by
  constructor
  · intro ok
    refine ⟨decode rows key answer, fun k a h => ?_⟩
    obtain ⟨r, hr, rfl, rfl⟩ := (covers k a).mp h
    exact decode_row ok hr
  · rintro ⟨read, ok⟩
    apply (no_collision ..).mpr
    intro r hr s hs eq
    exact Option.some.inj ((ok _ _ ((covers ..).mpr ⟨r,hr,rfl,rfl⟩)).symm.trans
      (eq ▸ ok _ _ ((covers ..).mpr ⟨s,hs,rfl,rfl⟩)))

/-- Feed the decoded Boolean into an actual receive at a certified resume
    address. The entire original prefix and the revised future still have a
    source execution containing the answer owed to this host row. -/
theorem relocated_receive {rows : List R} {key : R → K} {answer : R → Bool}
    (ok : collision rows key answer = none) (member : r ∈ rows)
    (decoded : decode rows key answer (key r) = some value)
    (specialized : Surface.specialize source env = some p)
    (entry : Branch.Represents old 0 p)
    (row : (RelocationTable.table old new p)[pc]? = some (some dst))
    (pre : Branch.MachineRun old ⟨0,initial⟩ past ⟨pc,s⟩)
    (fetch : new[dst]? = some (.receive yes no))
    (commit : (Sequence.Action.recv .bool).Valid s after)
    (post : Branch.MachineRun new ⟨if value then yes else no,after⟩ future last) :
    ∃ q env' rest, Surface.Run ⟨source,env,initial⟩
      (past ++ (⟨⟨progress,.ok⟩,answer r⟩ :: future)) ⟨q,env',last.state⟩ ∧
      Surface.Specializes q env' rest ∧ Branch.Represents new last.position rest := by
  have same := Option.some.inj (decoded.symm.trans (decode_row ok member))
  subst value
  exact RelocationTable.switched_source specialized entry row pre
    (.cons (.receive fetch commit) post)

end Koto.Checkpoint
