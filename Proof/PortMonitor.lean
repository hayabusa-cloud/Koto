import Proof.PortRegions

/-! Validate the dependencies of a finite monitor. A row can read a sum
    of smaller rows if no admitted report can span two summands.
    The evaluator and its proofs use the same row numbers. -/

namespace Koto.Port.Cut.Handoff.Receipts

abbrev Region := List Nat
abbrev Pieces := List Nat

/-- Each report reads one list of old rows for each new row. -/
structure Rule where
  mask : Region
  inputs : List Pieces

structure Layout where
  size : Nat
  regions : List Region
  rules : List Rule

structure Table where
  ok : Bool
  cells : List Cell

def Table.read (t : Table) (i : Nat) := t.cells[i]?.getD Cell.nil

def Table.gather (t : Table) (is : Pieces) :=
  is.foldr (fun i rest => (t.read i).merge rest) Cell.nil

def Table.covered (state : Receipts.Table) (messages old : List OldReply) :=
  state.ok && (List.range messages.length).all fun i =>
    !(state.read 0).bits i || messages[i]?.any old.contains

def same (a b : Region) := a.all b.contains && b.all a.contains

theorem same_eq {a b} (e : same a b = true) : group a = group b := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at e
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [group] using Iff.intro (e.1 i) (e.2 i)

def apart (a b : Region) := a.all fun i => !b.contains i

private theorem apart_of {a b} (e : apart a b = true) : Apart (group a) (group b) := by
  simpa [Apart,group,apart,List.all_eq_true] using e

namespace Layout

variable (l : Layout)

def slots := List.range l.regions.length
def region (j : Nat) : Region := l.regions[j]?.getD []

def select (ms : List Nat) := l.rules.find? fun rule => same rule.mask ms

def admits : TrafficEvent → Bool
  | .send i => decide (i < l.size)
  | .retire ms => (l.select ms).isSome

def flatten (js : Pieces) := js.flatMap l.region

/-- Every dependency names an existing row, and each split is stable
    under the full menu, including reports absent from the past. -/
def splitOK : Pieces → Bool
  | [] => true
  | j :: js =>
    let a := l.region j
    let b := l.flatten js
    l.slots.contains j && apart a b &&
      l.rules.all (fun r => apart a r.mask || apart b r.mask) && splitOK js

def verify (rule : Rule) (j : Nat) :=
  let pieces := rule.inputs[j]?.getD []
  let diff := (l.region j).filter fun i => !rule.mask.contains i
  l.splitOK pieces && same (l.flatten pieces) diff

def checked :=
  decide (0 ∈ l.slots) && l.region 0 == List.range l.size &&
    l.rules.all fun r => l.slots.all (l.verify r)

def acceptsTraffic (t : Traffic) :=
  l.checked && decide (l.size = t.messages.length) && t.events.all l.admits

def build (ok : Bool) (f : Nat → Cell) : Table := ⟨ok,l.slots.map f⟩

def start := l.build true fun _ => Cell.nil

def step (t : Table) : TrafficEvent → Table
  | .send i => l.build t.ok fun j =>
      if (l.region j).contains i then (t.read j).issue i else t.read j
  | .retire ms =>
    match l.select ms with
    | none => ⟨false,[]⟩
    | some rule =>
      let other := fun j => t.gather (rule.inputs[j]?.getD [])
      l.build (t.ok && decide ((other 0).count < (t.read 0).count))
        fun j => (t.read j).retire (other j)

def run (h : History) := h.foldl l.step l.start

def Represents (h : History) (t : Table) :=
  t.ok = (capacity h).ok ∧ ((capacity h).ok = true →
    ∀ j ∈ l.slots, t.read j = (capacity h).row (group (l.region j)))

variable {l} {h : History} {t : Table}

theorem read_build (ok f) {j} (mem : j ∈ l.slots) : (l.build ok f).read j = f j := by
  simp [Table.read,build,slots,List.mem_range.mp mem]

theorem separate (valid : h.all l.admits = true) {a b : Region}
    (disjoint : apart a b = true)
    (clear : l.rules.all (fun r => apart a r.mask || apart b r.mask) = true) :
    Separate (group a) (group b) h := by
  refine ⟨apart_of disjoint,fun ms mem => ?_⟩
  have ok : (l.select ms).isSome = true := List.all_eq_true.mp valid _ mem
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp ok
  have matchR := same_eq (show same r.mask ms = true from List.find?_some (p := fun r : Rule => same r.mask ms) e)
  rw [← matchR]
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp clear r (List.mem_of_find?_eq_some e))).imp
    apart_of apart_of

theorem combine (valid : h.all l.admits = true) (rep : l.Represents h t)
    (ok : (capacity h).ok = true) {js} (verify : l.splitOK js = true) :
    t.gather js = (capacity h).row (group (l.flatten js)) := by
  induction js with
  | nil =>
    have emptyRow : group (l.flatten []) = empty := by funext; simp [flatten,group,empty]
    have outsideEq : outside empty = full := rfl
    have diff (i) : minus empty (single i) = empty := by funext; simp [minus,inter,empty]
    rw [emptyRow]
    change Cell.nil = _
    apply Cell.ext <;> simp [Cell.nil,Capacity.row,Capacity.floor,diff,outsideEq,empty]
  | cons j js ih =>
    simp only [splitOK,Bool.and_eq_true,List.contains_iff_mem] at verify
    have eq : group (l.flatten (j :: js)) = union (group (l.region j)) (group (l.flatten js)) := by
      funext i; simp [group,flatten,union]
    have sep := separate valid verify.1.1.2 verify.1.2
    change (t.read j).merge (t.gather js) = _
    rw [eq,sep.merge ok,rep.2 ok j verify.1.1.1,ih verify.2]

theorem gather (verified : l.checked = true) (valid : h.all l.admits = true)
    (rep : l.Represents h t) (ok : (capacity h).ok = true)
    {ms r} (eq : l.select ms = some r) (j) (mem : j ∈ l.slots) :
    t.gather (r.inputs[j]?.getD []) =
      (capacity h).row (minus (group (l.region j)) (group ms)) := by
  have check := (Bool.and_eq_true_iff.mp verified).2
  have spec := List.all_eq_true.mp (List.all_eq_true.mp check _ (List.mem_of_find?_eq_some eq)) j mem
  obtain ⟨split,region⟩ := Bool.and_eq_true_iff.mp spec
  rw [combine valid rep ok split,same_eq region,← same_eq (show same r.mask ms = true from List.find?_some (p := fun r : Rule => same r.mask ms) eq)]
  have diff (a b : Region) : group (a.filter fun i => !b.contains i) = minus (group a) (group b) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [group,minus,inter,outside]
  rw [diff]

theorem admissible {t : Traffic} (ok : l.acceptsTraffic t = true) :
    (l.checked = true ∧ l.size = t.messages.length) ∧ t.events.all l.admits = true := by
  simpa [acceptsTraffic] using ok

theorem top (verified : l.checked = true) : 0 ∈ l.slots ∧ l.region 0 = List.range l.size := by
  simpa [checked] using (Bool.and_eq_true_iff.mp verified).1

theorem within (valid : h.all l.admits = true) : Within l.size h := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp valid _ hi)

theorem update (verified : l.checked = true) (valid : h.all l.admits = true)
    (rep : l.Represents h t) {e} (known : l.admits e = true) :
    l.Represents (h ++ [e]) (l.step t e) := by
  unfold Represents
  rw [next]
  cases e with
  | send i =>
    refine ⟨rep.1,fun ok j mem => ?_⟩
    have prev : (capacity h).ok = true := ok
    simp only [step,Capacity.step,read_build _ _ mem,rep.2 prev j mem,
      Capacity.row_add (capacity_complete h prev).1,group]
  | retire ms =>
    obtain ⟨r,eq⟩ := Option.isSome_iff_exists.mp (show (l.select ms).isSome = true from known)
    simp only [step,eq,Capacity.step]
    constructor
    · simp only [build,Capacity.take,rep.1]
      cases prev : (capacity h).ok with
      | false => rfl
      | true =>
        obtain ⟨mem,topEq⟩ := top verified
        simp only [gather verified valid rep prev eq 0 mem,rep.2 prev 0 mem,topEq,
          Capacity.row,top_drop (within valid) prev]
    · intro ok j mem
      simp only [Capacity.take,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [read_build _ _ mem,rep.2 ok.1 j mem,gather verified valid rep ok.1 eq j mem,
        Capacity.row_take (capacity_complete h ok.1).1 ok.2]

theorem represents (verified : l.checked = true) (valid : h.all l.admits = true) :
    l.Represents h (l.run h) := by
  induction h using snoc_induction with
  | base =>
    refine ⟨rfl,fun _ j mem => ?_⟩
    change (l.build true (fun _ => Cell.nil)).read j = _
    rw [read_build _ _ mem]
    rfl
  | step h e ih =>
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at valid
    simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      update verified valid.1 (ih valid.1) valid.2

theorem exact_ok (verified : l.checked = true) (valid : h.all l.admits = true) :
    (l.run h).ok = true ↔ ∃ s, Run h s := by
  rw [(represents verified valid).1,ok_iff]

theorem exact_bit (verified : l.checked = true) (valid : h.all l.admits = true)
    (ok : (l.run h).ok = true) (i : Nat) :
    ((l.run h).read 0).bits i = true ↔ ∃ x, Possible h x ∧ message h x = some i := by
  have rep := represents verified valid
  rw [rep.1] at ok
  obtain ⟨mem,eq⟩ := top verified
  rw [rep.2 ok 0 mem,eq]
  simp only [Capacity.row,decide_eq_true_eq,top_drop (within valid) ok,label_iff ok]

def pendingIndices (l : Layout) (t : Table) := (List.range l.size).filter (t.read 0).bits

theorem recorded {t : Traffic} {w} (verified : l.checked = true)
    (size : l.size = t.messages.length) (valid : t.events.all l.admits = true)
    (paired : accepts t.events w = true) :
    (l.run t.events).ok = true ∧ l.pendingIndices (l.run t.events) = t.indices w := by
  have ok := (exact_ok verified valid).mpr ⟨_,of_matching _ _ (Receipts.checked t.events paired).1⟩
  refine ⟨ok,?_⟩
  unfold pendingIndices Traffic.indices pending
  rw [size]
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  have ih := pending_iff t.events paired t.messages.length i
  rw [pending,List.mem_filter, and_iff_right hi, and_iff_right (List.mem_range.mp hi)] at ih
  exact (exact_bit verified valid ok i).trans ih.symm

/-- After the checkpoint, the same table suffices for all future prefixes. -/
theorem continues (verified : l.checked = true) (past : h.all l.admits = true)
    {future : History} (known : future.all l.admits = true) :
    let t := future.foldl l.step (l.run h)
    (t.ok = true ↔ ∃ s, Run (h ++ future) s) ∧
      (t.ok = true → ∀ i, (t.read 0).bits i = true ↔
        ∃ x, Possible (h ++ future) x ∧ message (h ++ future) x = some i) := by
  have valid : (h ++ future).all l.admits = true := by simp [past,known]
  have eq : future.foldl l.step (l.run h) = l.run (h ++ future) := by simp [run]
  dsimp only
  rw [eq]
  exact ⟨exact_ok verified valid,exact_bit verified valid⟩

/-- The count at the root is the number of live occurrences in every
    legal replay, even when the root has more set bits than this count. -/
theorem remaining (verified : l.checked = true) (valid : h.all l.admits = true)
    {s} (run : Run h s) : ((l.run h).read 0).count = amount h s full := by
  have ok := (sound run).1
  obtain ⟨mem,eq⟩ := top verified
  have agree := within_sets (within valid) (a := outside (group (List.range l.size))) (b := empty)
    (by intro i hi; simp [outside,group,hi,empty])
  rw [(represents verified valid).2 ok 0 mem,eq,total run]
  simp [Capacity.row,Capacity.floor,agree,(capacity_complete h ok).1.zero]

end Layout
end Koto.Port.Cut.Handoff.Receipts
