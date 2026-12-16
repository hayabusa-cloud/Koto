import Proof.PortSynthesis

/-! Operational use of the finite tables. Only the save lookup reads the
    compiled bank. The owner may then reuse every cell. The receiver
    knows its permissions and label, never the owner's saved tag. -/
namespace Koto.Port.Cut.Handoff.Menu

open Lifetime (Key)
open Target (Layout)

variable {n : Nat} (s : CutData (Fin n)) (l : Lifetime.Loans)
  (tags : Nat) (symbols : Key → Nat) (kept : Fin n → Nat)
  (plan : Layout) (machines : Fin n → Layout.Machine) (e : Encoding (Fin n))

private def read {A : Type} [DecidableEq A] (key : Fin n → A) (column : Fin n → Nat) (k : A) :=
  ((List.finRange n).find? fun x => decide (key x = k)).map column

private theorem read_at {A : Type} [DecidableEq A] (key : Fin n → A) (column : Fin n → Nat)
    (x : Fin n) : ∃ y, key y = key x ∧ read key column (key x) = some (column y) := by
  unfold read
  cases h : (List.finRange n).find? fun y => decide (key y = key x) with
  | none => exact False.elim (List.find?_eq_none.mp h x (List.mem_finRange _) (by simp))
  | some y =>
    have eq := List.find?_some h
    exact ⟨y,of_decide_eq_true eq,rfl⟩

def save := read (fun x => (kept x,Update.key plan (machines x))) e.tag

def send (q : Key) := read (fun x => (kept x,e.tag x)) (e.packet q)

/-- The profile is either the full column or one of the single omissions. -/
def profile (prior : List Key) :=
  report s l (Update.outside s.base.ledger.live
    (Barrier.select l s.base s.base.rest (Update.outside s.base.ledger.live prior)))

theorem profile_eq (prior) : profile s l prior = report s l prior :=
  (Barrier.profile s List.mem_finRange l s.base prior).symm

def receive (prior batch : List Key) (q : Key) :=
  read (fun x => (profile s l prior x,e.packet q x)) (profile s l (prior ++ batch))

def update (prior batch : List Key) (old : Nat) (record : Nat × Option Nat) : Option Nat := do
  match Barrier.select l s.base s.base.rest batch with
  | [] => return old
  | [q] =>
    let tag ← record.2
    let symbol ← send kept e q (record.1,tag)
    receive s l e prior batch q (old,symbol)
  | _ => none

def deliver (prior batch : List Key) (old projection : Nat) (cells : List (Option Nat)) :=
  update s l kept e prior batch old (projection,save kept plan machines e (projection,cells))

/-- Even if an assignment distinguishes histories with identical live
    cells, choosing the first matching save row is lossless. A packet
    from that row works for every prior and its true next label. -/
theorem delivery
    (correct : ∀ x, plan.Represents (erase (localAt s x)) (machines x))
    (count : ∀ x y, (machines x).n = (machines y).n)
    (ok : Admits s l tags symbols kept e)
    (prior batch : List Key) (bound : prior ⊆ s.base.ledger.live)
    (sub : batch ⊆ s.base.ledger.live) (x : Fin n) :
    deliver s l kept plan machines e prior batch (report s l prior x) (kept x)
      (Update.key plan (machines x)) = some (report s l (prior ++ batch) x) := by
  by_cases empty : batch = []
  · simp [empty,deliver,update,Barrier.select]
  obtain ⟨q,mem,selected⟩ := Barrier.selected l s.base s.base.rest empty
  obtain ⟨_,det,works⟩ := ok.2 q (sub mem)
  obtain ⟨y,same,saved⟩ := read_at (fun z => (kept z,Update.key plan (machines z))) e.tag x
  have key : kept y = kept x := congrArg Prod.fst same
  have labels (d) : report s l d y = report s l d x := by
    exact congrArg Fin.val ((least s List.mem_finRange l s.base d _).mp
      (Update.retained s plan machines correct count l s.base d) y x (congrArg Prod.snd same))
  obtain ⟨z,record,sent⟩ := read_at (fun u => (kept u,e.tag u)) (e.packet q) y
  have sendEq := det z y (congrArg Prod.fst record) (congrArg Prod.snd record)
  have batchOk := (Barrier.batch_iff s List.mem_finRange l s.base batch (e.packet q)).mpr
    (by rw [selected]; exact works)
  obtain ⟨w,input,received⟩ := read_at
    (fun u => (report s l prior u,e.packet q u)) (report s l (prior ++ batch)) y
  have result : report s l (prior ++ batch) w = report s l (prior ++ batch) y :=
    congrArg Fin.val ((least s List.mem_finRange l s.base _ _).mp (batchOk prior bound) w y
      (Prod.ext (Fin.ext (congrArg Prod.fst input)) (Prod.mk.inj input).2))
  change send kept e q (kept y,e.tag y) = _ at sent
  change save kept plan machines e (kept x,Update.key plan (machines x)) = _ at saved
  simp only [deliver,update,selected,saved,Option.bind_eq_bind,Option.bind_some]
  rw [← key,sent,sendEq]
  simp only [Option.bind_some,receive,profile_eq]
  rw [← labels prior,received,result,labels]

/-- A lost update matters to full prediction precisely when omitting its
    key alone can hide a distinction. Test one omission at a time. -/
def needed (p : Menu (Fin n)) :=
  let xs := List.finRange n
  p.keys.filter fun q => xs.any fun x => xs.any fun y =>
    p.before q x == p.before q y && p.full x != p.full y

/-- The least coverage obligation for a receiver that keeps only its
    current label and permission set. This makes no ordering assumption. -/
theorem coverage (done : List Key) :
    Robust s (report s l done) l s.base s.base.ledger.live ↔
      (compile s l tags symbols kept).needed ⊆ done := by
  let u := s.base.ledger.live
  let xs := List.finRange n
  have every : ∀ x, x ∈ xs := List.mem_finRange
  have hit (q) : q ∈ (compile s l tags symbols kept).needed ↔
      q ∈ u ∧ ∃ x y, report s l (Update.outside u [q]) x = report s l (Update.outside u [q]) y ∧
        report s l u x ≠ report s l u y := by
    simp [compiled,needed,List.any_eq_true,u]
  have separates (d x y) :
      report s l d x ≠ report s l d y ↔
      ∃ k, depth s x y = some k ∧ required l s.base s.base.rest k ⊆ d := by
    simpa only [ne_eq,Fin.ext_iff,report,Barrier.index] using
      distinguished s every l s.base d x y
  rw [least s every]
  constructor
  · intro ok q mem
    obtain ⟨hq,x,y,old,diff⟩ := (hit q).mp mem
    have ne : report s l done x ≠ report s l done y :=
      fun eq => diff (congrArg Fin.val (ok x y eq))
    obtain ⟨k,gap,sub⟩ := (separates ..).mp ne
    apply Classical.byContradiction
    intro miss
    refine (separates ..).mpr ⟨k,gap,?_⟩ old
    intro r hr
    have neq : r ≠ q := by rintro rfl; exact miss (sub hr)
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hr).1,by simp [neq]⟩
  · intro covers x y old
    apply Fin.ext
    change report s l u x = report s l u y
    apply Classical.byContradiction
    intro diff
    obtain ⟨k,gap,sub⟩ := (separates ..).mp diff
    refine (separates ..).mpr ⟨k,gap,?_⟩ old
    intro q hq
    refine covers ((hit q).mpr ⟨sub hq,x,y,?_,diff⟩)
    apply Classical.byContradiction
    intro visible
    obtain ⟨j,other,rest⟩ := (separates ..).mp visible
    have eq := Option.some.inj (other.symm.trans gap)
    subst j
    have notin : q ∉ [q] := of_decide_eq_true (List.mem_filter.mp (rest hq)).2
    exact notin (by simp)

/-- Save once at the cut. Later deliveries need only the record and the
    delivered batches, which may be repeated, overlapping or reordered. -/
def applyBatches (record : Nat × Option Nat) :
    List Key → Nat → List (List Key) → Option Nat
  | _,old,[] => some old
  | prior,old,batch :: rest => do
    let next ← update s l kept e prior batch old record
    applyBatches record (prior ++ batch) next rest

theorem replay
    (correct : ∀ x, plan.Represents (erase (localAt s x)) (machines x))
    (count : ∀ x y, (machines x).n = (machines y).n)
    (ok : Admits s l tags symbols kept e)
    (x : Fin n) (prior : List Key) (batches : List (List Key))
    (bound : prior ++ batches.flatten ⊆ s.base.ledger.live) :
    applyBatches s l kept e
      (kept x, save kept plan machines e (kept x,Update.key plan (machines x)))
      prior (report s l prior x) batches =
        some (report s l (prior ++ batches.flatten) x) := by
  induction batches generalizing prior with
  | nil => simp [applyBatches]
  | cons batch rest ih =>
    rw [List.flatten_cons,← List.append_assoc] at bound ⊢
    have sub : prior ++ batch ⊆ s.base.ledger.live :=
      fun _ h => bound (List.mem_append_left _ h)
    have step := delivery s l tags symbols kept plan machines e correct count ok prior batch
      (fun _ h => sub (List.mem_append_left _ h)) (fun _ h => sub (List.mem_append_right _ h)) x
    unfold deliver at step
    rw [applyBatches,step]
    exact ih _ bound

end Koto.Port.Cut.Handoff.Menu
