import Proof.ServiceChange
import Proof.KernelErasure
import Proof.RoleExecution

/-! A recurring address can be forgotten exactly when the remaining worker
    and its host can never distinguish it. The host supplies an observation
    at each address. Polls expose the offer and both committed successors. -/
namespace Koto.RoleCompact
open Branch (Code)
open EndpointTarget (Row)
open Role (Poll target run)

structure Table where
  code : Code
  labels : List (Nat ⊕ Role.ServiceChange.Cursor)

def turns (code : Code) (phases : List Nat) : Table := ⟨code, phases.map Sum.inl⟩

def serviceTable (image : Role.ServiceChange.Image) : Table :=
  ⟨image.code, image.labels.map Sum.inr⟩

/-- Validate the position used to select a wire slot. Cleanup instructions
    run after the last slot. Only a committed send or receive advances it. -/
def aligned (width : Nat) (code : Code) (phases : List Nat) : Bool :=
  0 < width && phases.length == code.length && phases[0]? == some 0 &&
  (List.range code.length).all fun i =>
    match phases[i]?, code[i]? with
    | some p, some inst =>
      let r := EndpointTarget.row i inst
      let next := match inst with
        | .receive .. | .action (.send _) _ => (p + 1) % width
        | _ => 0
      p < width && phases[r.yes]? == some next && phases[r.no]? == some next
    | _, _ => false

def Table.row (g : Table) (i : Nat) : Row :=
  ((g.code[i]?).map (EndpointTarget.row i)).getD ⟨0, i, i⟩

def Table.observe (g : Table) (i : Nat) := (g.labels[i]?, (g.row i).offer)

def Table.step (g : Table) (b : Bool) (i : Nat) :=
  if b then (g.row i).yes else (g.row i).no

def Table.view (g : Table) : Kernel.View Nat where
  test t := ∃ o, t = fun i => decide (g.observe i = o)
  unary f := ∃ b, f = g.step b
  binary _ := False

/-- Each round separates the preceding observations by one further poll.
    Names are internal to the checker. Only equality of names matters. -/
def Table.refine (g : Table) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let prev := g.refine n
    let keys := (List.range g.code.length).map fun i =>
      (g.observe i, prev[g.step true i]?, prev[g.step false i]?)
    keys.map fun key => keys.idxOf key

structure Map where
  src : Table
  dst : Table
  ids : List Nat

def Map.addr (m : Map) (i : Nat) := m.ids[i]?.getD 0

def Map.edge (m : Map) (i : Nat) (b : Bool) :=
  decide (m.src.step b i < m.src.code.length ∧
    m.addr (m.src.step b i) = m.dst.step b (m.addr i))

def Map.point (m : Map) (i : Nat) :=
  decide (m.addr i < m.dst.code.length ∧
    m.src.observe i = m.dst.observe (m.addr i)) && m.edge i true && m.edge i false

/-- The proposed numbering must commute with all polls and cover the target.
    A separate finite calculation must distinguish every pair of target rows. -/
def Map.check (m : Map) (depth : Nat) : Bool :=
  let names := m.dst.refine depth
  decide (0 < m.src.code.length ∧ m.addr 0 = 0 ∧ m.ids.length = m.src.code.length ∧
    m.src.labels.length = m.src.code.length ∧ m.dst.labels.length = m.dst.code.length) &&
  (List.range m.src.code.length).all m.point &&
  (List.range m.dst.code.length).all (fun j =>
    decide (m.ids.idxOf j < m.src.code.length ∧ m.addr (m.ids.idxOf j) = j ∧ names[j]? = some j))

namespace Map
variable {m : Map} {depth i j : Nat}

private theorem point_ok (ok : m.check depth = true) (hi : i < m.src.code.length) :
    (m.addr i < m.dst.code.length ∧ m.src.observe i = m.dst.observe (m.addr i)) ∧
    ∀ b, m.src.step b i < m.src.code.length ∧
      m.addr (m.src.step b i) = m.dst.step b (m.addr i) := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.1.2 i (List.mem_range.mpr hi)
  simp only [point, edge, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, fun b => by cases b; exact h.2; exact h.1.2⟩

theorem onto (ok : m.check depth = true) (hj : j < m.dst.code.length) :
    m.ids.idxOf j < m.src.code.length ∧ m.addr (m.ids.idxOf j) = j ∧
      (m.dst.refine depth)[j]? = some j := by
  rw [check, Bool.and_eq_true, List.all_eq_true] at ok
  exact of_decide_eq_true (ok.2 j (List.mem_range.mpr hj))

private def Related (m : Map) (i j : Nat) :=
  i = j ∨ (i < m.src.code.length ∧ j < m.src.code.length ∧ m.addr i = m.addr j)

private theorem stable (ok : m.check depth = true) : m.src.view.Stable m.Related where
  refl _ := .inl rfl
  test := by
    rintro _ ⟨o,rfl⟩ x y (rfl | ⟨hx,hy,e⟩)
    · rfl
    · simp only [(point_ok ok hx).1.2, (point_ok ok hy).1.2, e]
  unary := by
    rintro _ ⟨b,rfl⟩ x y (rfl | ⟨hx,hy,e⟩)
    · exact .inl rfl
    · obtain ⟨u,p⟩ := (point_ok ok hx).2 b
      obtain ⟨v,q⟩ := (point_ok ok hy).2 b
      exact .inr ⟨u,v,by rw [p,q,e]⟩
  binary h := False.elim h

private theorem observe_eq (g : Table) (h : g.view.Same i j) : g.observe i = g.observe j := by
  simpa using h _ (.ask ⟨g.observe j, rfl⟩)

private theorem names_eq (ok : m.check depth = true) (n : Nat)
    (hi : i < m.src.code.length) (hj : j < m.src.code.length)
    (h : m.src.view.Same i j) :
    (m.dst.refine n)[m.addr i]? = (m.dst.refine n)[m.addr j]? := by
  induction n generalizing i j with
  | zero => simp [Table.refine]
  | succ n ih =>
    have ai := point_ok ok hi
    have aj := point_ok ok hj
    have head : m.dst.observe (m.addr i) = m.dst.observe (m.addr j) :=
      ai.1.2.symm.trans ((observe_eq _ h).trans aj.1.2)
    have child (b : Bool) :
        (m.dst.refine n)[m.dst.step b (m.addr i)]? =
          (m.dst.refine n)[m.dst.step b (m.addr j)]? := by
      rw [← (ai.2 b).2, ← (aj.2 b).2]
      exact ih (ai.2 b).1 (aj.2 b).1 (m.src.view.stable.unary ⟨b, rfl⟩ i j h)
    simp only [Table.refine, List.getElem?_map, List.getElem?_range ai.1.1,
      List.getElem?_range aj.1.1, Option.map_some, head, child]

/-- Exact for arbitrary continuations. The refinement count certifies
    separation only. Preservation has no limit on the number of polls. -/
theorem exact_iff (ok : m.check depth = true) (hi : i < m.src.code.length)
    (hj : j < m.src.code.length) :
    m.addr i = m.addr j ↔ m.src.view.Same i j := by
  refine ⟨fun e => (stable ok).le (.inr ⟨hi,hj,e⟩), fun h => ?_⟩
  have u := (onto ok (point_ok ok hi).1.1).2.2
  have v := (onto ok (point_ok ok hj).1.1).2.2
  exact Option.some.inj (u.symm.trans ((names_eq ok depth hi hj h).trans v))

/-- Every lossless encoding of these observations needs a distinct value
    for each compact address, even if the encoding uses another type. -/
theorem minimal {U : Type} {c : Kernel.Conversion Nat U} (ok : m.check depth = true)
    (lossless : m.src.view.Keeps c) :
    Function.Injective (fun j : Fin m.dst.code.length => c.encode (m.ids.idxOf j.val)) := by
  intro x y e
  have a := onto ok x.isLt
  have b := onto ok y.isLt
  exact Fin.ext (a.2.1.symm.trans (((exact_iff ok a.1 b.1).mpr
    (lossless.separates e)).trans b.2.1))

/-- Lookup is partial on natural literals. The missing case is unreachable
    from an installed address and needs no extra row in the worker. -/
def conversion (m : Map) : Kernel.Conversion Nat (Option Nat) where
  encode i := m.ids[i]?
  decode j := j.elim m.src.code.length (fun k => m.ids.idxOf k)

private theorem lengths (ok : m.check depth = true) :
    m.ids.length = m.src.code.length ∧ m.src.labels.length = m.src.code.length := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.2.2.1, ok.1.1.2.2.2.1⟩

private theorem absent (ok : m.check depth = true) (hi : m.src.code.length ≤ i)
    (hj : m.src.code.length ≤ j) : m.src.view.Same i j := by
  intro t p
  induction p with
  | ask a =>
    obtain ⟨o,rfl⟩ := a
    have a : m.src.labels.length ≤ i := by rwa [(lengths ok).2]
    have b : m.src.labels.length ≤ j := by rwa [(lengths ok).2]
    simp [Table.observe, Table.row, List.getElem?_eq_none hi, List.getElem?_eq_none hj,
      List.getElem?_eq_none a, List.getElem?_eq_none b]
  | map f _ ih =>
    obtain ⟨b,rfl⟩ := f
    simpa [Table.step, Table.row, List.getElem?_eq_none hi, List.getElem?_eq_none hj] using ih
  | left f | right f => exact False.elim f

private theorem present (ok : m.check depth = true) (hi : i < m.src.code.length) :
    m.conversion.encode i = some (m.addr i) := by
  have h : i < m.ids.length := by rwa [(lengths ok).1]
  simp [conversion, addr, List.getElem?_eq_getElem h]

theorem keeps (ok : m.check depth = true) : m.src.view.Keeps m.conversion := by
  intro x
  by_cases hx : x < m.src.code.length
  · have a := onto ok (point_ok ok hx).1.1
    rw [present ok hx]
    exact (exact_iff ok hx a.1).mp a.2.1.symm
  · have he : m.ids.length ≤ x := by rw [(lengths ok).1]; exact Nat.le_of_not_lt hx
    simpa [conversion, List.getElem?_eq_none he] using absent ok (Nat.le_of_not_lt hx) (Nat.le_refl _)

theorem visible (ok : m.check depth = true) : m.src.view.Public m.conversion.encode := by
  intro x y h
  have label := congrArg Prod.fst (observe_eq _ h)
  have eq : x < m.src.code.length ↔ y < m.src.code.length := by
    change m.src.labels[x]? = m.src.labels[y]? at label
    have same : m.src.labels.length ≤ x ↔ m.src.labels.length ≤ y := by
      rw [← List.getElem?_eq_none_iff, ← List.getElem?_eq_none_iff, label]
    rw [(lengths ok).2] at same
    exact by simpa using not_congr same
  by_cases hx : x < m.src.code.length
  · rw [present ok hx, present ok (eq.mp hx), (exact_iff ok hx (eq.mp hx)).mpr h]
  · have a : m.ids.length ≤ x := by rw [(lengths ok).1]; exact Nat.le_of_not_lt hx
    have b : m.ids.length ≤ y := by rw [(lengths ok).1]; exact Nat.le_of_not_lt (mt eq.mpr hx)
    simp [conversion, List.getElem?_eq_none a, List.getElem?_eq_none b]

/-- Recheck just the added primitives to reuse the same address map. -/
theorem reuse_iff (ok : m.check depth = true) (extra : Kernel.View Nat) :
    (m.src.view.link extra).Keeps m.conversion ↔ extra.Stable m.src.view.Same :=
  (keeps ok).reuse_iff (visible ok) extra

private theorem poll (g : Table) (h : i < g.code.length) (q : Poll) :
    target g.code q i = some ((g.observe i).2, if q.commit then g.step q.bit i else i) := by
  simp [target, EndpointTarget.fetch, Table.observe, Table.step, Table.row,
    List.getElem?_eq_getElem h, Row.next]

/-- Agreement at any reachable cut, including a blocked poll and the very
    next successful retry. The final address and host observation commute. -/
theorem history (ok : m.check depth = true) (hi : i < m.src.code.length) (qs : List Poll) :
    ∃ ops k, run (target m.src.code) i qs = some (ops, k) ∧
      run (target m.dst.code) (m.addr i) qs = some (ops, m.addr k) ∧
      k < m.src.code.length ∧ m.src.observe k = m.dst.observe (m.addr k) := by
  induction qs generalizing i with
  | nil => exact ⟨[],i,rfl,rfl,hi,(point_ok ok hi).1.2⟩
  | cons q qs ih =>
    have a := point_ok ok hi
    let next := if q.commit then m.src.step q.bit i else i
    have h : next < m.src.code.length ∧
        m.addr next = if q.commit then m.dst.step q.bit (m.addr i) else m.addr i := by
      dsimp [next]
      split
      · exact a.2 q.bit
      · exact ⟨hi,rfl⟩
    obtain ⟨ops,k,u,v,hk,e⟩ := ih h.1
    refine ⟨(m.src.observe i).2 :: ops, k, ?_, ?_, hk, e⟩
    · rw [run, poll _ hi]
      change (Option.bind (some ((m.src.observe i).2, next)) _) = _
      simp [u]
    · rw [run, poll _ a.1.1, ← h.2, ← a.1.2]
      simp [v]

theorem start (ok : m.check depth = true) : 0 < m.src.code.length ∧ m.addr 0 = 0 := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2.1⟩

open Installed (drive)
open EndpointTarget (table)
open Role

/-- Conversion at a cut commutes with the entire remaining report. An
    invalid event sequence stays invalid, in either direction. -/
theorem drive_eq (ok : m.check depth = true) (hi : i < m.src.code.length)
    (slots : Installed.Slots) (events : List BranchExecution.Event) :
    drive (table m.dst.code) slots (m.addr i) events =
      (drive (table m.src.code) slots i events).map m.addr := by
  obtain ⟨ops,k,a,b,_⟩ := history ok hi (Execution.polls events)
  apply Option.ext
  intro j
  simp only [Execution.drive_iff, a, b, Option.map_eq_some_iff,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨named,offered,rfl⟩
    exact ⟨k,⟨named,offered,rfl⟩,rfl⟩
  · rintro ⟨_,⟨named,offered,rfl⟩,rfl⟩
    exact ⟨named,offered,rfl⟩

/-- Both workers explain the same source run using one replay of the live
    owner, including any outstanding loan at the final cut. -/
theorem installed {s : Role.Spec} {full packed : Role.Entries} {slots loans events h}
    (ok : m.check depth = true) (a : Role.check s m.src.code full = true)
    (b : Role.check s m.dst.code packed = true) (schema : Installed.fits slots s.owned)
    (driver : drive (table m.dst.code) slots 0 events = some j)
    (owner : Installed.replay loans (Execution.initial s) events = some h) :
    ∃ k, m.addr k = j ∧ Execution.Result s m.src.code full slots loans events k h ∧
      Execution.Result s m.dst.code packed slots loans events j h := by
  have eq := drive_eq ok (start ok).1 slots events
  rw [(start ok).2, driver] at eq
  obtain ⟨k,old,e⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨k,e,Execution.soundness a schema old owner,Execution.soundness b schema driver owner⟩

end Map
end Koto.RoleCompact
