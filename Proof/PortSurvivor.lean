import Proof.PortExtension

/-! Construct two histories at a fixed checkpoint. After a common
    prefix, one survivor can belong to any member of a connected set.
    A final send can hide a difference in the two sets of survivors. -/

namespace Koto.Port.Cut.Handoff.Receipts
namespace Layout

variable {l : Layout} {h : History} {x : Region} {r : Rule} {j : Nat}

private theorem admit (mem : r ∈ l.rules) : l.admits (.retire r.mask) = true := by
  simp only [admits,select,List.find?_isSome]
  exact ⟨r,mem,by simp [same,List.all_eq_true]⟩

def Quiet (l : Layout) (b : Capacity) :=
  ∀ r ∈ l.rules, b.atSet (group r.mask) = 0

/-- A common continuation for the two histories. No assumption about
    the eventual arrival of a report is needed to exhibit a suffix. -/
theorem drain (ok : (capacity h).ok = true) :
    ∃ w : History, w.all l.admits = true ∧ (capacity (h ++ w)).ok = true ∧
      l.Quiet (capacity (h ++ w)) := by
  suffices ∀ n, (capacity h).atSet full ≤ n → ∃ w : History, w.all l.admits = true ∧
      (capacity (h ++ w)).ok = true ∧ l.Quiet (capacity (h ++ w)) from this _ (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih =>
    intro bound
    by_cases quiet : l.Quiet (capacity h)
    · exact ⟨[],rfl,by simpa using ok,by simpa using quiet⟩
    simp only [Quiet,Classical.not_forall] at quiet
    obtain ⟨d,mem,nonzero⟩ := quiet
    have pos := Nat.pos_of_ne_zero nonzero
    have nextOK : (capacity (h ++ [.retire d.mask])).ok = true := by
      simp [next,Capacity.step,Capacity.take,pos,ok]
    have less : (capacity (h ++ [.retire d.mask])).atSet full < n := by
      have all := (capacity_complete h ok).1.mono
        (show Sub (group d.mask) full by simp [Sub,full])
      have eq : union full (group d.mask) = full := by funext; simp [union,full]
      simp only [next,Capacity.step,Capacity.take,eq]
      omega
    obtain ⟨w,known,live,clear⟩ := ih _ less nextOK (Nat.le_refl _)
    exact ⟨.retire d.mask :: w,by simp [admit mem,known],by simpa using live,by simpa using clear⟩

/-- A singleton can grow by any class sharing an admitted report
    with one of the current members. -/
def joined (l : Layout) (x : Region) (j : Nat) :=
  decide (j < l.size) && l.rules.any (fun d => d.mask.contains j && x.any d.mask.contains)

inductive Connected (l : Layout) : Region → Prop where
  | start (i : Nat) : i < l.size → Connected l [i]
  | grow {x : Region} {j : Nat} : Connected l x → l.joined x j = true → Connected l (j :: x)
  | reorder {x y : Region} : Connected l x → same x y = true → Connected l y

/-- Grow along old reports, keeping candidates inside the proposed
    piece. The final set equality is checked independently of the order. -/
private def reach (l : Layout) (x : Region) : Nat → Region → Region
  | 0, ys => ys
  | n+1, ys =>
    match x.find? (fun i => !ys.contains i && l.joined ys i) with
    | none => ys
    | some i => reach l x n (i :: ys)

def connected (l : Layout) : Region → Bool
  | [] => false
  | i :: xs => decide (i < l.size) && same (l.reach (i :: xs) xs.length [i]) (i :: xs)

theorem connected_sound {l : Layout} {x : Region} (test : l.connected x = true) :
    l.Connected x := by
  have grow (n) (ys : Region) (start : l.Connected ys) : l.Connected (l.reach x n ys) := by
    induction n generalizing ys with
    | zero => exact start
    | succ n ih =>
      rw [reach]
      split
      · exact start
      · next i e =>
          have edge := List.find?_some (p := fun j => !ys.contains j && l.joined ys j) e
          exact ih _ (.grow start (Bool.and_eq_true_iff.mp edge).2)
  cases x with
  | nil => contradiction
  | cons i xs =>
    obtain ⟨lt,same⟩ := Bool.and_eq_true_iff.mp test
    exact .reorder (grow xs.length [i] (.start i (of_decide_eq_true lt))) same

def Survivor (b : Capacity) (x : Region) (p : Capacity) :=
  p.ok = true ∧ ∀ a, p.atSet a = b.atSet a + if x.any a then 1 else 0

private theorem quiet_union {b : Capacity} (law : b.Lawful) (quiet : l.Quiet b)
    (mem : r ∈ l.rules) (a : Mask) : b.atSet (union a (group r.mask)) = b.atSet a := by
  have u := law.submod a (group r.mask)
  have v := quiet r mem
  have w := law.mono (show Sub a (union a (group r.mask)) by simp [Sub,union]; grind)
  omega

theorem survivor (ok : (capacity h).ok = true) (quiet : l.Quiet (capacity h))
    (conn : l.Connected x) :
    ∃ w : History, w.all l.admits = true ∧ Survivor (capacity h) x (capacity (h ++ w)) := by
  induction conn with
  | start i lt =>
    exact ⟨[.send i],by simp [admits,lt],by simp [Survivor,next,Capacity.step,Capacity.add,ok]⟩
  | @reorder x y _ eq ih =>
    obtain ⟨w,known,live,rank⟩ := ih
    refine ⟨w,known,live,fun a => ?_⟩
    have mem (i) : i ∈ x ↔ i ∈ y := by
      simpa [group] using Bool.eq_iff_iff.mp (congrFun (same_eq eq) i)
    simp [rank, List.any_eq_true,mem]
  | @grow x j _ link ih =>
    obtain ⟨w,known,live,rank⟩ := ih
    simp only [joined,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at link
    obtain ⟨lt,d,mem,hit,i,inside,touch⟩ := link
    have member : group d.mask j = true := hit
    have meets (a : Mask) : x.any (union a (group d.mask)) = true :=
      List.any_eq_true.mpr ⟨i,inside,by simp only [union,group,touch,Bool.or_true]⟩
    refine ⟨w ++ [.send j,.retire d.mask],by simp [known,admits,lt,show
      (l.select d.mask).isSome = true from admit mem],?_⟩
    rw [← List.append_assoc,show [.send j,.retire d.mask] =
      ([.send j] : History) ++ [.retire d.mask] from rfl,← List.append_assoc,next,next]
    constructor
    · simp [Capacity.step,Capacity.take,Capacity.add,live,member]
    · intro a
      simp only [Capacity.step,Capacity.take,Capacity.add,rank,meets,
        quiet_union (capacity_complete h ok).1 quiet mem,List.any_cons]
      have yes : union a (group d.mask) j = true := by simp [union,member]
      by_cases sj : a j = true <;> by_cases sx : x.any a = true <;> simp [yes,sj,sx] <;> omega


variable {b p q : Capacity}

private theorem floor_unit (base : b.Lawful) (state : Survivor b x p) (ne : x ≠ [])
    (a : Mask) : p.floor a = b.floor a + if x.all a then 1 else 0 := by
  have total : x.any full = true := by
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ ne
    exact List.any_eq_true.mpr ⟨i,m,rfl⟩
  have outsideEq : x.any (outside a) = !x.all a := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,outside,List.all_eq_false]
  have bound := base.mono (show Sub (outside a) full by simp [Sub,full])
  simp only [Capacity.floor,state.2,total,outsideEq]
  by_cases yes : x.all a = true <;> simp [yes] <;> omega

/-- The final send supplies bit j on both sides. Removing any other
    class leaves the containment test unchanged between the two rows. -/
private theorem covered_cell (base : b.Lawful) (left : Survivor b x p)
    (right : Survivor b (j :: x) q) (ne : x ≠ []) (lp : p.Lawful) (lq : q.Lawful)
    {a : Mask} (sealed : x.all a = true → a j = true) :
    (p.add j).row a = (q.add j).row a := by
  have eq (z : Mask) (cover : x.all z = true → z j = true) : p.floor z = q.floor z := by
    rw [floor_unit base left ne,floor_unit base right (by simp)]
    simp only [List.all_cons,Bool.and_eq_true]
    grind
  rw [Capacity.row_add lp,Capacity.row_add lq]
  have rest (i) (absent : i ≠ j ∨ a j = false) :
      p.floor (minus a (single i)) = q.floor (minus a (single i)) := by
    apply eq
    intro all
    have hit := sealed (List.all_eq_true.mpr fun k m =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all k m)).1)
    simp [minus,inter,outside,single,hit]
    grind
  cases bit : a j with
  | true =>
    simp only [↓reduceIte]
    refine Cell.ext (congrArg Nat.succ (eq a sealed)) fun i => ?_
    by_cases same : i = j
    · simp [Cell.issue,union,single,same]
    · simp only [Cell.issue,Capacity.row,union,eq a sealed,rest i (.inl same)]
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    refine Cell.ext (eq a sealed) fun i => ?_
    simp only [Capacity.row,eq a sealed,rest i (.inr bit)]

/-- Every stored row containing x also contains j. -/
def implies (l : Layout) (x : Region) (j : Nat) :=
  l.slots.all fun i => !(x.all (l.region i).contains) || (l.region i).contains j

private theorem indistinguishable {g f : History} (base : b.Lawful)
    (left : Survivor b x (capacity g)) (right : Survivor b (j :: x) (capacity f))
    (ne : x ≠ []) (cover : l.implies x j = true)
    (verified : l.checked = true) (vg : (g ++ [TrafficEvent.send j]).all l.admits = true)
    (vf : (f ++ [TrafficEvent.send j]).all l.admits = true) :
    l.run (g ++ [TrafficEvent.send j]) = l.run (f ++ [TrafficEvent.send j]) := by
  have rg := represents verified vg
  have rf := represents verified vf
  have og : (capacity (g ++ [TrafficEvent.send j])).ok = true := by
    simp [next,Capacity.step,Capacity.add,left.1]
  have of' : (capacity (f ++ [TrafficEvent.send j])).ok = true := by
    simp [next,Capacity.step,Capacity.add,right.1]
  rw [rebuild vg,rebuild vf,rg.1,rf.1,og,of']
  refine congrArg (Table.mk true) (List.map_congr_left fun k m => ?_)
  rw [rg.2 og k m,rf.2 of' k m,next,next]
  refine covered_cell base left right ne (capacity_complete _ left.1).1
    (capacity_complete _ right.1).1 ?_
  intro hit
  have test := List.all_eq_true.mp cover k m
  change x.all (l.region k).contains = true at hit
  change (l.region k).contains j = true
  simpa only [hit,Bool.not_true,Bool.false_or] using test

end Layout

namespace Extension
open Layout

/-- One function of the old table must serve at every valid cut at or
    after this prefix. A worker may choose that function at the prefix. -/
def Total (u : Extension) (l : Layout) (h : History) : Prop :=
  ∃ f : Table → Table, ∀ later : History, (h ++ later).all l.admits = true →
    (l.run (h ++ later)).ok = true → f (l.run (h ++ later)) = u.layout.run (h ++ later)

variable {l : Layout} {u : Extension} {h : History}

/-- Grow one survivor inside a requested row. Allow the same
    survivor to be outside, then send that outside class on both sides.
    The rows agree in the old table and disagree in the requested row. -/
theorem hidden (check : u.checked l = true) (verified : l.checked = true)
    (valid : h.all l.admits = true) (ok : (l.run h).ok = true)
    {x j k} (mem : k ∈ u.layout.slots) (ne : x ≠ []) (conn : l.Connected x)
    (link : l.joined x j = true) (cover : l.implies x j = true)
    (inside : x.all (u.layout.region k).contains = true) (miss : j ∉ u.layout.region k) :
    ¬u.Total l h := by
  rintro ⟨convert,total⟩
  have old := (represents verified valid).1.symm.trans ok
  obtain ⟨d,known,live,quiet⟩ := drain (l := l) old
  have law := (capacity_complete _ live).1
  obtain ⟨a,ka,ra⟩ := survivor live quiet conn
  obtain ⟨b,kb,rb⟩ := survivor live quiet (.grow conn link)
  have send : l.admits (.send j) = true := (Bool.and_eq_true_iff.mp link).1
  have after (w : History) (kw : w.all l.admits = true)
      (vw : (capacity (h ++ d ++ w)).ok = true) :
      let g := h ++ d ++ w ++ [TrafficEvent.send j]
      g.all l.admits = true ∧ convert (l.run g) = u.layout.run g := by
    have vg : (h ++ d ++ w ++ [TrafficEvent.send j]).all l.admits = true := by
      simp [valid,known,kw,send]
    have good := (represents verified vg).1
    rw [next] at good
    have enough : (l.run (h ++ d ++ w ++ [TrafficEvent.send j])).ok = true := good.trans vw
    refine ⟨vg,?_⟩
    simpa only [List.append_assoc] using total (d ++ w ++ [TrafficEvent.send j])
      (by simpa only [List.append_assoc] using vg) (by simpa only [List.append_assoc] using enough)
  obtain ⟨va,ca⟩ := after a ka ra.1
  obtain ⟨vb,cb⟩ := after b kb rb.1
  have same := congrArg convert (indistinguishable law ra rb ne cover verified va vb)
  rw [ca,cb] at same
  have checked : u.layout.checked = true := by
    simp only [Extension.checked,Bool.and_eq_true] at check
    exact check.1.1.1
  have mismatch := congrArg (fun t => (t.read k).count) same
  have read (w : History) (kw : w.all l.admits = true) (ow : (capacity w).ok = true) :=
    (represents checked (includes check kw)).2 ow k mem
  rw [read _ va (by simpa only [next,Capacity.step,Capacity.add] using ra.1),
      read _ vb (by simpa only [next,Capacity.step,Capacity.add] using rb.1),next,next] at mismatch
  have absent : group (u.layout.region k) j = false := by simp [group,miss]
  simp only [Capacity.step,Capacity.row,Capacity.floor_add (capacity_complete _ ra.1).1,
    Capacity.floor_add (capacity_complete _ rb.1).1,floor_unit law ra ne,
    floor_unit law rb (by simp),List.all_cons,absent,Bool.false_and,
    show x.all (group (u.layout.region k)) = true from inside] at mismatch
  simp at mismatch

end Extension

end Koto.Port.Cut.Handoff.Receipts
