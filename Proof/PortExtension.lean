import Proof.PortMonitor

/-! Changing receipt menus between two events. Recover the new table
    from the old one only when the old rows determine every required cell. -/

namespace Koto.Port.Cut.Handoff.Receipts

namespace Capacity

variable {r : Capacity} {a b : Mask}

theorem supported (r : Capacity) (a : Mask) : Sub (r.row a).bits a := by
  intro i bit
  by_cases h : a i = false
  case neg => simpa using h
  have same : minus a (single i) = a := by
    funext j
    by_cases e : j = i <;> simp [minus,inter,outside,single,e,h]
  simp [row,same] at bit

/-- For nested regions, equality of counts forces equality of all bits. -/
theorem row_eq (law : r.Lawful) (sub : Sub a b) (eq : r.floor a = r.floor b) :
    r.row a = r.row b := by
  refine Cell.ext eq fun i => Bool.eq_iff_iff.mpr ⟨bits_mono law sub i,fun bit => ?_⟩
  have smaller : Sub (minus a (single i)) (minus b (single i)) :=
    fun j m => Bool.and_eq_true_iff.mpr ⟨sub j (Bool.and_eq_true_iff.mp m).1,
      (Bool.and_eq_true_iff.mp m).2⟩
  simp only [row,decide_eq_true_eq] at bit ⊢
  exact eq.symm ▸ Nat.lt_of_le_of_lt (floor_mono law smaller) bit

private theorem trim (law : r.Lawful) (ds : Region)
    (absent : ∀ i ∈ ds, (r.row a).bits i = false) :
    r.row (minus a (group ds)) = r.row a := by
  induction ds with
  | nil =>
    have e : minus a (group []) = a := by funext; simp [minus,inter,outside,group]
    rw [e]
  | cons i ds ih =>
    have eq : minus a (group (i :: ds)) = minus (minus a (group ds)) (single i) := by
      funext j
      by_cases e : j = i <;> simp [minus,inter,outside,group,single,e]
    have bit : (r.row (minus a (group ds))).bits i = false := by
      rw [ih (fun j mem => absent j (by simp [mem]))]
      exact absent i (by simp)
    rw [eq]
    refine Eq.trans (row_eq law (minus_sub _ _) (Nat.le_antisymm
      (floor_mono law (minus_sub _ _)) ?_)) (ih (fun j mem => absent j (by simp [mem])))
    simpa [row] using bit

/-- A row whose essential labels fit inside the target is a lower bound,
    and is itself the answer if the bound is attained. -/
theorem fits (law : r.Lawful) {u : Region} (inside : Sub (r.row (group u)).bits b) :
    r.floor (group u) ≤ r.floor b ∧
    (r.floor (group u) = r.floor b → r.row (group u) = r.row b) := by
  let ds := u.filter fun i => !b i
  have e := trim (a := group u) law ds (by
    intro i m
    have bad := (List.mem_filter.mp m).2
    have := inside i
    grind)
  have sub : Sub (minus (group u) (group ds)) b := by
    intro i
    simp [minus,inter,outside,group,ds]
    grind
  have c : r.floor (minus (group u) (group ds)) = r.floor (group u) := congrArg Cell.count e
  exact ⟨c ▸ floor_mono law sub,fun h => e.symm.trans (row_eq law sub (c.trans h))⟩

theorem empty_row (r : Capacity) : r.row (group []) = Cell.nil := by
  have e : group [] = empty := by funext; simp [group,empty]
  have diff (i) : minus empty (single i) = empty := by funext; simp [minus,inter,empty]
  rw [e]
  apply Cell.ext <;> simp [Cell.nil,row,floor,diff,show outside empty = full from rfl,empty]

/-- Disjoint sets account for distinct occurrences, even when an earlier
    report could have retired from either set. -/
theorem pack (law : r.Lawful) (sep : Apart a b) :
    r.floor a + r.floor b ≤ r.floor (union a b) := by
  have e : inter a b = empty := by
    funext i
    cases m : a i <;> simp [inter,empty,m,sep i]
  have sup := floor_super law a b
  simpa [e,show r.floor empty = 0 by simp [floor,show outside empty = full from rfl]] using sup

end Capacity

namespace Cell

/-- A lower bound retains only essential labels. Its count can be
    incomplete. Once it reaches the answer its bits are exact. -/
def Lower (p : Cell) (r : Capacity) (a : Mask) :=
  Sub p.bits a ∧ p.count ≤ r.floor p.bits ∧ Sub p.bits (r.row p.bits).bits

variable {r : Capacity} {a : Mask} {p q : Cell}

theorem zero_lower (r : Capacity) (a : Mask) : Cell.nil.Lower r a := by
  simp [Lower,Cell.nil,empty,Sub]

theorem Lower.tight (ok : p.Lower r a) (law : r.Lawful) :
    p.count ≤ r.floor a ∧ (r.floor a ≤ p.count → p = r.row a) := by
  have m := Capacity.floor_mono law ok.1
  refine ⟨Nat.le_trans ok.2.1 m,fun eq => ?_⟩
  have le := ok.2.1
  rw [← Capacity.row_eq law ok.1 (by omega)]
  exact Cell.ext (by change p.count = r.floor p.bits; omega)
    fun i => Bool.eq_iff_iff.mpr ⟨ok.2.2 i,r.supported _ i⟩

theorem Lower.merge (ok : p.Lower r a) (also : q.Lower r a)
    (law : r.Lawful) (sep : Apart p.bits q.bits) : (p.merge q).Lower r a := by
  have l : Sub p.bits (p.merge q).bits := by simp [Sub,Cell.merge,union]; grind
  have h : Sub q.bits (p.merge q).bits := by simp [Sub,Cell.merge,union]; grind
  refine ⟨?_,Nat.le_trans (Nat.add_le_add ok.2.1 also.2.1) (Capacity.pack law sep),?_⟩
  · intro i hit
    exact (Bool.or_eq_true_iff.mp hit).elim (ok.1 i) (also.1 i)
  · intro i hit
    exact (Bool.or_eq_true_iff.mp hit).elim
      (fun bit => Capacity.bits_mono law l i (ok.2.2 i bit))
      (fun bit => Capacity.bits_mono law h i (also.2.2 i bit))

def fits (p : Cell) (u : Region) (a : Mask) := u.all fun i => !p.bits i || a i

def accumulate (p q : Cell) (u : Region) (fits : Bool) : Cell :=
  if !fits then p
  else if u.all (fun i => !q.bits i || !p.bits i) then p.merge q
  else if p.count < q.count then q else p

theorem grows (p q : Cell) (u : Region) (fits : Bool) :
    p.count ≤ (p.accumulate q u fits).count := by
  unfold accumulate
  split
  · exact Nat.le_refl _
  split
  · exact Nat.le_add_right _ _
  split <;> omega

variable {u : Region}

theorem fits_iff : (r.row (group u)).fits u a = true ↔ Sub (r.row (group u)).bits a := by
  simp only [fits,List.all_eq_true,Sub]
  constructor
  · intro h i bit
    simpa [bit] using h i (by simpa [group] using r.supported _ i bit)
  · intro h i _
    cases e : (r.row (group u)).bits i
    · rfl
    · simpa using h i e

theorem row_lower (law : r.Lawful) (inside : Sub (r.row (group u)).bits a) :
    (r.row (group u)).Lower r a := by
  let v := r.row (group u)
  have self : Sub v.bits v.bits := fun _ hit => hit
  obtain ⟨le,e⟩ := Capacity.fits law self
  have eq := e (Nat.le_antisymm le (Capacity.floor_mono law (r.supported _)))
  exact ⟨inside,le,by change Sub v.bits (r.row v.bits).bits; rw [← eq]; exact self⟩

theorem Lower.accumulate (ok : p.Lower r a) (law : r.Lawful) :
    let v := r.row (group u)
    (p.accumulate v u (v.fits u a)).Lower r a := by
  dsimp only [Cell.accumulate]
  split
  · exact ok
  next h =>
    have inside : Sub (r.row (group u)).bits a := fits_iff.mp (by simpa using h)
    let v := r.row (group u)
    have good := row_lower law inside
    split
    · next apart =>
        refine ok.merge good law (fun i bit => ?_)
        cases b : v.bits i
        · rfl
        · have m : i ∈ u := by simpa [group] using r.supported _ i b
          have := List.all_eq_true.mp apart i m
          simp [bit,show (r.row (group u)).bits i = true from b] at this
    · split
      · exact good
      · exact ok

end Cell

/-- Count guaranteed occurrences on each side of the requested region.
    A containing row may give a sharper upper bound. -/
structure Bounds where
  low : Cell
  other : Cell
  high : Nat

namespace Bounds

def start (top : Cell) : Bounds := ⟨Cell.nil,Cell.nil,top.count⟩

def includeRow (n : Nat) (x u : Region) (b : Bounds) (p : Cell) : Bounds :=
  let fits := p.fits u (group x)
  let rest := p.fits u (minus (group (List.range n)) (group x))
  let covers := x.all u.contains
  ⟨b.low.accumulate p u fits, b.other.accumulate p u rest,
   if covers then min b.high (if fits then p.count else p.count - 1) else b.high⟩

def Valid (b : Bounds) (r : Capacity) (a top : Mask) :=
  b.low.Lower r a ∧ b.other.Lower r (minus top a) ∧ r.floor a ≤ b.high

variable {r : Capacity} {x u : Region} {n : Nat}

theorem initial {a : Mask} (law : r.Lawful) (sub : Sub (group x) a) :
    (start (r.row a)).Valid r (group x) a :=
  ⟨Cell.zero_lower _ _,Cell.zero_lower _ _,Capacity.floor_mono law sub⟩

theorem include_valid (law : r.Lawful) {b : Bounds}
    (ok : b.Valid r (group x) (group (List.range n))) :
    (includeRow n x u b (r.row (group u))).Valid r (group x) (group (List.range n)) := by
  refine ⟨ok.1.accumulate law,ok.2.1.accumulate law,?_⟩
  simp only [includeRow]
  split
  · next h =>
      have sub : Sub (group x) (group u) := by simpa [Sub,group,List.all_eq_true] using h
      refine Nat.le_min.mpr ⟨ok.2.2,?_⟩
      have le := Capacity.floor_mono law sub
      split
      · exact le
      · next bad =>
          have ne : r.floor (group x) ≠ r.floor (group u) := by
            intro e
            apply bad
            apply Cell.fits_iff.mpr
            rw [← Capacity.row_eq law sub e]
            exact r.supported _
          change r.floor _ ≤ r.floor _ - 1
          omega
  · exact ok.2.2

/-- The two accumulated counts fit in the original counter. This also
    bounds every intermediate sum in a fixed-width implementation. -/
theorem total_le {a top : Mask} {b : Bounds} (law : r.Lawful) (sub : Sub a top)
    (ok : b.Valid r a top) :
    b.low.count + b.other.count ≤ r.floor top ∧ r.floor a + b.other.count ≤ r.floor top := by
  have low := (ok.1.tight law).1
  have other := (ok.2.1.tight law).1
  have sep : Apart a (minus top a) := by intro i m; simp [minus,inter,outside,m]
  have join : union a (minus top a) = top := by
    funext i
    have := sub i
    simp only [union,minus,inter,outside]
    cases h₁ : a i <;> cases h₂ : top i <;> grind
  have := Capacity.pack law sep
  rw [join] at this
  omega

theorem exact_low {a top : Mask} {b : Bounds} (law : r.Lawful) (sub : Sub a top)
    (ok : b.Valid r a top)
    (done : b.high ≤ b.low.count ∨ r.floor top = b.low.count + b.other.count) :
    b.low = r.row a := by
  apply (ok.1.tight law).2
  rcases done with h|h
  · exact Nat.le_trans ok.2.2 h
  · have := (total_le law sub ok).2
    omega

end Bounds

namespace Layout

def scan (l : Layout) (t : Table) (x : Region) :=
  l.slots.foldl (fun b j => b.includeRow l.size x (l.region j) (t.read j)) (Bounds.start (t.read 0))

/-- Read a sequence of original slots. The support of each cell, rather
    than its entire region, must fit in the requested mask. -/
def packFrom (l : Layout) (t : Table) (a : Mask) (p : Cell) : List Nat → Cell
  | [] => p
  | j :: js =>
    let q := t.read j
    let next := if q.fits (l.region j) (minus a p.bits) then p.merge q else p
    l.packFrom t a next js

def pack (l : Layout) (t : Table) (js : List Nat) (a : Mask) : Cell :=
  l.packFrom t a Cell.nil js

/-- Build one order for the entire handoff. A row already explained by
    smaller disjoint rows can hide useful evidence on a later overlap.
    Visit the remaining rows from largest count to smallest. -/
def retain (l : Layout) (t : Table) (js : List Nat) (i : Nat) :=
  let p := t.read i
  if (l.pack t js p.bits).count < p.count then i :: js else js

/-- Structural insertion keeps closed handoff certificates reducible by
    the kernel. Earlier slots win ties, as in the generated array. -/
def insertRow (t : Table) (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js =>
    if (t.read i).count ≤ (t.read j).count then i :: j :: js
    else j :: insertRow t i js

def orderRows (t : Table) (is : List Nat) := is.foldr (insertRow t) []

theorem mem_insertRow (t : Table) (i j : Nat) (js : List Nat) :
    i ∈ insertRow t j js ↔ i = j ∨ i ∈ js := by
  induction js with
  | nil => simp [insertRow]
  | cons k ks ih =>
    simp only [insertRow]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem mem_orderRows (t : Table) (i : Nat) (is : List Nat) :
    i ∈ orderRows t is ↔ i ∈ is := by
  induction is with
  | nil => simp [orderRows]
  | cons j js ih =>
    change i ∈ insertRow t j (orderRows t js) ↔ _
    rw [mem_insertRow,List.mem_cons]
    exact or_congr_right ih

def selectRows (l : Layout) (t : Table) : List Nat :=
  (orderRows t l.slots).foldl (l.retain t) []

def rescan (l : Layout) (t : Table) (a : Mask) (high : Nat) : Bounds :=
  let js := l.selectRows t
  ⟨l.pack t js a,l.pack t js (minus (group (List.range l.size)) a),high⟩

/-- Ignore classes with no possible live occurrence before asking for bounds. -/
def recover (l : Layout) (t : Table) (x : Region) : Option Cell :=
  let y := x.filter (t.read 0).bits
  if y.isEmpty then some Cell.nil else
    let b := l.scan t y
    if b.high ≤ b.low.count ∨ (t.read 0).count = b.low.count + b.other.count then some b.low else
      let c := l.rescan t (group y) b.high
      if c.high ≤ c.low.count ∨ (t.read 0).count = c.low.count + c.other.count then some c.low else none

variable {l : Layout} {t : Table} {h : History} {x : Region}

theorem selectRows_mem (l : Layout) (t : Table) :
    ∀ j ∈ l.selectRows t, j ∈ l.slots := by
  unfold selectRows
  refine List.foldlRecOn (motive := fun js : List Nat => ∀ j ∈ js, j ∈ l.slots) _ _ (by simp) ?_
  intro js ih i mem
  have h := (mem_orderRows t i l.slots).mp mem
  unfold retain
  dsimp only
  split <;> simp_all

/-- Soundness needs only valid slot indices. It is independent of the
    choice of order and applies to every prefix of a scan. -/
theorem pack_lower (rep : l.Represents h t) (ok : (capacity h).ok = true)
    {js : List Nat} (valid : ∀ j ∈ js, j ∈ l.slots) (a : Mask) :
    (l.pack t js a).Lower (capacity h) a := by
  have law := (capacity_complete h ok).1
  suffices ∀ p : Cell, p.Lower (capacity h) a →
      (l.packFrom t a p js).Lower (capacity h) a from this Cell.nil (Cell.zero_lower _ _)
  induction js with
  | nil => exact fun _ hp => hp
  | cons j js ih =>
    intro p hp
    simp only [packFrom,rep.2 ok j (valid j (by simp))]
    apply ih (fun i m => valid i (by simp [m]))
    split
    · next fits =>
        have sub := Cell.fits_iff.mp fits
        apply hp.merge (Cell.row_lower law (fun i m => (Bool.and_eq_true_iff.mp (sub i m)).1)) law
        intro i hit
        cases e : ((capacity h).row (group (l.region j))).bits i
        · rfl
        · have := (Bool.and_eq_true_iff.mp (sub i e)).2
          simp [outside,hit] at this
    · exact hp

/-- With at most one outstanding reply the root alone settles every
    question. Either all its bits fit, or the strict upper bound is zero. -/
theorem recover_one (verified : l.checked = true)
    (small : (t.read 0).count ≤ 1) (range : x.all (fun i => decide (i < l.size)) = true) :
    (l.recover t x).isSome = true := by
  let y := x.filter (t.read 0).bits
  have covers : y.all (l.region 0).contains = true := by
    rw [(top verified).2]
    simp only [List.all_eq_true,decide_eq_true_eq] at range
    simp [y,List.all_eq_true]
    exact fun i m => Or.inr (range i m)
  obtain ⟨tail,eq⟩ : ∃ js, l.slots = 0 :: js := by
    have m := (top verified).1
    unfold slots at m ⊢
    cases len : l.regions.length with
    | zero => simp [len] at m
    | succ n => exact ⟨_,List.range_succ_eq_map⟩
  have settled : (l.scan t y).high ≤ (l.scan t y).low.count := by
    unfold scan
    rw [eq,List.foldl_cons]
    refine List.foldlRecOn (motive := fun b : Bounds => b.high ≤ b.low.count) tail _ ?_ ?_
    · simp only [Bounds.includeRow,covers,Bounds.start,Cell.nil,Cell.accumulate,Cell.merge]
      grind
    · intro b ih j _
      simp only [Bounds.includeRow]
      have := b.low.grows (t.read j) (l.region j) ((t.read j).fits (l.region j) (group y))
      grind
  simp only [recover]
  split
  · rfl
  · rw [ite_eq_left (Or.inl settled)]; rfl

theorem scan_valid (verified : l.checked = true) (rep : l.Represents h t)
    (ok : (capacity h).ok = true) (sub : Sub (group x) (group (List.range l.size))) :
    (l.scan t x).Valid (capacity h) (group x) (group (List.range l.size)) := by
  have law := (capacity_complete h ok).1
  have start : (Bounds.start (t.read 0)).Valid (capacity h) (group x) (group (List.range l.size)) := by
    rw [rep.2 ok _ (top verified).1,(top verified).2]
    exact Bounds.initial law sub
  unfold scan
  refine List.foldlRecOn (motive := fun b : Bounds =>
    b.Valid (capacity h) (group x) (group (List.range l.size))) l.slots _ start ?_
  intro b ih j mem
  rw [rep.2 ok j mem]
  exact Bounds.include_valid law ih

theorem recover_exact (verified : l.checked = true) (rep : l.Represents h t)
    (ok : (capacity h).ok = true) (range : x.all (fun i => decide (i < l.size)) = true)
    {p} (found : l.recover t x = some p) : p = (capacity h).row (group x) := by
  let r := capacity h
  have law := (capacity_complete h ok).1
  let y := x.filter (t.read 0).bits
  have root : t.read 0 = r.row (group (List.range l.size)) := by
    rw [rep.2 ok _ (top verified).1,(top verified).2]
  have bound : Sub (group x) (group (List.range l.size)) := by
    simpa [Sub,group,List.all_eq_true] using range
  have sub : Sub (group y) (group x) := by simp [Sub,group,y]; grind
  have eq : r.row (group y) = r.row (group x) := by
    have fit : Sub (r.row (group x)).bits (group y) := by
      intro i e
      have one := r.supported _ i e
      have two := Capacity.bits_mono law bound i e
      simpa [y,root,group] using And.intro one two
    exact Capacity.row_eq law sub (Nat.le_antisymm (Capacity.floor_mono law sub)
      (Capacity.fits law fit).1)
  have inv := scan_valid (x := y) verified rep ok (fun i m => bound i (sub i m))
  simp only [recover] at found
  split at found
  · next noneLive =>
      have gone : y = [] := List.isEmpty_iff.mp noneLive
      cases found
      rw [← eq,gone,Capacity.empty_row]
  split at found
  · next le =>
      cases found
      rw [congrArg Cell.count root] at le
      exact (Bounds.exact_low law (fun i m => bound i (sub i m)) inv le).trans eq
  split at found
  · next le =>
      cases found
      have valid : (l.rescan t (group y) (l.scan t y).high).Valid r (group y)
          (group (List.range l.size)) :=
        ⟨pack_lower rep ok (l.selectRows_mem t) _,
         pack_lower rep ok (l.selectRows_mem t) _,inv.2.2⟩
      rw [congrArg Cell.count root] at le
      exact (Bounds.exact_low law (fun i m => bound i (sub i m)) valid le).trans eq
  · contradiction

def existing (l : Layout) (x : Region) := l.slots.find? fun j => same (l.region j) x

/-- A read determined by the two layouts alone. A balance removes
    independent rows from the catalog, with no search at the cut. -/
inductive Source where
  | slot (j : Nat)
  | balance (js : Pieces)

def Source.read (t : Table) : Source → Cell
  | .slot j => t.read j
  | .balance js =>
    let p := t.read 0
    let q := t.gather js
    ⟨p.count - q.count,minus p.bits q.bits⟩

/-- A report meeting x already names rows for its remainder. Try the
    rows outside x, checking coverage and separation under the full menu. -/
def source (l : Layout) (x : Region) : Option Source :=
  match l.existing x with
  | some j => some (.slot j)
  | none =>
    match l.rules.find? (fun r => !apart x r.mask) with
    | none => none
    | some r =>
      let js := (r.inputs[0]?.getD []).filter fun j => apart x (l.region j)
      let y := l.flatten js
      if l.splitOK js && same (x ++ y) (l.region 0) && apart x y &&
          l.rules.all (fun d => apart x d.mask || apart y d.mask)
      then some (.balance js) else none

private theorem balance_exact (verified : l.checked = true) (valid : h.all l.admits = true)
    (rep : l.Represents h t) (ok : (capacity h).ok = true) {js : Pieces}
    (split : l.splitOK js = true) (cover : same (x ++ l.flatten js) (l.region 0) = true)
    (disjoint : apart x (l.flatten js) = true)
    (clear : l.rules.all (fun d => apart x d.mask || apart (l.flatten js) d.mask) = true) :
    Source.read t (.balance js) = (capacity h).row (group x) := by
  have sep := separate valid disjoint clear
  have whole : group (l.region 0) = union (group x) (group (l.flatten js)) := by
    rw [← same_eq cover]
    funext i
    simp [group,union]
  simp only [Source.read]
  rw [rep.2 ok 0 (top verified).1,combine valid rep ok split,whole,sep.merge ok]
  refine Cell.ext (Nat.add_sub_cancel _ _) fun i => ?_
  have left := (capacity h).supported (group x) i
  have right := (capacity h).supported (group (l.flatten js)) i
  have apart := sep.1 i
  simp only [Cell.merge,minus,inter,union,outside]
  grind

theorem source_exact (verified : l.checked = true) (valid : h.all l.admits = true)
    (rep : l.Represents h t) (ok : (capacity h).ok = true)
    {s} (found : l.source x = some s) :
    s.read t = (capacity h).row (group x) := by
  unfold source at found
  split at found
  · next j e =>
      cases found
      have m := List.mem_of_find?_eq_some (show l.slots.find? _ = some j from e)
      have sameX : same (l.region j) x = true :=
        List.find?_some (p := fun i => same (l.region i) x) e
      exact (rep.2 ok j m).trans (congrArg (capacity h).row (same_eq sameX))
  · split at found
    · contradiction
    · dsimp only at found
      split at found
      · next check =>
          cases found
          simp only [Bool.and_eq_true] at check
          exact balance_exact verified valid rep ok check.1.1.1 check.1.1.2 check.1.2 check.2
      · contradiction

def fetch (l : Layout) (t : Table) (x : Region) :=
  match l.source x with
  | some s => some (s.read t)
  | none => l.recover t x

def independent (l : Layout) : List Region → Bool
  | [] => true
  | a :: rest =>
    a.all (fun i => decide (i < l.size)) && apart a rest.flatten &&
      l.rules.all (fun r => apart a r.mask || apart rest.flatten r.mask) && independent l rest

def collect (l : Layout) (t : Table) : List Region → Option Cell
  | [] => some Cell.nil
  | a :: rest => (l.fetch t a).bind fun p => (collect l t rest).map p.merge

theorem collect_one (verified : l.checked = true) (small : (t.read 0).count ≤ 1)
    {parts} (split : l.independent parts = true) : (l.collect t parts).isSome = true := by
  induction parts with
  | nil => rfl
  | cons a rest ih =>
    simp only [independent,Bool.and_eq_true] at split
    have first : (l.fetch t a).isSome = true := by
      unfold fetch
      split
      · rfl
      · exact recover_one verified small split.1.1.1
    obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨q,f⟩ := Option.isSome_iff_exists.mp (ih split.2)
    simp [collect,e,f]

theorem collect_exact (verified : l.checked = true) (valid : h.all l.admits = true)
    (rep : l.Represents h t) (ok : (capacity h).ok = true)
    {parts} (split : l.independent parts = true) {p} (found : l.collect t parts = some p) :
    p = (capacity h).row (group parts.flatten) := by
  induction parts generalizing p with
  | nil =>
    simp only [collect,Option.some.injEq] at found
    exact found.symm.trans (Capacity.empty_row _).symm
  | cons a rest ih =>
    simp only [independent,Bool.and_eq_true] at split
    obtain ⟨⟨⟨range,apart⟩,clear⟩,tail⟩ := split
    have sep := separate valid apart clear
    have eq : group (a :: rest).flatten = union (group a) (group rest.flatten) := by
      funext; simp [group,union]
    cases e : l.fetch t a with
    | none => simp [collect,e] at found
    | some v =>
      have first : v = (capacity h).row (group a) := by
        unfold fetch at e
        split at e
        · next s matchS =>
            cases e
            exact source_exact verified valid rep ok matchS
        · exact recover_exact verified rep ok range e
      cases er : l.collect t rest with
      | none => simp [collect,e,er] at found
      | some w =>
        simp [collect,e,er] at found
        rw [← found,eq,sep.merge ok,first,ih tail er]

theorem rebuild (valid : h.all l.admits = true) :
    l.run h = l.build (l.run h).ok (l.run h).read := by
  have form : ∃ ok f, l.run h = l.build ok f := by
    cases h using snoc_induction with
    | base => exact ⟨_,_,rfl⟩
    | step h e =>
      simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at valid
      simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
      cases e with
      | send i => exact ⟨_,_,rfl⟩
      | retire ms =>
        obtain ⟨rule,sel⟩ := Option.isSome_iff_exists.mp
          (show (l.select ms).isSome = true from valid.2)
        simp only [step,sel]
        exact ⟨_,_,rfl⟩
  obtain ⟨ok,f,eq⟩ := form
  rw [eq]
  exact congrArg (Table.mk ok) (List.map_congr_left (fun j m => (read_build ok f m).symm))

end Layout

structure Extension where
  layout : Layout
  parts : List (List Region)

namespace Extension

variable (u : Extension) (l : Layout)

def pieces (j : Nat) := u.parts[j]?.getD []

def checked :=
  u.layout.checked && decide (u.layout.size = l.size) &&
    (u.layout.rules.map Rule.mask).take l.rules.length == l.rules.map Rule.mask &&
    u.layout.slots.all fun j =>
      l.independent (u.pieces j) && same (u.pieces j).flatten (u.layout.region j)

def restore (t : Table) : Option Table :=
  let read := fun j => l.collect t (u.pieces j)
  if t.ok && u.layout.slots.all (fun j => (read j).isSome)
  then some (u.layout.build true fun j => (read j).getD Cell.nil)
  else none

variable {u l} {h : History} {v : Table}

/-- A worker can always change the menu with the last reply still in flight. -/
theorem last_reply (check : u.checked l = true) (verified : l.checked = true)
    {t : Table} (ok : t.ok = true) (small : (t.read 0).count ≤ 1) :
    (u.restore l t).isSome = true := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true] at check
  have ready (j) (m : j ∈ u.layout.slots) :=
    Layout.collect_one verified small (check.2 j m).1
  simpa [restore,ok,List.all_eq_true] using ready

theorem includes (check : u.checked l = true) (valid : h.all l.admits = true) :
    h.all u.layout.admits = true := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
  refine List.all_eq_true.mpr fun e m => ?_
  have old := List.all_eq_true.mp valid e m
  cases e with
  | send i => simpa [Layout.admits,check.1.1.2] using old
  | retire ms =>
    obtain ⟨r,eq⟩ := Option.isSome_iff_exists.mp (show (l.select ms).isSome = true from old)
    have p : same r.mask ms = true := List.find?_some (p := fun a : Rule => same a.mask ms) eq
    have prev : r.mask ∈ (u.layout.rules.map Rule.mask).take l.rules.length :=
      check.1.2.symm ▸ List.mem_map_of_mem (f := Rule.mask) (List.mem_of_find?_eq_some eq)
    obtain ⟨t,mem,he⟩ := List.mem_map.mp (List.mem_of_mem_take prev)
    simp only [Layout.admits,Layout.select,List.find?_isSome]
    exact ⟨t,mem,he.symm ▸ p⟩

theorem restore_exact (check : u.checked l = true) (verified : l.checked = true)
    (valid : h.all l.admits = true) (found : u.restore l (l.run h) = some v) :
    v = u.layout.run h := by
  have next := includes check valid
  simp only [checked,Bool.and_eq_true,List.all_eq_true] at check
  have old := Layout.represents verified valid
  have new := Layout.represents check.1.1.1 next
  simp only [restore] at found
  split at found
  · next pass =>
      cases found
      simp only [Bool.and_eq_true,List.all_eq_true] at pass
      have ok := old.1.symm.trans pass.1
      refine Eq.trans ?_ (Layout.rebuild next).symm
      rw [new.1,ok]
      refine congrArg (Table.mk true) (List.map_congr_left fun j m => ?_)
      obtain ⟨p,eq⟩ := Option.isSome_iff_exists.mp (pass.2 j m)
      obtain ⟨split,same⟩ := check.2 j m
      rw [eq,Option.getD_some,Layout.collect_exact verified valid old ok split eq,
        same_eq same,new.2 ok j m]
  · contradiction

/-- The compiler can discharge every read without inspecting the counts. -/
def staticReads (u : Extension) (l : Layout) :=
  u.layout.slots.all fun j => (u.pieces j).all fun x => (l.source x).isSome

theorem static_restore (check : u.checked l = true) (fixed : u.staticReads l = true)
    (verified : l.checked = true) (valid : h.all l.admits = true)
    (ok : (l.run h).ok = true) :
    u.restore l (l.run h) = some (u.layout.run h) := by
  have ready (xs : List Region) (known : xs.all (fun x => (l.source x).isSome) = true) :
      (l.collect (l.run h) xs).isSome = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp known
      obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp head
      obtain ⟨p,f⟩ := Option.isSome_iff_exists.mp (ih tail)
      simp [Layout.collect,Layout.fetch,e,f]
  have all : (u.layout.slots.all fun j => (l.collect (l.run h) (u.pieces j)).isSome) = true :=
    List.all_eq_true.mpr fun j m => ready _ (List.all_eq_true.mp fixed j m)
  have hit : (u.restore l (l.run h)).isSome = true := by simp [restore,ok,all]
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
  exact hv.trans (congrArg some (restore_exact check verified valid hv))

theorem continues (check : u.checked l = true) (verified : l.checked = true)
    (valid : h.all l.admits = true) (found : u.restore l (l.run h) = some v)
    (future : History) : future.foldl u.layout.step v = u.layout.run (h ++ future) := by
  rw [restore_exact check verified valid found]
  simp only [Layout.run,List.foldl_append]

end Extension
end Koto.Port.Cut.Handoff.Receipts
