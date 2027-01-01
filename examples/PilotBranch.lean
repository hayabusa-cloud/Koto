import PilotResidual

/-! Partition a public set of possible rows by destination. The destination
itself is a public observation. Only the rank within the cell is private. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

abbrev Pick (k : Nat) := Nat → Fin k
def pool (xs : List Nat) (pick : Pick k) (d : Fin k) :=
  unique (xs.filter fun q => decide (pick q = d))

def after (f : Move Nat n) (xs : List Nat) (pick : Pick k) (d : Fin k) (v : Bool) :=
  unique ((pool xs pick d).flatMap fun q =>
    ((List.finRange n).filter fun i => (f q i).1 == v).map fun i => (f q i).2)

def here (xs : List Nat) (q : Nat) := q ∈ xs

variable {xs : List Nat} {q : Nat} {home d : Fin k} {pick : Pick k}
  {f : Move Nat n} {b : Block Nat n} {v : Bool}

theorem inside : q ∈ pool xs pick d ↔ q ∈ xs ∧ pick q = d := by
  simp [pool,member]

theorem arrival : q ∈ after f xs pick d v ↔ following f (here xs) pick d v q := by
  simp only [after,member,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,beq_iff_eq,inside,following,here,Prod.ext_iff]
  simp [and_assoc]

theorem exactImage : here (after f xs pick d v) = following f (here xs) pick d v :=
  funext fun _ => propext arrival

theorem continuation (h : Reduced (f::b) (here xs)) :
    Reduced b (here (after f xs pick d v)) := by
  rw [exactImage]
  rw [Reduced] at h
  apply h.2.subset
  rintro y ⟨i,m,_,a,e⟩
  exact ⟨i,m,a,congrArg Prod.snd e⟩

def issue (xs : List Nat) (pick : Pick k) : Offer Nat k :=
  ⟨pick,fun d => (pool xs pick d).length,fun q => number q (pool xs pick (pick q))⟩

theorem issueLegal (xs : List Nat) (pick : Pick k) (b : Block Nat n) (home : Fin k) :
    Lawful b (here xs) home (issue xs pick) := by
  have cell (i) (a : here xs i) (d) (p : pick i = d) :=
    readNumber ((inside (xs:=xs)).mpr ⟨a,p⟩)
  constructor
  · intro q m _
    exact (List.getElem?_eq_some_iff.mp (cell q m _ rfl)).choose
  intro i m j e _ h l
  change pick i = pick j at h
  change number i (pool xs pick (pick i)) = number j (pool xs pick (pick j)) at l
  rw [h] at l
  have a := cell i m _ h
  rw [l,cell j e _ rfl] at a
  cases Option.some.inj a
  exact fun _ => rfl

theorem mandatory (r : Reduced (f::b) (here xs)) {o : Offer Nat k}
    (ok : Lawful (f::b) (here xs) home o) (ne : home ≠ d) :
    (pool xs o.dest d).length ≤ o.size d := by
  rw [Reduced] at r
  let l := pool xs o.dest d
  have inj : ∀ x, x ∈ l → ∀ y, y ∈ l → o.send x = o.send y → x = y := by
    intro x a y m e
    obtain ⟨u,h⟩ := inside.mp a
    obtain ⟨w,z⟩ := inside.mp m
    exact r.1 _ u _ w (ok.2 _ u _ w (h ▸ ne) (h.trans z.symm) e)
  have sep : l.Nodup := distinct _
  have many : (l.map o.send).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sep
    intro x y a m e h
    exact e (inj x a y m h)
  have sub : l.map o.send ⊆ List.range (o.size d) := by
    intro j z
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp z
    obtain ⟨u,h⟩ := inside.mp a
    rw [List.mem_range,← h]
    exact ok.1 _ u (h ▸ ne)
  simpa using many.length_le_of_subset sub

theorem samePool {other : Pick k} (a : ∀ i, i ∈ xs → pick i = other i) :
    pool xs pick d = pool xs other d := by
  apply congrArg unique
  apply List.filter_congr
  intro i m
  rw [a i m]

theorem sameAfter {other : Pick k} (a : ∀ i, i ∈ xs → pick i = other i) :
    after f xs pick d v = after f xs other d v := by
  simp only [after,samePool a]

end Koto.Pilot
