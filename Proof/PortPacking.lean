import Proof.PortExtension

/-! When every intersection of two stored supports can itself be accounted
    for by disjoint rows, a single order suffices for all tight packings. -/

namespace Koto.Port.Cut.Handoff.Receipts

/-- A disjoint family of available supports attains the minimum in x.
    A binary join can leave classes uncovered only when the two counts
    already account for the entire minimum. -/
inductive Tight (r : Capacity) (available : Mask → Prop) : Mask → Prop where
  | zero {x} : r.floor x = 0 → Tight r available x
  | row {x} : available x → Tight r available x
  | join {a b x} : Sub a x → Sub b x → Apart a b →
      r.floor x = r.floor a + r.floor b →
      Tight r available a → Tight r available b → Tight r available x

namespace Tight

variable {r : Capacity} {a b s x : Mask} {A B : Mask → Prop}

theorem add_le (law : r.Lawful) (left : Sub a x) (right : Sub b x)
    (apart : Apart a b) : r.floor a + r.floor b ≤ r.floor x :=
  Nat.le_trans (Capacity.pack law apart)
    (Capacity.floor_mono law (fun i m => (Bool.or_eq_true_iff.mp m).elim (left i) (right i)))

/-- Tightness persists on every restriction. -/
theorem restrict_count (law : r.Lawful) (left : Sub a x) (right : Sub b x)
    (apart : Apart a b) (eq : r.floor x = r.floor a + r.floor b) (s : Mask) :
    r.floor (inter s x) = r.floor (inter s a) + r.floor (inter s b) := by
  have sub : Sub (union (union (inter s x) a) b) x := by
    intro i
    have := left i
    have := right i
    simp only [union,inter]
    grind
  have hi := Capacity.floor_mono law sub
  have l := Capacity.floor_super law (inter s x) a
  have u := Capacity.floor_super law (union (inter s x) a) b
  have e : inter (inter s x) a = inter s a := by
    funext i
    have := left i
    simp only [inter]
    grind
  have f : inter (union (inter s x) a) b = inter s b := by
    funext i
    have := right i
    have := apart i
    simp only [inter,union]
    grind
  rw [e] at l
  rw [f] at u
  have lo : r.floor (inter s a) + r.floor (inter s b) ≤ r.floor (inter s x) := by
    apply add_le law
    · intro i; have := left i; simp only [inter]; grind
    · intro i; have := right i; simp only [inter]; grind
    · intro i; have := apart i; simp only [inter]; grind
  omega

theorem restrict (law : r.Lawful) (proof : Tight r A x)
    (rows : ∀ y, A y → Tight r B (inter s y)) : Tight r B (inter s x) := by
  induction proof with
  | @zero y e =>
    have le := Capacity.floor_mono law (a := inter s y) (b := y) (fun i h => (Bool.and_eq_true_iff.mp h).2)
    apply zero
    omega
  | row h => exact rows _ h
  | join l u sep e _ _ ih jh =>
    refine join ?_ ?_ ?_ (restrict_count law l u sep e s) ih jh
    · intro i; have := l i; simp only [inter]; grind
    · intro i; have := u i; simp only [inter]; grind
    · intro i; have := sep i; simp only [inter]; grind

theorem replace (proof : Tight r A x)
    (rows : ∀ y, A y → r.floor y ≤ r.floor x → Tight r B y) : Tight r B x := by
  induction proof with
  | zero e => exact zero e
  | row h => exact rows _ h (Nat.le_refl _)
  | join l u sep e _ _ ih jh =>
    exact join l u sep e (ih fun y a le => rows y a (by omega)) (jh fun y a le => rows y a (by omega))

private theorem extend_left (law : r.Lawful) (l : Sub a x) (u : Sub b x)
    (sep : Apart a b) (e : r.floor x = r.floor a + r.floor b)
    (sa : Sub s a) (ea : r.floor a = r.floor s + r.floor (minus a s))
    (ha : Tight r A (minus a s)) (hb : Tight r A b) :
    Sub s x ∧ r.floor x = r.floor s + r.floor (minus x s) ∧ Tight r A (minus x s) := by
  have sx : Sub s x := fun i h => l i (sa i h)
  have right : Sub b (minus x s) := by
    intro i
    have := u i
    have := sa i
    have := sep i
    simp only [minus,inter,outside]
    grind
  have left : Sub (minus a s) (minus x s) := by
    intro i; have := l i; simp only [minus,inter]; grind
  have ab : Apart (minus a s) b := fun i m => sep i (Capacity.minus_sub _ _ i m)
  have lower := add_le law left right ab
  have upper := add_le law sx (Capacity.minus_sub x s) (by intro i h; simp [minus,inter,outside,h])
  exact ⟨sx,by omega,join left right ab (by omega) ha hb⟩

/-- In a tight family the new row is absent, or it can be removed
    leaving an exact packing on the rest. -/
theorem remove (law : r.Lawful) (pos : 0 < r.floor s)
    (proof : Tight r (fun y => y = s ∨ A y) x) :
    Tight r A x ∨ (Sub s x ∧ r.floor x = r.floor s + r.floor (minus x s) ∧
      Tight r A (minus x s)) := by
  induction proof with
  | zero e => exact .inl (zero e)
  | row h =>
    rcases h with rfl | h
    · have z (y : Mask) : r.floor (minus y y) = 0 := by
        have eq : minus y y = empty := by funext; simp [minus,inter,outside,empty]
        simp [eq,Capacity.floor,show outside empty = full from rfl]
      exact .inr ⟨fun _ m => m, by simp [z],zero (z _)⟩
    · exact .inl (row h)
  | @join a b x l u sep e _ _ ih jh =>
    rcases ih with ha | ⟨sa,ea,ha⟩ <;> rcases jh with hb | ⟨sb,eb,hb⟩
    · exact .inl (join l u sep e ha hb)
    · have swap : Apart b a := by intro i; have := sep i; grind
      exact .inr (extend_left law u l swap (by omega) sb eb hb ha)
    · exact .inr (extend_left law l u sep e sa ea ha hb)
    · have eq : s = empty := by
        funext i
        have := sa i
        have := sb i
        have := sep i
        simp only [empty]
        grind
      simp [eq,Capacity.floor,show outside empty = full from rfl] at pos

end Tight

namespace Layout

/-- Supports named by a set of slots. -/
def available (t : Table) (js : List Nat) (s : Mask) :=
  ∃ i ∈ js, (t.read i).bits = s

/-- This hypothesis is needed for completeness only. -/
def Intersections (l : Layout) (t : Table) (r : Capacity) :=
  ∀ i ∈ l.slots, ∀ j ∈ l.slots,
    Tight r (available t l.slots) (inter (t.read i).bits (t.read j).bits)

variable {l : Layout} {h : History} {t : Table} {js : List Nat} {i : Nat}

private theorem stored (rep : l.Represents h t) (ok : (capacity h).ok = true) (m : i ∈ l.slots) :
    (t.read i).count = (capacity h).floor (t.read i).bits ∧
    Sub (t.read i).bits ((capacity h).row (t.read i).bits).bits := by
  rw [rep.2 ok i m]
  have law := (capacity_complete h ok).1
  exact ⟨Nat.le_antisymm (Cell.row_lower (u := l.region i) law (fun _ e => e)).2.1
    (Capacity.floor_mono law ((capacity h).supported _)),
    (Cell.row_lower (u := l.region i) law (fun _ e => e)).2.2⟩

private theorem read_cons (l : Layout) (t : Table) (i : Nat) (a : Mask) (p : Cell) :
    l.packFrom t a p (i :: js) =
      if (t.read i).fits (l.region i) (minus a p.bits) then
        l.packFrom t a (p.merge (t.read i)) js else l.packFrom t a p js := by
  simp only [packFrom]
  split <;> rfl

private theorem fits_row (rep : l.Represents h t) (ok : (capacity h).ok = true)
    (m : i ∈ l.slots) (a : Mask) :
    (t.read i).fits (l.region i) a = true ↔ Sub (t.read i).bits a := by
  rw [rep.2 ok i m]
  exact Cell.fits_iff

private theorem rest (x : Mask) (p q : Cell) :
    minus x (p.merge q).bits = minus (minus x p.bits) q.bits := by
  funext i
  simp only [Cell.merge,minus,union,inter,outside]
  cases x i <;> cases p.bits i <;> cases q.bits i <;> rfl

/-- Every exact run is itself a disjoint witness, even if the slots
    were chosen in an arbitrary order. -/
private theorem witness (rep : l.Represents h t) (ok : (capacity h).ok = true)
    {A : Mask → Prop} (valid : ∀ j ∈ js, j ∈ l.slots ∧ A (t.read j).bits) (x : Mask) (p : Cell) :
    let n := (l.packFrom t x p js).count
    let goal := p.count + (capacity h).floor (minus x p.bits)
    n ≤ goal ∧ (goal ≤ n → Tight (capacity h) A (minus x p.bits)) := by
  have law := (capacity_complete h ok).1
  induction js generalizing p with
  | nil =>
    simp only [packFrom]
    exact ⟨by omega,fun _ => Tight.zero (by omega)⟩
  | cons j js ih =>
    obtain ⟨mem,has⟩ := valid j (by simp)
    specialize ih (fun i m => valid i (by simp [m]))
    dsimp only
    rw [read_cons]
    split
    · next e =>
      have sub := (fits_row rep ok mem _).mp e
      have sep : Apart (t.read j).bits (minus (minus x p.bits) (t.read j).bits) := by
        intro i m; simp [minus,inter,outside,m]
      have le := Tight.add_le law sub (Capacity.minus_sub _ _) sep
      have cnt := (stored rep ok mem).1
      specialize ih (p.merge (t.read j))
      rw [rest] at ih
      have eq : (p.merge (t.read j)).count = p.count + (t.read j).count := rfl
      exact ⟨by omega,fun _ => Tight.join sub (Capacity.minus_sub _ _) sep (by omega)
        (.row has) (ih.2 (by omega))⟩
    · exact ih p

private theorem fresh (s : Mask) : minus s Cell.nil.bits = s := by
  funext i; simp [minus,Cell.nil,empty,inter,outside]

/-- The retained slots solve every target that the processed prefix
    can pack, including the uncovered part of a larger query. -/
private def Sufficient (l : Layout) (t : Table) (r : Capacity) (seen js : List Nat) :=
  (∀ j ∈ js, j ∈ seen) ∧
  ∀ x p, Tight r (available t seen) (minus x (Cell.bits p)) →
    (l.packFrom t x p js).count = p.count + r.floor (minus x p.bits)

private theorem first {a : Mask} {seen : List Nat} :
    available t (i :: seen) a ↔ a = (t.read i).bits ∨ available t seen a := by
  simp only [available,List.mem_cons]
  grind

private theorem sufficient_step (rep : l.Represents h t) (ok : (capacity h).ok = true)
    {seen : List Nat} (mem : i ∈ l.slots) (valid : ∀ j ∈ seen, j ∈ l.slots)
    (prev : l.Sufficient t (capacity h) seen js)
    (meets : ∀ y, available t seen y →
      Tight (capacity h) (available t seen) (inter (t.read i).bits y)) :
    l.Sufficient t (capacity h) (i :: seen) (l.retain t js i) := by
  have law := (capacity_complete h ok).1
  have cnt := (stored rep ok mem).1
  unfold retain
  dsimp only
  split
  · next needed =>
    refine ⟨by intro j m; simp only [List.mem_cons] at *; exact m.imp_right (prev.1 j),?_⟩
    intro x p hx
    rw [read_cons]
    have pos : 0 < (capacity h).floor (t.read i).bits := by omega
    have cases' := Tight.remove (A := available t seen) law pos
      (hx.replace fun _ hy _ => .row (first.mp hy))
    split
    · next e =>
      have sub := (fits_row rep ok mem _).mp e
      rcases cases' with old | ⟨_,eq,tail⟩
      · have onRow := Tight.restrict law old meets
        have same : inter (t.read i).bits (minus x p.bits) = (t.read i).bits := by
          funext j; have := sub j; simp only [inter] at *; grind
        rw [same] at onRow
        have full := prev.2 (t.read i).bits Cell.nil (by rw [fresh]; exact onRow)
        rw [fresh] at full
        unfold pack at needed
        omega
      · rw [prev.2 _ _ (by rw [rest]; exact tail),rest,eq,show
          (p.merge (t.read i)).count = p.count + (t.read i).count from rfl]
        omega
    · next e =>
      rcases cases' with old | ⟨sub,_⟩
      · exact prev.2 x p old
      · exact False.elim (e ((fits_row rep ok mem _).mpr sub))
  · next omitted =>
    refine ⟨fun j m => List.mem_cons_of_mem _ (prev.1 j m),?_⟩
    have good : ∀ j ∈ js, j ∈ l.slots ∧ available t seen (t.read j).bits :=
      fun j m => ⟨valid j (prev.1 j m),j,prev.1 j m,rfl⟩
    have existing := witness rep ok good (t.read i).bits Cell.nil
    rw [fresh] at existing
    have already := existing.2 (by
      unfold pack at omitted
      change 0 + _ ≤ _
      omega)
    intro x p hx
    apply prev.2
    apply hx.replace
    intro y m _
    rcases first.mp m with rfl | hy
    · exact already
    · exact .row hy

private theorem sufficient (rep : l.Represents h t) (ok : (capacity h).ok = true)
    (closed : l.Intersections t (capacity h)) :
    l.Sufficient t (capacity h) l.slots (l.selectRows t) := by
  have law := (capacity_complete h ok).1
  let le (i j : Nat) := (t.read i).count ≤ (t.read j).count
  have insert (j) (js : List Nat) (ord : js.Pairwise le) : (insertRow t j js).Pairwise le := by
    induction js with
    | nil => simp [insertRow]
    | cons k ks ih =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
      simp only [insertRow]
      split
      · next cmp =>
        refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨first,tail⟩⟩
        intro v m
        rcases List.mem_cons.mp m with rfl | h
        · exact cmp
        · exact Nat.le_trans cmp (first v h)
      · next cmp =>
        refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro v m
        rcases (mem_insertRow t v j ks).mp m with rfl | h
        · exact Nat.le_of_not_ge cmp
        · exact first v h
  have sorted (is : List Nat) : (orderRows t is).Pairwise le := by
    induction is with
    | nil => simp [orderRows]
    | cons j js ih => exact insert j _ ih
  have base : l.Sufficient t (capacity h) [] [] := by
    refine ⟨by simp,fun x p hx => ?_⟩
    have z {y} (hy : Tight (capacity h) (available t []) y) :
        (capacity h).floor y = 0 := by
      induction hy with
      | zero e => exact e
      | row m => simp [available] at m
      | join _ _ _ _ _ _ _ _ => omega
    simp [packFrom,z hx]
  have aux (todo seen kept : List Nat)
      (all : ∀ j, j ∈ l.slots ↔ j ∈ seen ∨ j ∈ todo)
      (past : ∀ j ∈ seen, ∀ k ∈ todo, le j k)
      (order : todo.Pairwise fun i j => le i j)
      (prev : l.Sufficient t (capacity h) seen kept) :
      l.Sufficient t (capacity h) l.slots (todo.foldl (l.retain t) kept) := by
    induction todo generalizing seen kept with
    | nil =>
      simp only [List.not_mem_nil,or_false] at all
      refine ⟨fun j m => (all j).mpr (prev.1 j m),fun x p hx => prev.2 _ _ ?_⟩
      apply hx.replace
      rintro _ ⟨j,m,rfl⟩ _
      exact .row ⟨j,(all _).mp m,rfl⟩
    | cons i todo ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
      have mem : i ∈ l.slots := (all i).mpr (by simp)
      have valid : ∀ j ∈ seen, j ∈ l.slots := fun j hj => (all j).mpr (.inl hj)
      refine ih (i :: seen) (l.retain t kept i) ?_ ?_ tail (sufficient_step rep ok mem valid prev ?_)
      · intro j; rw [all]; simp only [List.mem_cons]; grind
      · intro j m k hk
        rcases List.mem_cons.mp m with rfl | hj
        · exact head k hk
        · exact past j hj k (by simp [hk])
      · rintro y ⟨j,hj,rfl⟩
        let s := (t.read i).bits
        let b := (t.read j).bits
        have sub : Sub (inter s b) b := fun _ h => (Bool.and_eq_true_iff.mp h).2
        obtain ⟨count,essential⟩ := stored rep ok (valid j hj)
        have upper := Capacity.floor_mono law sub
        by_cases eq : (capacity h).floor (inter s b) = (capacity h).floor b
        · have same := Capacity.row_eq law sub eq
          have e : inter s b = b := by
            funext k
            refine Bool.eq_iff_iff.mpr ⟨sub k,fun m => ?_⟩
            apply (capacity h).supported (inter s b) k
            rw [same]
            exact essential k m
          exact .row ⟨j,hj,e.symm⟩
        · apply (closed i mem j (valid j hj)).replace
          rintro _ ⟨k,hk,rfl⟩ small
          have old : k ∈ seen := by
            rcases (all k).mp hk with m | m
            · exact m
            · have cmp : (t.read j).count ≤ (t.read k).count := past j hj k m
              have c := (stored rep ok hk).1
              change (capacity h).floor _ ≤ (capacity h).floor (inter s b) at small
              change (t.read j).count = (capacity h).floor b at count
              omega
          exact .row ⟨k,old,rfl⟩
  exact aux _ [] [] (by simp [mem_orderRows]) (by simp) (sorted _) base

/-- For every mask, one shared order attains the exact cell iff any
    disjoint family of stored supports attains its minimum. -/
theorem pack_iff (rep : l.Represents h t) (ok : (capacity h).ok = true)
    (closed : l.Intersections t (capacity h)) (x : Mask) :
    l.pack t (l.selectRows t) x = (capacity h).row x ↔
      Tight (capacity h) (available t l.slots) x := by
  have inv := sufficient rep ok closed
  constructor
  · intro eq
    have m := witness rep ok (A := available t l.slots)
      (fun j hj => ⟨inv.1 j hj,j,inv.1 j hj,rfl⟩) x Cell.nil
    rw [fresh] at m
    apply m.2
    change 0 + _ ≤ (l.pack t (l.selectRows t) x).count
    rw [eq,Nat.zero_add]
    exact Nat.le_refl _
  · intro hx
    have e := inv.2 x Cell.nil (by rw [fresh]; exact hx)
    rw [fresh] at e
    apply ((pack_lower rep ok inv.1 x).tight (capacity_complete h ok).1).2
    unfold pack
    rw [e]
    omega

end Layout
end Koto.Port.Cut.Handoff.Receipts
