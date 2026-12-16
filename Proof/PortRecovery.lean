import Proof.PortComponents

/-! An order-independent criterion for the success of a recovery query.
    It describes exactly the disjoint lower and covering upper witnesses.
    Histories may determine more than these witnesses express. -/

namespace Koto.Port.Cut.Handoff.Receipts

variable {r : Capacity} {a top : Mask} {A : Mask → Prop}

private def Explained (p : Cell) (r : Capacity) (A : Mask → Prop) : Prop :=
  p.count ≤ r.floor p.bits ∧ (r.floor p.bits ≤ p.count → Tight r A p.bits)

private theorem explained_empty (r : Capacity) (A : Mask → Prop) : Explained Cell.nil r A :=
  ⟨Nat.zero_le _,fun e => .zero (Nat.eq_zero_of_le_zero e)⟩

private theorem Explained.exact {p : Cell} (law : r.Lawful)
    (proof : Explained p r A) (sub : Sub p.bits a) (hit : r.floor a ≤ p.count) : Tight r A a := by
  have lo := Capacity.floor_mono law sub
  have hi := proof.1
  have z : r.floor empty = 0 := by simp [Capacity.floor,show outside empty = full from rfl]
  exact Tight.join (b := empty) sub (by simp [Sub,empty]) (fun _ _ => rfl)
    (by omega) (proof.2 (by omega)) (.zero z)

private theorem Explained.accumulate {p : Cell} {u : Region} (law : r.Lawful)
    (proof : Explained p r A) (has : A (r.row (group u)).bits) (fits : Bool) :
    Explained (p.accumulate (r.row (group u)) u fits) r A := by
  let q := r.row (group u)
  have other : Explained q r A :=
    ⟨(Capacity.fits law (u := u) (b := q.bits) fun _ m => m).1,fun _ => .row has⟩
  unfold Cell.accumulate
  split
  · exact proof
  split
  · next test =>
    have sep : Apart p.bits q.bits := by
      intro i hit
      cases e : q.bits i
      · rfl
      · have m : i ∈ u := by simpa [group] using r.supported _ i e
        have := List.all_eq_true.mp test i m
        simp [hit,show (r.row (group u)).bits i = true from e] at this
    have bound := Capacity.pack law sep
    have lo := proof.1
    have hi := other.1
    change Explained (p.merge q) r A
    simp only [Explained,Cell.merge]
    refine ⟨by omega,fun e => ?_⟩
    exact .join (fun _ m => Bool.or_eq_true_iff.mpr (.inl m))
      (fun _ m => Bool.or_eq_true_iff.mpr (.inr m)) sep (by omega)
      (proof.2 (by omega)) (other.2 (by omega))
  · split
    · exact other
    · exact proof

private theorem account {b : Bounds} (law : r.Lawful) (sub : Sub a top)
    (valid : b.Valid r a top)
    (lo : r.floor a ≤ b.low.count → Tight r A a)
    (hi : r.floor (minus top a) ≤ b.other.count → Tight r A (minus top a))
    (hit : b.high ≤ b.low.count ∨ r.floor top = b.low.count + b.other.count) :
    Tight r A a ∧ (b.high ≤ r.floor a ∨
      (r.floor top = r.floor a + r.floor (minus top a) ∧ Tight r A (minus top a))) := by
  have eq : b.low.count = r.floor a := congrArg Cell.count (Bounds.exact_low law sub valid hit)
  refine ⟨lo (by omega),?_⟩
  rcases hit with upper | total
  · exact .inl (by omega)
  have sum := Tight.add_le law sub (Capacity.minus_sub top a)
    (by intro i m; simp [minus,inter,outside,m])
  have le := (valid.2.1.tight law).1
  exact .inr ⟨by omega,hi (by omega)⟩

namespace Layout

variable {l : Layout} {h : History} {t : Table} {y x : Region}

private theorem scan_explained (rep : l.Represents h t) (ok : (capacity h).ok = true)
    (y : Region) :
    Explained (l.scan t y).low (capacity h) (available t l.slots) ∧
    Explained (l.scan t y).other (capacity h) (available t l.slots) := by
  have law := (capacity_complete h ok).1
  unfold scan
  refine List.foldlRecOn (motive := fun b : Bounds =>
    Explained b.low (capacity h) (available t l.slots) ∧
    Explained b.other (capacity h) (available t l.slots)) l.slots _
    ⟨explained_empty _ _,explained_empty _ _⟩ ?_
  intro b ih j m
  have has : available t l.slots ((capacity h).row (group (l.region j))).bits :=
    ⟨j,m,congrArg Cell.bits (rep.2 ok j m)⟩
  rw [rep.2 ok j m]
  exact ⟨ih.1.accumulate law has _,ih.2.accumulate law has _⟩

/-- A covering region, possibly the whole catalog, supplies the upper
    bound. A strict drop outside the requested region saves one. -/
def Upper (l : Layout) (t : Table) (y : Region) (k : Nat) : Prop :=
  (t.read 0).count ≤ k ∨ ∃ j ∈ l.slots,
    y.all (l.region j).contains = true ∧
    (if (t.read j).fits (l.region j) (group y) then (t.read j).count
     else (t.read j).count - 1) ≤ k

private theorem upper_iff (l : Layout) (t : Table) (y : Region) (k : Nat) :
    (l.scan t y).high ≤ k ↔ l.Upper t y k := by
  have aux (js : List Nat) (b : Bounds) :
      (js.foldl (fun c j => c.includeRow l.size y (l.region j) (t.read j)) b).high ≤ k ↔
        b.high ≤ k ∨ ∃ j ∈ js,
          y.all (l.region j).contains = true ∧
          (if (t.read j).fits (l.region j) (group y) then (t.read j).count
           else (t.read j).count - 1) ≤ k := by
    induction js generalizing b with
    | nil => simp
    | cons j js ih =>
      rw [List.foldl_cons,ih]
      simp only [Bounds.includeRow,List.mem_cons]
      split <;> grind
  exact aux _ _

/-- All witnesses refer to the original slots as a set. -/
def Certificate (l : Layout) (t : Table) (r : Capacity) (y : Region) : Prop :=
  let a := group y
  let root := group (List.range l.size)
  let rest := minus root a
  Tight r (available t l.slots) a ∧ (l.Upper t y (r.floor a) ∨
    (r.floor root = r.floor a + r.floor rest ∧ Tight r (available t l.slots) rest))

/-- Exact success criterion. With the static component premise, changing
    the enumeration while retaining the rows cannot affect the answer. -/
theorem recover_iff (verified : l.checked = true)
    (gen : ∀ i ∈ l.slots, l.Generated (group (l.region i)))
    (valid : h.all l.admits = true) (rep : l.Represents h t) (ok : (capacity h).ok = true)
    (range : x.all (fun i => decide (i < l.size)) = true) :
    let y := x.filter (t.read 0).bits
    (l.recover t x).isSome = true ↔ y.isEmpty = true ∨ l.Certificate t (capacity h) y := by
  let y := x.filter (t.read 0).bits
  let s := group y
  let root := group (List.range l.size)
  let r := capacity h
  have law := (capacity_complete h ok).1
  have cnt : (t.read 0).count = r.floor root := by
    rw [rep.2 ok _ (top verified).1,(top verified).2]
    rfl
  have sub : Sub s root := by
    simp only [List.all_eq_true,decide_eq_true_eq] at range
    simp [Sub,s,root,y,group]
    exact fun i m _ => range i m
  have inv := scan_valid verified rep ok (x := y) sub
  have explained := scan_explained rep ok y
  have closed := intersections verified gen valid rep ok
  have low (a) := pack_lower rep ok (l.selectRows_mem t) a
  have packed (a) := pack_iff rep ok closed a
  let b := l.scan t y
  let c := l.rescan t s b.high
  have retry : c.Valid r s root := ⟨low _,low _,inv.2.2⟩
  dsimp only [recover,Certificate]
  rw [← upper_iff]
  split
  · next e => exact iff_of_true rfl (.inl e)
  · next possible =>
    rw [or_iff_right possible]
    split
    · next e =>
      rw [cnt] at e
      exact iff_of_true rfl (account law sub inv
        (explained.1.exact law inv.1.1) (explained.2.exact law inv.2.1.1) e)
    · split
      · next e =>
        rw [cnt] at e
        exact iff_of_true rfl (account (b := c) law sub retry
          (fun le => (packed s).mp ((low s).tight law |>.2 le))
          (fun le => (packed _).mp ((low _).tight law |>.2 le)) e)
      · next miss =>
        refine iff_of_false (by decide) ?_
        rintro ⟨inside,bound⟩
        apply miss
        have same : c.low.count = r.floor s := congrArg Cell.count ((packed s).mpr inside)
        change c.high ≤ c.low.count ∨ (t.read 0).count = c.low.count + c.other.count
        rw [same,cnt]
        rcases bound with upper | ⟨total,other⟩
        · exact .inl upper
        · have e : c.other.count = r.floor (minus root s) :=
            congrArg Cell.count ((packed _).mpr other)
          exact .inr (by rw [e]; exact total)

end Layout
end Koto.Port.Cut.Handoff.Receipts
