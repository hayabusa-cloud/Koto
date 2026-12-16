import Proof.PortPacking

/-! An intersection certificate can be derived from how the compiler
    constructs a schedule. It requires no search over possible histories. -/

namespace Koto.Port.Cut.Handoff.Receipts.Layout

/-- A region is the catalog, or a piece after removing one report.
    Every stored region lying in the remainder lies on one side of the
    cut. In particular this holds for connected components, since no
    connected subregion can meet two components of the remainder. -/
inductive Generated (l : Layout) : Mask → Prop where
  | root : Generated l (group (List.range l.size))
  | piece {a b : Mask} {d : Rule} : Generated l a → d ∈ l.rules →
      Sub b (minus a (group d.mask)) →
      (∀ i ∈ l.slots, Sub (group (l.region i)) (minus a (group d.mask)) →
        Sub (group (l.region i)) b ∨ Apart (group (l.region i)) b) →
      Generated l b

private inductive Cover (l : Layout) (h : History) : Mask → Prop where
  | zero : Cover l h empty
  | slot {i} : i ∈ l.slots → Cover l h (group (l.region i))
  | join {a b} : Separate a b h → Cover l h a → Cover l h b → Cover l h (union a b)

variable {l : Layout} {t : Table} {h : History} {a b x : Mask}

private theorem pieces (valid : h.all l.admits = true) {js}
    (split : l.splitOK js = true) : Cover l h (group (l.flatten js)) := by
  induction js with
  | nil =>
    rw [show group (l.flatten []) = empty by funext; simp [group,flatten,empty]]
    exact .zero
  | cons j js ih =>
    simp only [splitOK,Bool.and_eq_true,List.contains_iff_mem] at split
    have eq : group (l.flatten (j :: js)) = union (group (l.region j)) (group (l.flatten js)) := by
      funext i; simp [group,flatten,union]
    rw [eq]
    exact .join (separate valid split.1.1.2 split.1.2) (.slot split.1.1.1) (ih split.2)

private theorem drop (verified : l.checked = true) (valid : h.all l.admits = true)
    {d : Rule} (mem : d ∈ l.rules) (c : Cover l h a) : Cover l h (minus a (group d.mask)) := by
  induction c with
  | zero => exact .zero
  | @slot i mi =>
    have check := (Bool.and_eq_true_iff.mp verified).2
    have spec := List.all_eq_true.mp (List.all_eq_true.mp check d mem) i mi
    obtain ⟨split,e⟩ := Bool.and_eq_true_iff.mp spec
    have ans := pieces valid split
    rw [same_eq e] at ans
    have diff (u v : Region) : group (u.filter fun i => !v.contains i) = minus (group u) (group v) := by
      funext i; simp [group,minus,inter,outside]
    rw [diff] at ans
    exact ans
  | @join u v sep _ _ ih jh =>
    have e : minus (union u v) (group d.mask) =
        union (minus u (group d.mask)) (minus v (group d.mask)) := by
      funext i; simp only [minus,union,inter,outside]
      cases u i <;> cases v i <;> cases group d.mask i <;> rfl
    rw [e]
    exact .join (sep.shrink (Capacity.minus_sub _ _) (Capacity.minus_sub _ _)) ih jh

private theorem cut (c : Cover l h x) (within : Sub x a)
    (whole : ∀ i ∈ l.slots, Sub (group (l.region i)) a →
      Sub (group (l.region i)) b ∨ Apart (group (l.region i)) b) :
    Cover l h (inter x b) := by
  induction c with
  | zero => exact .zero
  | @slot i mi =>
    rcases whole i mi within with sub | apart
    · rw [show inter (group (l.region i)) b = group (l.region i) by
        funext j; have := sub j; simp only [inter]; grind]
      exact .slot mi
    · rw [show inter (group (l.region i)) b = empty by
        funext j; have := apart j; simp only [inter,empty]; grind]
      exact .zero
  | @join u v sep _ _ ih jh =>
    have e : inter (union u v) b = union (inter u b) (inter v b) := by
      funext i; simp only [union,inter]
      cases u i <;> cases v i <;> cases b i <;> rfl
    rw [e]
    refine .join (sep.shrink (fun _ m => (Bool.and_eq_true_iff.mp m).1)
      (fun _ m => (Bool.and_eq_true_iff.mp m).1)) (ih ?_) (jh ?_)
    · intro i m; exact within i (Bool.or_eq_true_iff.mpr (.inl m))
    · intro i m; exact within i (Bool.or_eq_true_iff.mpr (.inr m))

private theorem subset_root (gen : l.Generated a) : Sub a (group (List.range l.size)) := by
  induction gen with
  | root => exact fun _ m => m
  | piece _ _ sub _ ih => exact fun i m => ih i ((Bool.and_eq_true_iff.mp (sub i m)).1)

private theorem overlap (verified : l.checked = true) (valid : h.all l.admits = true)
    {i} (mi : i ∈ l.slots) (gi : l.Generated (group (l.region i))) (gen : l.Generated a) :
    Cover l h (inter (group (l.region i)) a) := by
  induction gen with
  | root =>
    rw [show inter (group (l.region i)) (group (List.range l.size)) = group (l.region i) by
      funext j; have := subset_root gi j; simp only [inter]; grind]
    exact .slot mi
  | @piece a b d _ mem sub whole ih =>
    have c := drop verified valid mem ih
    have eq : inter (minus (inter (group (l.region i)) a) (group d.mask)) b =
        inter (group (l.region i)) b := by
      funext j; have := sub j; simp only [minus,inter,outside] at *; grind
    rw [← eq]
    refine cut c ?_ whole
    intro j; simp only [minus,inter,outside]; grind

private theorem tight_cover (rep : l.Represents h t) (ok : (capacity h).ok = true)
    (c : Cover l h a) (inside : Sub ((capacity h).row a).bits b) :
    Tight (capacity h) (available t l.slots) (inter b a) := by
  have law := (capacity_complete h ok).1
  induction c with
  | zero =>
    have e : inter b empty = empty := by funext; simp [inter,empty]
    exact .zero (by simp [e,Capacity.floor,show outside empty = full from rfl])
  | @slot i mi =>
    let s := ((capacity h).row (group (l.region i))).bits
    have sub : Sub s (inter b (group (l.region i))) :=
      fun j m => Bool.and_eq_true_iff.mpr ⟨inside j m,(capacity h).supported _ j m⟩
    have up := Capacity.floor_mono law (a := inter b (group (l.region i))) (b := group (l.region i))
      (fun _ m => (Bool.and_eq_true_iff.mp m).2)
    have lo := (Capacity.fits law (u := l.region i) (b := s) (fun _ m => m)).1
    have z : (capacity h).floor empty = 0 := by simp [Capacity.floor,show outside empty = full from rfl]
    exact Tight.join (b := empty) sub (by simp [Sub,empty]) (fun _ _ => rfl)
      (by rw [z,Nat.add_zero]; exact Nat.le_antisymm (Nat.le_trans up lo) (Capacity.floor_mono law sub))
      (.row ⟨i,mi,rep.2 ok i mi ▸ rfl⟩) (.zero z)
  | @join u v sep _ _ ih jh =>
    have left : Sub u (union u v) := fun _ m => Bool.or_eq_true_iff.mpr (.inl m)
    have right : Sub v (union u v) := fun _ m => Bool.or_eq_true_iff.mpr (.inr m)
    have disjoint : Apart (inter b u) (inter b v) := by
      intro i; have := sep.1 i; simp only [inter]; grind
    refine .join ?_ ?_ disjoint (Tight.restrict_count law left right sep.1 (sep.add ok) b)
      (ih fun i m => inside i (Capacity.bits_mono law left i m))
      (jh fun i m => inside i (Capacity.bits_mono law right i m))
    · intro i; simp only [union,inter]; grind
    · intro i; simp only [union,inter]; grind

/-- The static component construction supplies the intersection
    hypothesis for every admitted history with a live table. -/
theorem intersections (verified : l.checked = true)
    (gen : ∀ i ∈ l.slots, l.Generated (group (l.region i)))
    (valid : h.all l.admits = true) (rep : l.Represents h t) (ok : (capacity h).ok = true) :
    l.Intersections t (capacity h) := by
  have law := (capacity_complete h ok).1
  intro i mi j mj
  rw [rep.2 ok i mi,rep.2 ok j mj]
  let u := group (l.region i)
  let v := group (l.region j)
  let r := capacity h
  let b := inter (r.row u).bits (r.row v).bits
  have inside : Sub (r.row (inter u v)).bits b := fun k m => Bool.and_eq_true_iff.mpr
    ⟨Capacity.bits_mono law (fun _ p => (Bool.and_eq_true_iff.mp p).1) k m,
     Capacity.bits_mono law (fun _ p => (Bool.and_eq_true_iff.mp p).2) k m⟩
  have e : inter b (inter u v) = b := by
    funext k
    have := r.supported u k
    have := r.supported v k
    simp only [b,inter]
    grind
  rw [← show inter b (inter u v) = inter (r.row u).bits (r.row v).bits from e]
  exact tight_cover rep ok (overlap verified valid mi (gen i mi) (gen j mj)) inside

end Koto.Port.Cut.Handoff.Receipts.Layout
