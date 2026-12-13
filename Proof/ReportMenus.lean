import Proof.ReportExchange

/-! A room has movable tables and one fixed table. A bit means a table
is unavailable. Only unanimous readiness is observable. -/
namespace Koto.ReportMenus
open ReportExchange

abbrev Room (A : Type) := Option A → Bool
variable {A R : Type} [DecidableEq A]

def single (a : A) : Mask (Option A) := fun j => decide (j = some a)

def cuts (p : List A) := p.map single

def clear (x : Room A) : Prop := ∀ i, x i = false

def outside (p : List A) (x : Room A) : Prop :=
  x none = false ∧ ∀ a, a ∉ p → x (some a) = false

/-- After committing to p, each movable table needs one bit. All
positions left together at the host need just one joint answer. -/
def Visible (p : List A) (x y : Room A) : Prop :=
  (∀ a ∈ p, x (some a) = y (some a)) ∧ (outside p x ↔ outside p y)

private theorem free (p : List A) (j : Option A) :
    cell (cuts p) none j = true ↔ ∀ a ∈ p, j ≠ some a := by
  rw [cell_iff]
  constructor
  · intro h a ha e
    have eq := h (single a) (List.mem_map_of_mem ha)
    simp [single,e] at eq
  · intro h m mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    simp [single,h a ha]

private theorem kept (p : List A) {a : A} (ha : a ∉ p) :
    cell (cuts p) none (some a) = true :=
  (free p _).mpr fun _ hb eq => ha (Option.some.inj eq ▸ hb)

private theorem alone (p : List A) {a : A} (ha : a ∈ p) (j : Option A) :
    cell (cuts p) (some a) j = true ↔ j = some a := by
  rw [cell_iff]
  constructor
  · intro h
    have e := h (single a) (List.mem_map_of_mem ha)
    simpa [single] using e
  · rintro rfl _ _
    rfl

private def Clean (m : Mask (Option A)) (x : Room A) := ∀ j, m j = true → x j = false

omit [DecidableEq A] in
private theorem clean_iff (m : Mask (Option A)) (x z : Room A) :
    clear (mix m x z) ↔ Clean m x ∧ Clean (fun j => !m j) z := by
  constructor
  · intro h
    constructor
    · exact fun j e => by simpa [mix,e] using h j
    · intro j e
      have off : m j = false := by simpa using e
      simpa [mix,off] using h j
  · rintro ⟨l,r⟩ j
    cases e : m j
    · simpa [mix,e] using r j (by simp [e])
    · simpa [mix,e] using l j e

private theorem on_fixed (p : List A) (x : Room A) :
    Clean (cell (cuts p) none) x ↔ outside p x := by
  constructor
  · intro h
    exact ⟨h none (by simp [free]),fun a ha => h (some a) (kept p ha)⟩
  · rintro ⟨l,r⟩ (_ | a) h
    · exact l
    · exact r a (fun ha => (free p _).mp h a ha rfl)

private theorem on_moving (p : List A) (x : Room A) {a : A} (ha : a ∈ p) :
    Clean (cell (cuts p) (some a)) x ↔ x (some a) = false := by
  simp [Clean,alone p ha]

theorem profile_iff (p : List A) (x y : Room A) :
    profile clear (cuts p) x = profile clear (cuts p) y ↔ Visible p x y := by
  have test (i : Option A) (w : Room A) :
      profile clear (cuts p) w i (fun _ => false) ↔ Clean (cell (cuts p) i) w := by
    rw [profile,clean_iff]
    exact ⟨And.left,fun h => ⟨h,fun _ _ => rfl⟩⟩
  constructor
  · intro h
    have eq (i : Option A) : Clean (cell (cuts p) i) x ↔ Clean (cell (cuts p) i) y := by
      rw [← test,← test,h]
    constructor
    · intro a ha
      have he := eq (some a)
      rw [on_moving p x ha,on_moving p y ha] at he
      exact Bool.eq_iff_iff.mpr (by simpa using not_congr he)
    · simpa only [on_fixed] using eq none
  · rintro ⟨selected,rest⟩
    funext i z
    apply propext
    rw [profile,profile,clean_iff,clean_iff]
    apply and_congr_left'
    cases i with
    | none => simpa only [on_fixed] using rest
    | some a =>
      by_cases ha : a ∈ p
      · rw [on_moving p x ha,on_moving p y ha,selected a ha]
      · have e : cell (cuts p) (some a) = cell (cuts p) none := by
          funext j
          apply Bool.eq_iff_iff.mpr
          have off (m) (ok : m ∈ cuts p) : m (some a) = m none :=
            ((cell_iff none (some a)).mp (kept p ha) m ok).symm
          rw [cell_iff,cell_iff]
          exact ⟨fun h m hm => (off m hm).symm.trans (h m hm),
                 fun h m hm => (off m hm).trans (h m hm)⟩
        rw [e,on_fixed,on_fixed,rest]

theorem sufficient_iff (p : List A) (save : Room A → R) :
    Supports clear (cuts p) save ↔ ∀ x y, save x = save y → Visible p x y := by
  simp only [supports_iff,profile_iff]

/-- Lists represent sets. The law includes reordering and contraction. -/
def Down (D : List A → Prop) := ∀ ⦃p q⦄, p ⊆ q → D q → D p

def archive (D : List A → Prop) (x : Room A) : (A → Prop) × Prop :=
  (fun a => D [a] ∧ x (some a) = true, ∃ p, D p ∧ outside p x)

variable {D : List A → Prop}

omit [DecidableEq A] in
private theorem unit (down : Down D) {p} (ok : D p) {a} (ha : a ∈ p) : D [a] := by
  apply down _ ok
  simpa using ha

omit [DecidableEq A] in
private theorem reveal (down : Down D) {p} (ok : D p) (x : Room A) :
    outside p x ↔ (archive D x).2 ∧ ∀ a, (archive D x).1 a → a ∈ p := by
  constructor
  · intro hx
    refine ⟨⟨p,ok,hx⟩,?_⟩
    rintro a ⟨_,yes⟩
    exact Classical.byContradiction fun no => by simp [hx.2 a no] at yes
  · rintro ⟨⟨q,admit,clean⟩,sub⟩
    refine ⟨clean.1,?_⟩
    intro a ha
    by_cases h : a ∈ q
    · exact Bool.eq_false_iff.mpr fun yes => ha (sub a ⟨unit down admit h,yes⟩)
    · exact clean.2 a h

theorem supports (down : Down D) {p} (ok : D p) :
    Supports clear (cuts p) (archive D) := by
  rw [sufficient_iff]
  intro x y eq
  constructor
  · intro a ha
    have e := congrFun (congrArg Prod.fst eq) a
    exact Bool.eq_iff_iff.mpr (by simpa [archive,unit down ok ha] using e.to_iff)
  · rw [reveal down ok,reveal down ok,eq]

/-- The intersection of the information requirements of all choices
has a concrete representation with only one extra flag. -/
theorem least (down : Down D) (save : Room A → R) :
    (∀ p, D p → Supports clear (cuts p) save) ↔
      ∀ x y, save x = save y → archive D x = archive D y := by
  constructor
  · intro h x y eq
    have agree (p) (ok : D p) := (sufficient_iff p save).mp (h p ok) x y eq
    apply Prod.ext
    · funext a
      by_cases ok : D [a]
      · simp [archive,(agree [a] ok).1 a (by simp)]
      · simp [archive,ok]
    · apply propext
      constructor
      · rintro ⟨p,ok,v⟩
        exact ⟨p,ok,(agree p ok).2.mp v⟩
      · rintro ⟨p,ok,v⟩
        exact ⟨p,ok,(agree p ok).2.mpr v⟩
  · exact fun h _ ok x y eq => supports down ok x y (h x y eq)

/-- All moving positions in p are unavailable. The fixed table can
be set independently. -/
def witness (p : List A) (fixed : Bool) : Room A
  | none => fixed
  | some a => decide (a ∈ p)

private theorem flag (down : Down D) (p : List A) (b : Bool) :
    (archive D (witness p b)).2 ↔ b = false ∧ D p := by
  constructor
  · rintro ⟨q,ok,clean⟩
    refine ⟨clean.1,down ?_ ok⟩
    intro a ha
    exact Classical.byContradiction fun no => by
      have h := clean.2 a no
      simp [witness,ha] at h
  · rintro ⟨rfl,ok⟩
    exact ⟨p,ok,rfl,fun a ha => by simp [witness,ha]⟩

/-- Conversely every downward closed family occurs for the same
unanimity decision and the same single-position exchanges. -/
theorem realize (down : Down D) (p : List A) :
    Supports clear (cuts p) (archive D) ↔ D p := by
  refine ⟨fun h => ?_,supports down⟩
  apply Classical.byContradiction
  intro no
  have eq : archive D (witness p true) = archive D (witness p false) := by
    apply Prod.ext
    · rfl
    · exact propext (by rw [flag down,flag down]; simp [no])
  have diff := ((sufficient_iff ..).mp h _ _ eq).2.mpr (show outside p (witness p false) from
    ⟨rfl,fun a ha => by simp [witness,ha]⟩)
  exact Bool.noConfusion diff.1

/-- One record for every subset of the individually movable positions.
Exactly the admitted subsets have a second record. -/
theorem image_iff (down : Down D) (p : List A) (b : Prop) :
    (∃ x, archive D x = (fun a => a ∈ p,b)) ↔
      (∀ a ∈ p, D [a]) ∧ (b → D p) := by
  constructor
  · rintro ⟨x,eq⟩
    have inside (a) (ha : a ∈ p) : D [a] ∧ x (some a) = true :=
      (congrFun (congrArg Prod.fst eq) a).mpr ha
    refine ⟨fun a ha => (inside a ha).1,?_⟩
    intro hb
    obtain ⟨q,ok,clean⟩ := (congrArg Prod.snd eq).mpr hb
    apply down _ ok
    intro a ha
    exact Classical.byContradiction fun no => by
      have h := (inside a ha).2
      simp [clean.2 a no] at h
  · classical
    rintro ⟨each,ok⟩
    refine ⟨witness p (decide (¬b)),Prod.ext ?_ ?_⟩
    · funext a
      apply propext
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨each a h,decide_eq_true h⟩⟩
    · apply propext
      change (archive D _).2 ↔ b
      rw [flag down]
      simp [and_iff_left_of_imp ok]

end Koto.ReportMenus
