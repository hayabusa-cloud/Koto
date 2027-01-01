import Proof.LinkSchedule
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Sort.Lemmas

/-! A linked occurrence has one source commitment and one call interval at
    each participating role. Equal clock readings are ordered by reference
    occurrence. A finite observation can use one later time for all as-yet
    unseen entries and returns. -/
namespace Koto.Link.CallWindow

structure Window where
  first : Nat
  last : Nat
  deriving DecidableEq, Repr

def Window.contains (w : Window) (t : Nat) : Prop := w.first ≤ t ∧ t ≤ w.last

def Window.meet (a b : Window) : Window :=
  ⟨max a.first b.first, min a.last b.last⟩

theorem Window.meet_contains (a b : Window) (t : Nat) :
    (a.meet b).contains t ↔ a.contains t ∧ b.contains t := by
  simp only [Window.meet, Window.contains, Nat.max_le, Nat.le_min]
  exact ⟨fun ⟨⟨ai,bi⟩,ao,bo⟩ => ⟨⟨ai,ao⟩,bi,bo⟩,
    fun ⟨⟨ai,ao⟩,bi,bo⟩ => ⟨⟨ai,bi⟩,ao,bo⟩⟩

/-- A completed receive already places the send entry before its return.
    The remaining cross-role condition is precisely the one that a receipt
    or earlier evidence of receiver entry must supply. -/
theorem receipt_condition (tx rx : Window) (ht : tx.first ≤ tx.last)
    (hr : rx.first ≤ rx.last) (delivered : tx.first ≤ rx.last) :
    (∃ t, (tx.meet rx).contains t) ↔ rx.first ≤ tx.last := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨a,b⟩ := (Window.meet_contains ..).mp h
    exact Nat.le_trans b.1 a.2
  · intro h
    refine ⟨max tx.first rx.first, (Window.meet_contains ..).mpr ?_⟩
    exact ⟨⟨Nat.le_max_left .., Nat.max_le.mpr ⟨ht,h⟩⟩,
      ⟨Nat.le_max_right .., Nat.max_le.mpr ⟨delivered,hr⟩⟩⟩

abbrev Clock (m : Nat) := Nat → Fin m → Window

def joint (event : Fin m → Event) (clock : Clock m) (i : Fin m) : Window :=
  match event i with
  | .localAction a => clock a i
  | .wire a b _ => (clock a i).meet (clock b i)

def takesPart (event : Fin m → Event) (r : Nat) (i : Fin m) : Bool :=
  ((event i).port r).isSome

theorem joint_contains (event : Fin m → Event) (clock : Clock m) (i : Fin m) (t : Nat) :
    (joint event clock i).contains t ↔
      ∀ r, takesPart event r i = true → (clock r i).contains t := by
  cases e : event i with
  | localAction a =>
    simp [joint, e, takesPart, Event.port]
  | wire a b v =>
    rw [joint, e, Window.meet_contains]
    constructor
    · rintro ⟨ha,hb⟩ r h
      by_cases same : a = r
      · simpa [← same] using ha
      · have eq : b = r := by simpa [takesPart, e, Event.port, same] using h
        simpa [← eq] using hb
    · intro h
      exact ⟨h a (by simp [takesPart,e,Event.port]),
        h b (by by_cases same : a = b <;> simp [takesPart,e,Event.port,same])⟩

def localIds (event : Fin m → Event) (r : Nat) :=
  (List.finRange m).filter (takesPart event r)

def Serial (n : Nat) (event : Fin m → Event) (clock : Clock m) : Prop :=
  ∀ r : Fin n, (localIds event r).Pairwise
    (fun i j => (clock r i).last ≤ (clock r j).first)

private theorem prior {event : Fin m → Event} {clock : Clock m}
    (serial : Serial n event clock) (r : Fin n) {i j : Fin m}
    (hi : takesPart event r i = true) (hj : takesPart event r j = true) (lt : i < j) :
    (clock r i).last ≤ (clock r j).first := by
  have memi : i ∈ localIds event r := by simp [localIds, hi]
  have memj : j ∈ localIds event r := by simp [localIds, hj]
  have order := (List.pairwise_lt_finRange m).filter (takesPart event r)
  obtain ⟨x,hx,ex⟩ := List.getElem_of_mem memi
  obtain ⟨y,hy,ey⟩ := List.getElem_of_mem memj
  have xy : x < y := by
    by_cases rev : y < x
    · have back : j < i := ey ▸ ex ▸ order.rel_getElem_of_lt hy hx rev
      omega
    · have ne : x ≠ y := by
        rintro rfl
        have eq := ex.symm.trans ey
        omega
      omega
  exact ex ▸ ey ▸ (serial r).rel_getElem_of_lt hx hy xy

def Fits (event : Fin m → Event) (clock : Clock m) (point : Fin m → Nat) : Prop :=
  ∀ i, (joint event clock i).contains (point i)

private def before (point : Fin m → Nat) (i j : Fin m) : Bool :=
  decide (point i < point j ∨ point i = point j ∧ i ≤ j)

def ordered (point : Fin m → Nat) : List (Fin m) :=
  (List.finRange m).mergeSort (before point)

private theorem ordered_sorted (point : Fin m → Nat) :
    (ordered point).Pairwise (fun i j => before point i j = true) := by
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    simp only [before, decide_eq_true_eq] at *
    omega
  · intro a b
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    omega

private theorem role_order (event : Fin m → Event) (clock : Clock m)
    (serial : Serial n event clock) (point : Fin m → Nat) (fits : Fits event clock point)
    (r : Fin n) :
    (ordered point).filter (takesPart event r) = localIds event r := by
  apply List.Perm.eq_of_pairwise (le := fun i j : Fin m => i ≤ j)
    (fun _ _ _ _ h k => Fin.le_antisymm h k)
  · apply ((ordered_sorted point).filter (takesPart event r)).imp_of_mem
    intro i j hi hj le
    by_cases right : i ≤ j
    · exact right
    have lt : j < i := by omega
    have pi := (List.mem_filter.mp hi).2
    have pj := (List.mem_filter.mp hj).2
    have order := prior serial r pj pi lt
    have ai := ((joint_contains ..).mp (fits i) r pi).1
    have aj := ((joint_contains ..).mp (fits j) r pj).2
    simp only [before, decide_eq_true_eq] at le
    omega
  · exact (List.pairwise_le_finRange m).filter _
  · exact (List.mergeSort_perm ..).filter _

private theorem projected (event : Fin m → Event) (r : Nat) (ids : List (Fin m)) :
    ports r (ids.map event) =
      (ids.filter (takesPart event r)).filterMap (fun i => (event i).port r) := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    cases val : (event i).port r <;> simp_all [ports, takesPart]

/-- Every independent choice of a time inside each joint window yields a
    source execution in chronological order, with the original end states. -/
theorem source_run {s f : Network n} (event : Fin m → Event) (clock : Clock m)
    (ref : Run s ((List.finRange m).map event) f) (serial : Serial n event clock)
    (point : Fin m → Nat) (fits : Fits event clock point) :
    Run s ((ordered point).map event) f := by
  obtain ⟨legal, localSteps⟩ := (compose_iff ..).mp ref
  apply (compose_iff ..).mpr
  constructor
  · exact ((List.mergeSort_perm ..).map event).all_eq.trans legal
  · intro r
    have same : ports r ((ordered point).map event) = ports r ((List.finRange m).map event) := by
      rw [projected, projected, role_order event clock serial point fits r]
      rfl
    rw [follow_ports, same, ← follow_ports]
    exact localSteps r

def Admissible (event : Fin m → Event) (clock : Clock m) : Prop :=
  ∀ i, (joint event clock i).first ≤ (joint event clock i).last

theorem exists_iff {s f : Network n} (event : Fin m → Event) (clock : Clock m)
    (ref : Run s ((List.finRange m).map event) f) (serial : Serial n event clock) :
    (∃ p, Fits event clock p ∧ Run s ((ordered p).map event) f) ↔ Admissible event clock := by
  constructor
  · rintro ⟨_,h,_⟩ i
    exact Nat.le_trans (h i).1 (h i).2
  · intro h
    have fits : Fits event clock (fun i => (joint event clock i).last) :=
      fun i => ⟨h i, Nat.le_refl _⟩
    exact ⟨_, fits, source_run event clock ref serial _ fits⟩

/-- A cut must include each first return and can include only calls entered
    by every party. Every subset between these bounds is attainable in a
    chronological execution of the actual linked source. -/
theorem cut_iff {s f : Network n} (event : Fin m → Event) (clock : Clock m)
    (ref : Run s ((List.finRange m).map event) f) (serial : Serial n event clock)
    (ok : Admissible event clock) (now : Nat) (kept : Fin m → Bool) :
    (∃ p, Fits event clock p ∧ Run s ((ordered p).map event) f ∧
      ∀ i, kept i = true ↔ p i ≤ now) ↔
      ∀ i, ((joint event clock i).last ≤ now → kept i = true) ∧
        (kept i = true → (joint event clock i).first ≤ now) := by
  constructor
  · rintro ⟨p, fits, _, h⟩ i
    exact ⟨fun closed => (h i).mpr (Nat.le_trans (fits i).2 closed),
      fun take => Nat.le_trans (fits i).1 ((h i).mp take)⟩
  · intro bounds
    let p i := if kept i then (joint event clock i).first else (joint event clock i).last
    have fits : Fits event clock p := by
      intro i
      cases keep : kept i <;> simp [p, keep, Window.contains, ok i]
    refine ⟨p, fits, source_run event clock ref serial p fits, ?_⟩
    intro i
    cases keep : kept i with
    | true => simp [p, keep, (bounds i).2 keep]
    | false =>
      have later : ¬ (joint event clock i).last ≤ now := fun h => by
        have := (bounds i).1 h
        simp_all
      simp [p, keep, later]

private theorem take_through (p : α → Nat) (now : Nat) (xs : List α)
    (order : xs.Pairwise (fun a b => p a ≤ p b)) :
    xs.takeWhile (fun i => decide (p i ≤ now)) =
      xs.filter (fun i => decide (p i ≤ now)) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    have bounds := List.pairwise_cons.mp order
    by_cases early : p a ≤ now
    · simp [early, ih bounds.2]
    · have empty : tail.filter (fun i => decide (p i ≤ now)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        simp only [decide_eq_true_eq]
        exact fun h => early (Nat.le_trans (bounds.1 i hi) h)
      simp [early, empty]

private theorem split_run {s f : Network n} (xs ys : List Event)
    (h : Run s (xs ++ ys) f) : ∃ u, Run s xs u ∧ Run u ys f := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil, h⟩
  | cons x tail ih =>
    cases h with
    | cons legal step rest =>
      obtain ⟨u, left, right⟩ := ih rest
      exact ⟨u, .cons legal step left, right⟩

/-- The mask selected at a time is a genuine execution prefix. The same
    source execution can continue from its intermediate network. -/
theorem cut_run {s f : Network n} (event : Fin m → Event) (clock : Clock m)
    (ref : Run s ((List.finRange m).map event) f) (serial : Serial n event clock)
    (point : Fin m → Nat) (fits : Fits event clock point) (now : Nat) :
    let ids := ordered point
    let elapsed i := decide (point i ≤ now)
    ∃ u, Run s ((ids.filter elapsed).map event) u ∧
      Run u ((ids.dropWhile elapsed).map event) f := by
  dsimp only
  have sorted : (ordered point).Pairwise (fun a b => point a ≤ point b) := by
    apply (ordered_sorted point).imp
    intro a b h
    simp only [before, decide_eq_true_eq] at h
    omega
  rw [← take_through point now (ordered point) sorted]
  apply split_run
  rw [← List.map_append, List.takeWhile_append_dropWhile]
  exact source_run event clock ref serial point fits

def Optional (w : Window) (now : Nat) : Prop := w.first ≤ now ∧ now < w.last

theorem optional_disjoint (event : Fin m → Event) (clock : Clock m)
    (serial : Serial n event clock) (r : Fin n) {i j : Fin m} (ne : i ≠ j)
    (hi : Optional (joint event clock i) now) (hj : Optional (joint event clock j) now) :
    ¬ (takesPart event r i = true ∧ takesPart event r j = true) := by
  rintro ⟨pi,pj⟩
  have left (k) (opt : Optional (joint event clock k) now) (part : takesPart event r k = true) :
      (clock r k).first ≤ now ∧ now < (clock r k).last := by
    have a := (joint_contains event clock k now).mp ⟨opt.1, Nat.le_of_lt opt.2⟩ r part
    have b := (joint_contains event clock k (joint event clock k).last).mp
      ⟨Nat.le_trans opt.1 (Nat.le_of_lt opt.2), Nat.le_refl _⟩ r part
    exact ⟨a.1, Nat.lt_of_lt_of_le opt.2 b.2⟩
  have ai := left i hi pi
  have aj := left j hj pj
  by_cases lt : i < j
  · have := prior serial r pi pj lt; omega
  · have := prior serial r pj pi (by omega); omega

abbrev Rows := Nat → List Window

/-- Raw endpoint logs have local order and no global occurrence identifiers. -/
def Binds (n : Nat) (event : Fin m → Event) (rows : Rows) (clock : Clock m) : Prop :=
  ∀ r : Fin n, (localIds event r).map (clock r) = rows r

/-- Zero-based position in the log of a participating role. -/
def slot (event : Fin m → Event) (r : Nat) (i : Fin m) : Nat :=
  (localIds event r).idxOf i

def recover (event : Fin m → Event) (rows : Rows) : Clock m := fun r i =>
  ((rows r)[slot event r i]?).getD ⟨0, 0⟩

private theorem row_at {event : Fin m → Event} {rows : Rows} {clock : Clock m}
    (bound : Binds n event rows clock) (r : Fin n) (i : Fin m)
    (member : i ∈ localIds event r) : (rows r)[slot event r i]? = some (clock r i) := by
  unfold slot
  rw [← bound r, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem member), List.getElem_idxOf]
  rfl

theorem recover_at {event : Fin m → Event} {rows : Rows} {clock : Clock m}
    (bound : Binds n event rows clock) (r : Fin n) (i : Fin m)
    (member : i ∈ localIds event r) : recover event rows r i = clock r i := by
  rw [recover, row_at bound r i member]
  rfl

theorem recover_binds {event : Fin m → Event} {rows : Rows}
    (sizes : ∀ r : Fin n, (localIds event r).length = (rows r).length) :
    Binds n event rows (recover event rows) := by
  intro r
  have unique : (localIds event r).Nodup := (List.nodup_finRange m).filter (takesPart event r)
  apply List.ext_getElem (by rw [List.length_map, sizes r])
  intro k h hk
  rw [List.length_map] at h
  rw [List.getElem_map, recover, slot, unique.idxOf_getElem k h, List.getElem?_eq_getElem hk]
  rfl

/-- Two bindings of the same reports must agree on every participating call,
    even when consecutive payloads, directions and peers are identical. -/
theorem binding_unique {event : Fin m → Event} {rows : Rows} {a b : Clock m}
    (ha : Binds n event rows a) (hb : Binds n event rows b) (r : Fin n)
    (member : i ∈ localIds event r) : a r i = b r i :=
  (recover_at ha r i member).symm.trans (recover_at hb r i member)

def Serialized (n : Nat) (rows : Rows) : Prop :=
  ∀ r : Fin n, (rows r).Pairwise (fun a b => a.last ≤ b.first)

/-- Reference order breaks ties between independent timing failures. -/
def firstGap (event : Fin m → Event) (clock : Clock m) : Option (Fin m) :=
  (List.finRange m).find? fun i =>
    let w := joint event clock i
    decide (w.last < w.first)

theorem firstGap_spec {event : Fin m → Event} {clock : Clock m} {i : Fin m} :
    firstGap event clock = some i ↔
      (joint event clock i).last < (joint event clock i).first ∧
      ∀ j < i, (joint event clock j).first ≤ (joint event clock j).last := by
  rw [firstGap, List.find?_eq_some_iff_getElem]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k, hk, rfl, before⟩ j hj
    simpa using before j.val (by simpa [Fin.lt_def] using hj)
  · intro before
    refine ⟨i.val, by simp, by simp, fun j hj => before _ ?_⟩
    simpa [Fin.lt_def] using hj

/-- Once local calls have valid intervals, an empty intersection always
    identifies two actual rows. Neither mark can come from a missing row. -/
theorem gap_calls {event : Fin m → Event} {rows : Rows} {clock : Clock m} {i : Fin m}
    (bound : Binds n event rows clock) (valid : ∀ r : Fin n, ∀ w ∈ rows r, w.first ≤ w.last)
    (legal : (event i).legal n = true) (gap : firstGap event clock = some i) :
    ∃ a b v, event i = .wire a b v ∧
      (rows a)[slot event a i]? = some (clock a i) ∧
      (rows b)[slot event b i]? = some (clock b i) ∧
      ((clock a i).last < (clock b i).first ∨ (clock b i).last < (clock a i).first) := by
  have side (r : Nat) (hr : r < n) (part : takesPart event r i = true) :
      (rows r)[slot event r i]? = some (clock r i) ∧ (clock r i).first ≤ (clock r i).last := by
    have atRow := row_at bound ⟨r, hr⟩ i (by simpa [localIds] using part)
    exact ⟨atRow, valid ⟨r, hr⟩ _ (List.mem_of_getElem? atRow)⟩
  have bad := (firstGap_spec.mp gap).1
  cases h : event i with
  | localAction a =>
    have ok := (side a (by simpa [h, Event.legal] using legal)
      (by simp [takesPart, h, Event.port])).2
    simp [joint, h, Nat.not_lt.mpr ok] at bad
  | wire a b v =>
    simp [h, Event.legal] at legal
    obtain ⟨tx, ht⟩ := side a legal.1.1 (by simp [takesPart, h, Event.port])
    obtain ⟨rx, hr⟩ := side b legal.1.2 (by simp [takesPart, h, Event.port, legal.2])
    refine ⟨a, b, v, rfl, tx, rx, ?_⟩
    simp only [joint, h, Window.meet] at bad
    omega

private theorem serial_iff (event : Fin m → Event) (rows : Rows) (clock : Clock m)
    (bound : Binds n event rows clock) : Serial n event clock ↔ Serialized n rows := by
  unfold Serial Serialized
  apply forall_congr'
  intro r
  rw [← bound r, List.pairwise_map]

private theorem recover_joint {event : Fin m → Event} {rows : Rows} {clock : Clock m}
    (bound : Binds n event rows clock) (i : Fin m) (legal : (event i).legal n = true) :
    joint event (recover event rows) i = joint event clock i := by
  have side (r : Nat) (hr : r < n) (part : takesPart event r i = true) :
      recover event rows r i = clock r i :=
    recover_at bound ⟨r,hr⟩ i (by simpa [localIds] using part)
  cases h : event i with
  | localAction a =>
    simp only [joint, h]
    exact side a (by simpa [h, Event.legal] using legal) (by simp [takesPart, h, Event.port])
  | wire a b v =>
    simp [h, Event.legal] at legal
    simp only [joint, h]
    rw [side a legal.1.1 (by simp [takesPart, h, Event.port]),
      side b legal.1.2 (by simp [takesPart, h, Event.port, legal.2])]

def accepts (n : Nat) (event : Fin m → Event) (rows : Rows) : Bool :=
  let clock := recover event rows
  decide (∀ r : Fin n, (localIds event r).map (clock r) = rows r) &&
  decide (∀ r : Fin n, (rows r).Pairwise (fun a b => a.last ≤ b.first)) &&
  decide (∀ i, (joint event clock i).first ≤ (joint event clock i).last)

/-- A completed set of role logs admits a timed source execution exactly
    when ordinal matching, local serialization and the joint windows pass.
    The witness on the right can choose any matching and commitment times. -/
theorem accepts_iff {s f : Network n} (event : Fin m → Event) (rows : Rows)
    (ref : Run s ((List.finRange m).map event) f) :
    accepts n event rows = true ↔ ∃ clock point, Binds n event rows clock ∧
      Serial n event clock ∧ Fits event clock point ∧ Run s ((ordered point).map event) f := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨bound, orderedRows⟩, good⟩
    have serial := (serial_iff _ _ _ bound).mpr orderedRows
    obtain ⟨p, fits, run⟩ := (exists_iff _ _ ref serial).mpr good
    exact ⟨_, p, bound, serial, fits, run⟩
  · rintro ⟨c, p, bound, serial, fits, _⟩
    refine ⟨⟨fun r => (List.map_congr_left (recover_at bound r)).trans (bound r),
      (serial_iff _ _ _ bound).mp serial⟩, ?_⟩
    intro i
    have legal := List.all_eq_true.mp ((compose_iff ..).mp ref).1 (event i)
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    rw [recover_joint bound i legal]
    exact Nat.le_trans (fits i).1 (fits i).2

end Koto.Link.CallWindow
