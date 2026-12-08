import Proof.ExclusionInterface

/-! A new holder acquires distinct ranges in sequence. Until the last one
is held it cannot use the resource, but its earlier locks can mask a probe. -/
namespace Koto.Exclusion.Acquisition
open Exclusion

def pending (last : Entry → Nat) (e : Entry) : Entry := ⟨false,e.pins.filter (· != last e)⟩
def expanded (es : List Entry) (last : Entry → Nat) :=
  es ++ (es.filter Entry.borrows).map (pending last)

private theorem early_masks {es last e p} (listed : e ∈ es) (b : e.borrows = true)
    (pin : p ∈ e.pins) (early : p ≠ last e) : usable (expanded es last) p = false := by
  have present : pending last e ∈ independent (expanded es last) := List.mem_filter.mpr
    ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,b⟩)),rfl⟩
  have occupiedPin := (occupied_iff ..).mpr ⟨_,present,List.mem_filter.mpr ⟨pin,by simp [early]⟩⟩
  simp [usable,occupiedPin]

theorem fixed_order (es : List Entry) (last : Entry → Nat) (ps : List Nat) :
    Hits (needs (expanded es last)) ps ↔ ∀ e ∈ es, e.borrows = true →
      last e ∈ e.pins ∧ last e ∈ ps ∧ usable (expanded es last) (last e) = true := by
  rw [hits_iff]
  constructor
  · intro hit e listed b
    obtain ⟨p,pin,clean,probe⟩ := hit e (List.mem_append_left _ listed) b
    by_cases same : p = last e
    · exact same ▸ ⟨pin,probe,clean⟩
    · exact False.elim (Bool.noConfusion (clean.symm.trans (early_masks listed b pin same)))
  · intro ok e mem b
    rcases List.mem_append.mp mem with old | added
    · obtain ⟨pin,probe,clean⟩ := ok e old b
      exact ⟨last e,pin,clean,probe⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp added
      simp [pending] at b

def Exact (es : List Entry) (ps : List Nat) : Prop :=
  (∀ p ∈ ps, usable es p = true) ∧
  ∀ e ∈ es, e.borrows = true → ∃ p ∈ e.pins, p ∈ ps ∧
    ∀ q ∈ e.pins, q ∈ ps → q = p

instance (es : List Entry) (ps : List Nat) : Decidable (Exact es ps) := by
  unfold Exact
  infer_instance

def lastRange (ps : List Nat) (e : Entry) : Nat := (e.pins.find? ps.contains).getD 0

theorem compose (es fs : List Entry) (ps : List Nat) :
    Exact (es++fs) ps ↔ Exact es ps ∧ Exact fs ps := by
  have mask (p) : usable (es++fs) p = (usable es p && usable fs p) := by
    simp [usable,occupied,independent,List.filter_append,List.any_append,Bool.not_or]
  simp only [Exact,List.mem_append,mask,Bool.and_eq_true]
  grind

private theorem unique_last {es ps} (one : Exact es ps) {e} (he : e ∈ es) (hb : e.borrows = true) :
    lastRange ps e ∈ e.pins ∧ lastRange ps e ∈ ps ∧
      ∀ q ∈ e.pins, q ∈ ps → q = lastRange ps e := by
  obtain ⟨p,hp,probe,unique⟩ := one.2 e he hb
  cases found : e.pins.find? ps.contains with
  | none => exact False.elim ((List.find?_eq_none.mp found p hp) (by simpa using probe))
  | some q =>
    have member := List.mem_of_find?_eq_some found
    have used : q ∈ ps := by simpa using List.find?_some found
    have eq := unique q member used
    simpa [lastRange,found,eq] using And.intro hp (And.intro probe unique)

def preparation (ps : List Nat) (e : Entry) :=
  if e.borrows then (pending (lastRange ps) e).pins else e.pins
def order (ps : List Nat) (e : Entry) :=
  preparation ps e ++ (if e.borrows then [lastRange ps e] else [])

theorem order_pins {es ps e} (one : Exact es ps) (he : e ∈ es) (p : Nat) :
    p ∈ order ps e ↔ p ∈ e.pins := by
  cases b : e.borrows
  · simp [order,preparation,b]
  · have present := (unique_last one he b).1
    by_cases same : p = lastRange ps e <;> simp [order,preparation,pending,b,same,present]

theorem before_final {es ps e} (one : Exact es ps) (he : e ∈ es) {p}
    (held : p ∈ preparation ps e) : p ∉ ps := by
  intro used
  cases b : e.borrows
  · have pin : p ∈ e.pins := by simpa [preparation,b] using held
    have occ := (occupied_iff (independent es) p).mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [b]⟩,pin⟩
    have allowed := one.1 p used
    simp [usable,occ] at allowed
  · have front : p ∈ e.pins ∧ p ≠ lastRange ps e := by simpa [preparation,pending,b] using held
    exact front.2 ((unique_last one he b).2.2 p front.1 used)

private theorem covers {es ps} (one : Exact es ps) : Hits (needs es) ps := by
  apply (hits_iff ..).mpr
  intro e he b
  obtain ⟨p,pin,mem,_⟩ := one.2 e he b
  exact ⟨p,pin,one.1 p mem,mem⟩

/-- Any number of attempts can pause at any earlier prefix, including
multiple simultaneous attempts for the same entry. -/
theorem prefixes {es ps xs} (one : Exact es ps) (listed : xs ⊆ es) (partials : List Entry)
    (early : ∀ a ∈ partials, ∃ e ∈ es, a.pins ⊆ preparation ps e) :
    ps.all (fun p => !(occupied (xs++partials) p)) = clear xs := by
  rw [← decision listed (covers one),List.filter_eq_self.mpr one.1]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.not_eq_true']
  have point (p) (hp : p ∈ ps) : occupied (xs++partials) p = occupied xs p := by
    cases o : occupied partials p
    · change (xs++partials).any _ = xs.any _
      unfold occupied at o
      simp only [List.any_append,o,Bool.or_false]
    · obtain ⟨a,ha,mem⟩ := (occupied_iff ..).mp o
      obtain ⟨e,he,sub⟩ := early a ha
      exact False.elim (before_final one he (sub mem) hp)
  exact ⟨fun h p hp => (point p hp).symm.trans (h p hp),fun h p hp => (point p hp).trans (h p hp)⟩

theorem exact_order {es ps} (one : Exact es ps) :
    Hits (needs (expanded es (lastRange ps))) ps := by
  apply (fixed_order ..).mpr
  intro e member b
  obtain ⟨pin,probe,_⟩ := unique_last one member b
  refine ⟨pin,probe,?_⟩
  cases occupiedNow : occupied (independent (expanded es (lastRange ps))) (lastRange ps e)
  · simp [usable,occupiedNow]
  · obtain ⟨f,hf,inPins⟩ := (occupied_iff ..).mp occupiedNow
    obtain ⟨he,benign⟩ := List.mem_filter.mp hf
    rcases List.mem_append.mp he with old | pre
    · have masked := (occupied_iff (independent es) _).mpr ⟨f,List.mem_filter.mpr ⟨old,benign⟩,inPins⟩
      have unmasked := one.1 _ probe
      simp [usable,masked] at unmasked
    · obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp pre
      obtain ⟨hpin,different⟩ := List.mem_filter.mp inPins
      have same := (unique_last one (List.mem_filter.mp ho).1 (List.mem_filter.mp ho).2).2.2 _ hpin probe
      simp [same] at different

def publications (es : List Entry) (last : Entry → Nat) :=
  ((es.filter Entry.borrows).map last).eraseDups

theorem necessary {es last ps} (hit : Hits (needs (expanded es last)) ps) :
    Exact es (publications es last) ∧ publications es last ⊆ ps := by
  have each := (fixed_order ..).mp hit
  have published {p} (mem : p ∈ publications es last) :
      p ∈ ps ∧ usable (expanded es last) p = true := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    exact (each e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2).2
  refine ⟨⟨?_,?_⟩,fun _ h => (published h).1⟩
  · intro p hp
    have clean := (published hp).2
    cases busy : occupied (independent es) p
    · simp [usable,busy]
    · obtain ⟨e,he,pin⟩ := (occupied_iff ..).mp busy
      obtain ⟨member,benign⟩ := List.mem_filter.mp he
      have allBusy := (occupied_iff (independent (expanded es last)) p).mpr
        ⟨e,List.mem_filter.mpr ⟨List.mem_append_left _ member,benign⟩,pin⟩
      simp [usable,allBusy] at clean
  · intro e he b
    refine ⟨last e,(each e he b).1,List.mem_eraseDups.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨he,b⟩)),?_⟩
    intro q pin pub
    apply Classical.byContradiction
    intro different
    exact Bool.noConfusion ((published pub).2.symm.trans (early_masks he b pin different))

/-- Fixed orders admit an exact adaptive observation precisely when some
set meets each borrowing class once and all independent classes zero times. -/
theorem possible (es : List Entry) :
    (∃ last test, Correct (expanded es last) test) ↔ ∃ ps, Exact es ps := by
  constructor
  · rintro ⟨last,test,correct⟩
    exact ⟨_,(necessary (adaptive_required _ test correct)).1⟩
  · rintro ⟨ps,one⟩
    exact ⟨lastRange ps,_,compiled (exact_order one)⟩

def choices (es : List Entry) := (plans es).filter fun ps => decide (Exact es ps)
def minimumSerial (es : List Entry) := (choices es).minOn? List.length

private theorem included {es ps} (one : Exact es ps) :
    ∃ xs ∈ choices es, xs ⊆ ps := by
  obtain ⟨xs,member,sub⟩ := (plans_exact ..).mpr (covers one)
  have smaller : Hits (needs es) xs := (plans_exact ..).mp ⟨xs,member,fun _ h => h⟩
  have exactSmaller : Exact es xs := by
    refine ⟨fun p h => one.1 p (sub h),?_⟩
    intro e he b
    obtain ⟨p,pin,_,inXs⟩ := (hits_iff ..).mp smaller e he b
    obtain ⟨q,_,_,unique⟩ := one.2 e he b
    exact ⟨p,pin,inXs,fun r hr mem => (unique r hr (sub mem)).trans (unique p pin (sub inXs)).symm⟩
  exact ⟨xs,List.mem_filter.mpr ⟨member,decide_eq_true exactSmaller⟩,sub⟩

theorem optimal {es ps} (selected : minimumSerial es = some ps) :
    Exact es ps ∧ ∀ last test, Correct (expanded es last) test →
      ps.length ≤ (test.reads (profile (independent (expanded es last)))).length := by
  have member : ps ∈ choices es := List.minOn?_mem selected
  refine ⟨of_decide_eq_true (List.mem_filter.mp member).2,?_⟩
  intro last test works
  obtain ⟨one,sub⟩ := necessary (adaptive_required _ test works)
  obtain ⟨xs,hx,sub'⟩ := included one
  have cheapest : ps.length ≤ xs.length := by
    rw [← List.minOn_eq_of_minOn?_eq_some selected]
    exact List.apply_minOn_le_of_mem (f := List.length) hx
  have distinct := plan_distinct (List.mem_filter.mp hx).1
  exact Nat.le_trans cheapest (distinct.length_le_of_subset (fun _ h => sub (sub' h)))

theorem impossible {es} (missing : minimumSerial es = none) :
    ¬∃ last test, Correct (expanded es last) test := by
  intro works
  obtain ⟨ps,one⟩ := (possible es).mp works
  obtain ⟨_,mem,_⟩ := included one
  have present : (minimumSerial es).isSome := List.isSome_minOn?_of_mem mem
  simp [missing] at present

/-- Every pair can be covered with two bits. No serial order can stop the
unfinished borrowers from masking a completed one on this triangle. -/
theorem triangle :
    let es : List Entry := [⟨true,[0,1]⟩,⟨true,[1,2]⟩,⟨true,[0,2]⟩]
    (minimum es).map List.length = some 2 ∧ minimumSerial es = none := by decide

theorem different_interfaces :
    let es : List Entry := [⟨true,[0]⟩,⟨true,[1]⟩]
    let fs := es ++ [⟨true,[0,1]⟩]
    describe es = describe fs ∧ minimumSerial es = some [0,1] ∧ minimumSerial fs = none := by decide

theorem extra_probe :
    let es : List Entry := [⟨true,[0]⟩,⟨true,[0,1]⟩,⟨true,[1,2]⟩,⟨true,[1,3]⟩]
    (minimum es).map List.length = some 2 ∧ (minimumSerial es).map List.length = some 3 := by decide

end Koto.Exclusion.Acquisition
