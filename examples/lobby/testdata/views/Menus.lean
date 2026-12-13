import Proof.Audit

/-! A roster for the next round. Three table positions can move.
Before the host announces which one stays put, it saves one record. -/
namespace Koto.Reservations
open ReportMenus ReportExchange
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Slot := Fin 3
abbrev Seats := Room Slot

def permitted (p : List Slot) := ∃ i : Slot, i ∉ p

theorem down : Down permitted := by
  rintro p q sub ⟨i,h⟩
  exact ⟨i,fun e => h (sub e)⟩

def allSlots : List Slot := [0,1,2]

def menu (pin : Slot) := allSlots.erase pin

private theorem mem_menu (i pin : Slot) : i ∈ menu pin ↔ i ≠ pin := by
  exact (show ∀ a b : Slot, a ∈ menu b ↔ a ≠ b by decide) i pin

private theorem singleton : ∀ i : Slot, permitted [i] := by
  unfold permitted
  decide

def sample (n : Fin 16) : Seats
  | none => n.val.testBit 0
  | some i => n.val.testBit (3 - i.val)

def address (x : Seats) : Fin 16 :=
  let a := (x (some 0)).toNat
  let b := (x (some 1)).toNat
  let c := (x (some 2)).toNat
  let d := (x none).toNat
  ⟨8*a+4*b+2*c+d,by
    have h : ∀ w x y z : Bool, 8*w.toNat+4*x.toNat+2*y.toNat+z.toNat < 16 := by decide
    exact h _ _ _ _⟩

def seats (a b c d : Bool) : Seats
  | none => d
  | some k => if k = 0 then a else if k = 1 then b else c

theorem enumerate (x : Seats) : ∃ a b c d, x = seats a b c d := by
  refine ⟨x (some 0),x (some 1),x (some 2),x none,?_⟩
  funext j
  cases j with
  | none => rfl
  | some k =>
    have cases3 : ∀ k : Slot, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases cases3 k with rfl|rfl|rfl <;> rfl

theorem unpack (x : Seats) : sample (address x) = x := by
  obtain ⟨a,b,c,d,rfl⟩ := enumerate x
  funext i
  cases i with
  | none => exact (show ∀ w x y z, sample (address (seats w x y z)) none = z by decide) a b c d
  | some k =>
    exact (show ∀ w x y z i, sample (address (seats w x y z)) (some i) =
      seats w x y z (some i) by decide) a b c d k

/-- Only addresses 14 and 15 coincide. In either case all three
movable tables are absent. An allowed menu leaves at least one absent. -/
def pack (n : Fin 16) : Fin 15 := ⟨min 14 n.val,by omega⟩
def save (x : Seats) := pack (address x)

private def flag (x : Seats) := x none = false ∧ ∃ a, x (some a) = false

private theorem flag_iff (x : Seats) : (archive permitted x).2 ↔ flag x := by
  constructor
  · rintro ⟨p,⟨a,ha⟩,clean⟩
    exact ⟨clean.1,a,clean.2 a ha⟩
  · rintro ⟨fixed,a,ha⟩
    refine ⟨menu a,⟨a,by simp [mem_menu]⟩,fixed,?_⟩
    intro b hb
    have e : b = a := by simpa [mem_menu] using hb
    exact e ▸ ha

theorem saves_iff (x y : Seats) :
    save x = save y ↔ archive permitted x = archive permitted y := by
  have bits : ∀ i j : Fin 16, pack i = pack j ↔
      (∀ a, sample i (some a) = sample j (some a)) ∧ (flag (sample i) ↔ flag (sample j)) := by
    unfold flag
    decide
  have h := bits (address x) (address y)
  rw [unpack,unpack,← flag_iff,← flag_iff] at h
  rw [save,save,h]
  have first (w : Seats) (a : Slot) : (archive permitted w).1 a = (w (some a) = true) :=
    propext (and_iff_right (singleton a))
  constructor
  · rintro ⟨e,b⟩
    exact Prod.ext (funext fun a => by rw [first,first,e]) (propext b)
  · intro eq
    refine ⟨fun a => Bool.eq_iff_iff.mpr ?_,(congrArg Prod.snd eq).to_iff⟩
    rw [← first,← first,eq]

theorem policies (p : List Slot) :
    Supports clear (cuts p) save ↔ permitted p := by
  rw [← realize down p]
  simp only [Supports,saves_iff]

theorem optimal {R : Type} (s : Seats → R) :
    (∀ p, permitted p → Supports clear (cuts p) s) ↔ ∀ x y, s x = s y → save x = save y := by
  rw [ReportMenus.least down]
  simp only [saves_iff]

theorem fifteen : ∀ i : Fin 15, save (sample ⟨i.val,by omega⟩) = i := by decide

theorem horizon_iff (k : Nat) :
    (∀ x y, save x = save y → ∀ t : Test (cuts allSlots) Bool,
      t.depth ≤ k → clear (t.run x) = clear (t.run y)) ↔ k < 3 := by
  rw [cuts,horizon clear single]
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro bad
    have notAll := (policies allSlots).mp (h allSlots (List.Subset.refl _) bad)
    exact (show ¬ permitted allSlots by unfold permitted; decide) notAll
  · intro small p _ le
    apply (policies p).mpr
    match p with
    | [] => exact ⟨0,by simp⟩
    | [a] => exact singleton a
    | [a,b] => exact (show ∀ a b : Slot, ∃ i : Slot, i ∉ [a,b] by decide) a b
    | _::_::_::_ => simp at le; omega

/-- Pick the stationary table and number the two movable ones cyclically. -/
def first (pin : Slot) : Slot := pin + 1
def second (pin : Slot) : Slot := pin + 2

def regroup (pin : Slot) (x y z : Seats) : Seats :=
  mix (single (second pin)) z (mix (single (first pin)) y x)

def ticket (pin : Slot) (x : Seats) : Array Bool :=
  #[x none || x (some pin), x (some (first pin)), x (some (second pin))]

structure Tables where
  records : Array Nat
  plans : Array (Array (Array Bool))

def tables : Tables :=
  ⟨((List.finRange 16).map fun n => (pack n).val).toArray,
   ((List.finRange 3).map fun pin =>
    ((List.finRange 15).map fun r => ticket pin (sample ⟨r.val,by omega⟩)).toArray).toArray⟩

def read (pin : Slot) (x : Seats) : Option (Array Bool) := do
  let r ← tables.records[(address x).val]?
  let plan ← tables.plans[pin.val]?
  plan[r]?

theorem entry (pin : Slot) (x : Seats) : read pin x = some (ticket pin x) := by
  have ok : ∀ i n, read i (sample n) = some (ticket i (sample n)) := by decide
  simpa only [unpack] using ok pin (address x)

def answer (pin : Slot) (x y z : Seats) : Option Bool := do
  let anchor ← (← read pin x)[0]?
  let l ← (← read pin y)[1]?
  let r ← (← read pin z)[2]?
  return anchor || l || r

theorem all_ready (x : Seats) :
    clear x ↔ x none = false ∧ ∀ i, x (some i) = false := by
  exact ⟨fun h => ⟨h none,fun i => h (some i)⟩,fun h i => by cases i <;> simp [h.1,h.2]⟩

theorem direct (pin : Slot) (x y z : Seats) :
    answer pin x y z = some true ↔ ¬clear (regroup pin x y z) := by
  have positions : ∀ i j : Slot, j = i ∨ j = first i ∨ j = second i := by decide
  have neq : ∀ i, i ≠ first i ∧ i ≠ second i ∧ first i ≠ second i := by decide
  obtain ⟨l,r,d⟩ := neq pin
  have eq : clear (regroup pin x y z) ↔ x none = false ∧ x (some pin) = false ∧
      y (some (first pin)) = false ∧ z (some (second pin)) = false := by
    rw [all_ready]
    constructor
    · rintro ⟨h,all⟩
      exact ⟨h,by simpa [regroup,mix,single,l,r] using all pin,
        by simpa [regroup,mix,single,d] using all (first pin),
        by simpa [regroup,mix,single] using all (second pin)⟩
    · rintro ⟨a,b,c,e⟩
      refine ⟨a,fun j => ?_⟩
      rcases positions pin j with rfl|rfl|rfl <;> simp [regroup,mix,single,l,r,d,b,c,e]
  rw [eq]
  simp [answer,entry,ticket]
  <;> grind

/-- Equal records, opposite answers on the third exchange. -/
def replaceThree : Test (cuts allSlots) Bool :=
  isolate none (sample 0) (cuts allSlots) (List.Subset.refl _)

theorem obstruction :
    save (sample 14) = save (sample 15) ∧ replaceThree.depth = 3 ∧
    clear (replaceThree.run (sample 14)) ∧ ¬clear (replaceThree.run (sample 15)) := by
  rw [all_ready,all_ready]
  decide

#koto_audit policies
#koto_audit optimal
#koto_audit fifteen
#koto_audit horizon_iff
#koto_audit entry
#koto_audit direct
#koto_audit obstruction

end Koto.Reservations
