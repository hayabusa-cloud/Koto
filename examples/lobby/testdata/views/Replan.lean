import Menus

/-! Arbitrary changes of plan after the initial fifteen reports.
The question is whether a delay is safe, unsafe or still undecided. -/
namespace Koto.Reservations.Replan
open ReportMenus ReportExchange
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive Plan where
  | start (record : Fin 15)
  | take (i : Slot) (host donor : Plan)

/-- Each leaf ranges independently over the rosters with that report. -/
def Possible : Plan → Seats → Prop
  | .start r, x => save x = r
  | .take i l r, x =>
    ∃ h d, Possible l h ∧ Possible r d ∧ mix (single i) d h = x

structure State where
  moving : Slot → Bool
  fixed : Option Bool

def initial (r : Fin 15) : State :=
  ⟨fun i => r.val.testBit (3-i.val), if r = 14 then none else some (r.val.testBit 0)⟩

def step (i : Slot) (h d : State) : State :=
  ⟨fun j => if j = i then d.moving j else h.moving j, h.fixed⟩

def run : Plan → State
  | .start r => initial r
  | .take i l r => step i (run l) (run r)

def fill (s : State) (b : Bool) : Seats
  | none => s.fixed.getD b
  | some i => s.moving i

theorem fill_step (i : Slot) (h d : State) (a b : Bool) :
    mix (single i) (fill d b) (fill h a) = fill (step i h d) a := by
  funext j
  cases j <;> simp [fill,mix,single,step]

private theorem same (x y : Seats) :
    x = y ↔ x none = y none ∧ ∀ i, x (some i) = y (some i) := by
  exact ⟨by rintro rfl; simp,fun h => funext fun j => by cases j <;> simp [h.1,h.2]⟩

private theorem start_iff (r : Fin 15) (x : Seats) :
    save x = r ↔ ∃ b, fill (initial r) b = x := by
  have test : ∀ r : Fin 15, ∀ n : Fin 16, save (sample n) = r ↔
      ∃ b, fill (initial r) b none = sample n none ∧
        ∀ j, fill (initial r) b (some j) = sample n (some j) := by decide
  simpa only [unpack,same] using test r (address x)

/-- Every completion occurs, including after repeated use of a slot. -/
theorem possible_iff (p : Plan) (x : Seats) :
    Possible p x ↔ ∃ b, fill (run p) b = x := by
  induction p generalizing x with
  | start r => exact start_iff r x
  | take i l r hl hr =>
    simp only [Possible,run,hl,hr]
    constructor
    · rintro ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,rfl⟩
      exact ⟨a,(fill_step ..).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,_,⟨a,rfl⟩,⟨false,rfl⟩,fill_step ..⟩

def absent (x : Seats) : Bool :=
  x (some 0) || x (some 1) || x (some 2) || x none

theorem absent_iff (x : Seats) : absent x = true ↔ ¬clear x := by
  rw [all_ready]
  obtain ⟨a,b,c,d,rfl⟩ := enumerate x
  exact (show ∀ a b c d, let x := seats a b c d
    absent x = true ↔ ¬ (x none = false ∧ ∀ i, x (some i) = false) by decide) a b c d

def observe (s : State) : Option Bool :=
  if s.moving 0 || s.moving 1 || s.moving 2 then some true else s.fixed

private theorem both (s : State) (b : Bool) :
    observe s = some b ↔ ∀ a, absent (fill s a) = b := by
  simp only [observe,absent,fill]
  cases e : (s.moving 0 || s.moving 1 || s.moving 2) <;>
    cases s.fixed <;> simp <;> grind

theorem verdict (p : Plan) (b : Bool) :
    observe (run p) = some b ↔ ∀ x, Possible p x → absent x = b := by
  simp only [both,possible_iff]
  exact ⟨by rintro h _ ⟨a,rfl⟩; exact h a,fun h a => h _ ⟨a,rfl⟩⟩

theorem need_iff (p : Plan) : observe (run p) = none ↔
    ∃ x y, Possible p x ∧ Possible p y ∧ clear x ∧ ¬clear y := by
  have no (b : Bool) : observe (run p) ≠ some b ↔ ∃ x, Possible p x ∧ absent x ≠ b := by
    simp [verdict]
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := (no true).mp (by simp [h])
    obtain ⟨y,hy,f⟩ := (no false).mp (by simp [h])
    exact ⟨x,y,hx,hy,Classical.byContradiction (fun nc => e ((absent_iff _).mpr nc)),
      (absent_iff y).mp (by simpa using f)⟩
  · rintro ⟨x,y,hx,hy,a,b⟩
    cases h : observe (run p) with
    | none => rfl
    | some d =>
      have yes := (absent_iff _).mp (((verdict p d).mp h x hx).trans
        (((verdict p d).mp h y hy).symm.trans ((absent_iff _).mpr b)))
      exact (yes a).elim

theorem reply {p : Plan} {x : Seats} (ask : observe (run p) = none)
    (hx : Possible p x) : absent x = x none := by
  obtain ⟨b,rfl⟩ := (possible_iff p x).mp hx
  unfold observe at ask
  unfold absent
  split at ask
  · contradiction
  · rename_i h
    simp [fill,Bool.eq_false_iff.mpr h]

/-- Low three bits describe the moving tables. The high digit is the
fixed table's status, ready, away or unknown. -/
def encode (s : State) : Fin 24 :=
  let a := (s.moving 0).toNat
  let b := (s.moving 1).toNat
  let c := (s.moving 2).toNat
  let d := (s.fixed.map Bool.toNat).getD 2
  ⟨8*d+4*a+2*b+c,by
    have h : ∀ x y z : Bool, ∀ w : Option Bool,
        8*(w.map Bool.toNat).getD 2+4*x.toNat+2*y.toNat+z.toNat < 24 := by
      intro x y z w
      revert x y z
      rcases w with _|(_|_) <;> decide
    exact h _ _ _ _⟩

def decode (r : Fin 24) : State :=
  ⟨fun i => r.val.testBit (2-i.val),
   if r.val < 8 then some false else if r.val < 16 then some true else none⟩

theorem address_ok : ∀ r, encode (decode r) = r := by decide

private theorem eq_of (s t : State) (bits : ∀ i, s.moving i = t.moving i)
    (fixed : s.fixed = t.fixed) : s = t := by
  cases s
  cases t
  simp only [State.mk.injEq]
  exact ⟨funext bits,fixed⟩

private theorem enum (s : State) :
    ∃ a b c d, s = ⟨fun i => if i = 0 then a else if i = 1 then b else c,d⟩ := by
  refine ⟨s.moving 0,s.moving 1,s.moving 2,s.fixed,eq_of _ _ ?_ rfl⟩
  intro i
  rcases (show ∀ i : Slot, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;> rfl

theorem decode_ok (s : State) : decode (encode s) = s := by
  obtain ⟨a,b,c,d,rfl⟩ := enum s
  apply eq_of
  · exact (show ∀ d : Option Bool, ∀ a b c : Bool,
        let t : State := ⟨fun i => if i = 0 then a else if i = 1 then b else c,d⟩
        ∀ i, (decode (encode t)).moving i = t.moving i by
      intro v
      rcases v with _|(_|_) <;> decide) d a b c
  · exact (show ∀ d : Option Bool, ∀ a b c : Bool,
        let t : State := ⟨fun i => if i = 0 then a else if i = 1 then b else c,d⟩
        (decode (encode t)).fixed = t.fixed by
      intro v
      rcases v with _|(_|_) <;> decide) d a b c

def build (r : Fin 24) : Plan :=
  let s := decode r
  let base := Plan.start (if s.fixed = none then 14 else if s.fixed = some true then 1 else 0)
  let source := fun i => Plan.start (if s.moving i then 14 else 0)
  .take 2 (.take 1 (.take 0 base (source 0)) (source 1)) (source 2)

theorem reachable (r : Fin 24) : run (build r) = decode r := by
  apply eq_of
  · exact (show ∀ r i, (run (build r)).moving i = (decode r).moving i by decide) r
  · exact (show ∀ r, (run (build r)).fixed = (decode r).fixed by decide) r

def clearMoving (p : Plan) : Plan :=
  .take 2 (.take 1 (.take 0 p (.start 0)) (.start 0)) (.start 0)

private theorem queryFixed (p : Plan) : observe (run (clearMoving p)) = (run p).fixed := by
  rfl

private theorem querySlot (p : Plan) (i : Slot) :
    observe (run (.take i (.start 0) p)) = some ((run p).moving i) := by
  simp only [run]
  rw [← decode_ok (run p)]
  exact (show ∀ r i, observe (step i (initial 0) (decode r)) =
    some ((decode r).moving i) by decide) _ i

/-- Every exact compositional evaluator separates all 24 histories. -/
theorem minimal {S : Type} (savePlan : Plan → S) (merge : Slot → S → S → S)
    (answer : S → Option Bool)
    (composes : ∀ i p q, savePlan (.take i p q) = merge i (savePlan p) (savePlan q))
    (correct : ∀ p, answer (savePlan p) = observe (run p)) {i j : Fin 24}
    (eq : savePlan (build i) = savePlan (build j)) : i = j := by
  have h : run (build i) = run (build j) := by
    apply eq_of
    · intro k
      apply Option.some.inj
      rw [← querySlot,← querySlot,← correct,← correct,composes,composes,eq]
    · rw [← queryFixed,← queryFixed,← correct,← correct]
      simp only [clearMoving,composes,eq]
  rw [reachable,reachable] at h
  simpa only [address_ok] using congrArg encode h

structure Machine where
  start : Array Nat
  moves : Array (Array (Array Nat))
  observe : Array (Option Bool)
  deriving Lean.ToJson

def machine : Machine where
  start := Array.ofFn fun r => (encode (initial r)).val
  moves := Array.ofFn fun i => Array.ofFn fun x => Array.ofFn fun y =>
    (encode (step i (decode x) (decode y))).val
  observe := Array.ofFn fun r => observe (decode r)

/-- Interpret a plan using only the indices in the exported tables. -/
def Machine.eval (m : Machine) : Plan → Option Nat
  | .start r => m.start[r.val]?
  | .take i host donor => do
    let x ← m.eval host
    let y ← m.eval donor
    let rows ← m.moves[i.val]?
    let row ← rows[x]?
    row[y]?

/-- A failed lookup is distinct from a successful request for the owner's vote. -/
def Machine.read (m : Machine) (p : Plan) : Option (Option Bool) := do
  let r ← m.eval p
  m.observe[r]?

theorem eval_eq (p : Plan) : machine.eval p = some (encode (run p)).val := by
  induction p with
  | start r => simp [Machine.eval,run,machine]
  | take i host donor left right =>
    simp only [Machine.eval,left,right,run]
    simp [machine,Array.getElem?_ofFn,decode_ok]

theorem read_eq (p : Plan) : machine.read p = some (observe (run p)) := by
  simp only [Machine.read,eval_eq]
  simp [machine,Array.getElem?_ofFn,decode_ok]

#koto_audit eval_eq
#koto_audit read_eq
#koto_audit fill_step
#koto_audit possible_iff
#koto_audit absent_iff
#koto_audit verdict
#koto_audit need_iff
#koto_audit reply
#koto_audit address_ok
#koto_audit decode_ok
#koto_audit reachable
#koto_audit minimal

end Koto.Reservations.Replan
