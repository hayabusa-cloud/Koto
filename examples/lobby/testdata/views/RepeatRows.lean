import LiveOrder
import SignalCut

/-! Repeated live changes. Vertices can be distinct installations
of the same observer. At every boundary the owner may request any
finite path of installations, including a path with no new vote. -/
namespace Koto.Regions.SixTables.Repeat
open Producers Participation Participation.Order Participation.Switch
open SignalCut
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive Mode where
  | bit | four | residue
  deriving DecidableEq

open Mode

abbrev State : Mode → Type
  | .bit => Bool
  | .four => Fin 4
  | .residue => Fin 3

instance (m : Mode) : DecidableEq (State m) := by
  cases m <;> simp only [State] <;> infer_instance

abbrev Q (m : Mode) := State m ⊕ Bool

def machine (m : Mode) : Observer (State m) (Event Nat) :=
  match m with
  | .bit => small
  | .four => counter.on encode
  | .residue => tall

def order : Mode → OrderOfPlay
  | .bit => .planned
  | _ => .shifted

def rest (m : Mode) (k : Cut) : List (Slot Nat) :=
  if m = .bit then early.drop (past k).length else future k

theorem common (m : Mode) (k : Cut) : SixTables.plan (order m) = past k ++ rest m k := by
  cases m <;> cases k <;> rfl

def number (m : Mode) : State m → Nat :=
  match m with
  | .bit => Bool.toNat
  | .four => Fin.val
  | .residue => Fin.val

def rows (m : Mode) : List (Q m) :=
  let waiting : List (State m) := match m with
    | .bit => [false,true]
    | .four => List.finRange 4
    | .residue => List.finRange 3
  waiting.map Sum.inl ++ [.inr false,.inr true]

theorem covers (m : Mode) (q : Q m) : q ∈ rows m := by
  rcases q with q|b
  · cases m <;> revert q <;> simp only [State] <;> decide
  · cases m <;> cases b <;> decide

/-- The only flexible case is the four-state observer after two
positive votes. A state of zero is then useful for taking over from
the old bit without a signal. State two keeps the positions apart. -/
def holds (m : Mode) (flex : Bool) (k : Cut) (eligible : Bool) : Q m → Bool
  | .inr b => !eligible && !b
  | .inl q =>
    let n := number m q
    match k with
    | .start => eligible && n == 0
    | .afterFive => n == eligible.toNat
    | .afterOne =>
      match m with
      | .bit => eligible && n == 0
      | .four => eligible && (n == 2 || (flex && n == 0))
      | .residue => n == (if eligible then 2 else 1)

def points := [Cut.start,.afterFive,.afterOne]
def bits := [false,true]

private theorem everyCut (k : Cut) : k ∈ points := by cases k <;> decide
private theorem everyBit (b : Bool) : b ∈ bits := by cases b <;> decide

/-- The suffix contract remains the actual participation game,
including any vote that can still be omitted. -/
theorem finish (m : Mode) (f : Bool) (k : Cut) (b : Bool) (q : Q m)
    (ok : holds m f k b q = true) {w d} (h : Play (rest m k) w d) :
    (machine m).run q w = .inr (b && d) := by
  have all : (rows m).all (fun r => !(holds m f k b r) ||
      Compile.test (machine m) (fun t a => match t with
        | .inr v => v == a | _ => false) (rest m k) r b) = true := by
    cases m <;> cases k <;> cases f <;> cases b <;> decide
  have check := List.all_eq_true.mp all q (covers m q)
  simp only [ok,Bool.not_true,Bool.false_or] at check
  have result := (Compile.tested ..).mp check h
  cases e : (machine m).run q w <;> simp [e] at result
  exact congrArg _ result

def eligible (k : Cut) (x : Roster) := consent (past k) (Guests.of x) x

def advance (m : Mode) (q : Q m) (s : Slot Nat) (x : Roster) :=
  (machine m).run q (events [s] (Guests.of x) x)

theorem first (m : Mode) (f : Bool) (x : Roster) (q : Q m)
    (h : holds m f .start (eligible .start x) q = true) :
    holds m f .afterFive (eligible .afterFive x) (advance m q (5,.optional) x) = true := by
  have step : (rows m).all (fun r => !(holds m f .start true r) ||
      (holds m f .afterFive false r && bits.all fun b =>
        holds m f .afterFive b ((machine m).run r [((5,.optional),b)]))) = true := by
    cases m <;> cases f <;> decide
  change holds m f .start true q = true at h
  have ok := List.all_eq_true.mp step q (covers m q)
  simp only [h,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at ok
  by_cases present : 5 ∈ tables (Guests.of x)
  · simpa [eligible,consent,advance,past,events,present,sample] using
      ok.2 (vote 5 (x 5)) (everyBit _)
  · simpa [eligible,consent,advance,past,events,present,Observer.run] using ok.1

theorem second (m : Mode) (f : Bool) (x : Roster) (q : Q m)
    (h : holds m f .afterFive (eligible .afterFive x) q = true) :
    holds m f .afterOne (eligible .afterOne x) (advance m q (required 1) x) = true := by
  have step : (rows m).all (fun r => bits.all fun b => !(holds m f .afterFive b r) ||
      bits.all fun v => holds m f .afterOne (b && v)
        ((machine m).run r [(required 1,v)])) = true := by
    cases m <;> cases f <;> decide
  simp only [List.all_eq_true] at step
  have ok := step q (covers m q) _ (everyBit (eligible .afterFive x))
  simp only [h,Bool.not_true,Bool.false_or,List.all_eq_true] at ok
  have present : 1 ∈ tables (Guests.of x) := by cases Guests.of x <;> decide
  simpa [eligible,consent,advance,past,events,present,sample,required] using
    ok (vote 1 (x 1)) (everyBit _)

theorem answer (m : Mode) (f : Bool) (k : Cut) (x : Roster) (q : Q m)
    (h : holds m f k (eligible k x) q = true) :
    (machine m).run q (events (rest m k) (Guests.of x) x) = .inr (win x) := by
  let g := Guests.of x
  obtain ⟨_,suffix,eq⟩ := split_order (order m) (common m k) g x
  rw [← result x,← eq]
  exact finish m f k _ q h suffix

#koto_audit answer

def pin : Mode → Option Bool
  | .bit => some true
  | .four => none
  | .residue => some false

def forced (a b : Mode) := a == .residue && b != .residue

def signalOn (a : Mode) (f : Bool) (b : Mode) (g : Bool) :=
  forced a b || ((pin a).getD f && !(pin b).getD g)

/-- A forward crossing needs the initial state. On leaving the
modular observer the ambiguous state is the residue one. -/
def key (a : Mode) : Q a :=
  match a with
  | .bit => .inl false
  | .four => .inl 0
  | .residue => .inl 1

/-- Require every other cell to serve all cuts together. -/
def label (a : Mode) (f : Bool) (b : Mode) (g : Bool) (k : Cut) (q : Q a) :=
  signalOn a f b g && q == key a && k == .afterOne

def accepts (a : Mode) (f : Bool) (b : Mode) (g tag : Bool) (q : Q a) (r : Q b) :=
  (match q with | .inr d => r == .inr d | .inl _ => true) &&
  points.all fun k => label a f b g k q != tag || bits.all fun live =>
    !holds a f k live q || holds b g k live r

def choose (a : Mode) (f : Bool) (b : Mode) (g tag : Bool) (q : Q a) :=
  (rows b).find? (accepts a f b g tag q)

def move (a : Mode) (f : Bool) (b : Mode) (g tag : Bool) (q : Q a) : Q b :=
  (choose a f b g tag q).getD (.inr false)

theorem total (a : Mode) (f : Bool) (b : Mode) (g tag : Bool) (q : Q a) :
    choose a f b g tag q = some (move a f b g tag q) := by
  have h : (rows a).all (fun i => (choose a f b g tag i).isSome) = true := by
    cases a <;> cases b <;> cases f <;> cases g <;> cases tag <;> decide
  have valid := List.all_eq_true.mp h q (covers _ _)
  unfold move
  cases eq : choose a f b g tag q
  · simp [eq] at valid
  · rfl

theorem terminal (a : Mode) (f : Bool) (b : Mode) (g tag d : Bool) :
    move a f b g tag (.inr d) = .inr d := by
  have h := List.find?_some (total a f b g tag (.inr d))
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem closed (a : Mode) (f : Bool) (b : Mode) (g : Bool) (k : Cut)
    (live : Bool) (q : Q a) (h : holds a f k live q = true) :
    holds b g k live (move a f b g (label a f b g k q) q) = true := by
  have ok := List.find?_some (total a f b g (label a f b g k q) q)
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k (everyCut k)
  simp only [bne_self_eq_false,Bool.false_or] at all
  simpa [h] using List.all_eq_true.mp all live (everyBit live)

#koto_audit total
#koto_audit terminal
#koto_audit closed

end Koto.Regions.SixTables.Repeat
