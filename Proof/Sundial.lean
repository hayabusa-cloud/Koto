import Proof.Core

/-! A stamped report carries the name of a clock and the first slot
in which it was visible. A word records which strict tests were met.
No ordering or uniqueness assumption is made on the report stream. -/
namespace Koto.Sundial
variable {E : Type}

abbrev Report (E : Type) := E × Nat

structure Layout (E : Type) where
  index : E → Nat
  apart : ∀ {i j}, index i = index j → i = j

def Past (h : Nat) (xs : List (Report E)) := ∀ a ∈ xs, a.2 < h

def Hit (limit : E → Nat) (xs : List (Report E)) (i : E) :=
  ∃ k, (i,k) ∈ xs ∧ k < limit i

def Compatible (before after : E → Nat) (h : Nat) (ports : List E) :=
  ∀ i ∈ ports, 0 < min (after i) h → min (before i) h = min (after i) h

namespace Layout
variable (l : Layout E) (cut : E → Nat)

def mask : List E → Nat
  | [] => 0
  | i::is => 2^l.index i ||| mask is

def row (a : Report E) := if a.2 < cut a.1 then 2^l.index a.1 else 0

def bank : List (Report E) → Nat
  | [] => 0
  | a::xs => l.row cut a ||| bank xs

theorem mask_bit (is : List E) (n : Nat) :
    (l.mask is).testBit n = true ↔ ∃ i ∈ is, l.index i = n := by
  induction is with
  | nil => simp [mask]
  | cons i is ih => simp [mask,Nat.testBit_or,Nat.testBit_two_pow,ih]

theorem named (is : List E) (i : E) :
    (l.mask is).testBit (l.index i) = true ↔ i ∈ is := by
  rw [mask_bit]
  exact ⟨fun ⟨_,h,eq⟩ => l.apart eq ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem entry (xs : List (Report E)) (i : E) :
    (l.bank cut xs).testBit (l.index i) = true ↔ Hit cut xs i := by
  induction xs with
  | nil => simp [bank,Hit]
  | cons a xs ih =>
    obtain ⟨j,t⟩ := a
    have eq : l.index j = l.index i ↔ j = i := ⟨l.apart,congrArg _⟩
    rw [bank,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases same : j = i
    · subst j
      by_cases e : t < cut i <;> simp [row,Hit,e] <;> grind
    · by_cases e : t < cut j <;> simp [row,Hit,eq,e,same,Ne.symm same]

theorem split (xs ys : List (Report E)) :
    l.bank cut (xs++ys) = l.bank cut xs ||| l.bank cut ys := by
  induction xs with
  | nil => simp [bank]
  | cons i is ih => simp [bank,ih,Nat.or_assoc]

def grant (ports : List E) (w : Nat) :=
  decide (w &&& l.mask ports = l.mask ports)

theorem accept (ports : List E) (xs : List (Report E)) :
    l.grant ports (l.bank cut xs) = true ↔ ∀ i ∈ ports, Hit cut xs i := by
  rw [grant,decide_eq_true_eq]
  constructor
  · intro eq i hi
    have bit := congrArg (fun w : Nat => w.testBit (l.index i)) eq
    simpa [Nat.testBit_and,(l.named ports i).mpr hi,entry] using bit
  · intro hits
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    cases eq : (l.mask ports).testBit n with
    | false => simp
    | true =>
      obtain ⟨i,hi,rfl⟩ := (l.mask_bit _ _).mp eq
      simp [(l.entry _ _ _).mpr (hits i hi)]

variable (after : E → Nat) (h : Nat) (ports : List E)

/-- The source can store extra slots and the target may change deadlines. -/
def filterMask := l.mask (ports.filter fun i => decide (0 < min (after i) h))

def CanMove :=
  ∃ f : Nat → Nat, ∀ xs, Past h xs →
    f (l.bank cut xs) = l.bank after xs &&& l.mask ports

theorem project (ok : Compatible cut after h ports) (xs : List (Report E)) (old : Past h xs) :
    l.bank cut xs &&& l.filterMask after h ports =
      l.bank after xs &&& l.mask ports := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,filterMask,mask_bit,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hit,i,⟨hi,pos⟩,rfl⟩
    obtain ⟨k,a,lt⟩ := (l.entry _ _ _).mp hit
    have b : k < h := old _ a
    have := ok i hi pos
    exact ⟨(l.entry _ _ _).mpr ⟨k,a,by omega⟩,i,hi,rfl⟩
  · rintro ⟨hit,i,hi,rfl⟩
    obtain ⟨k,a,lt⟩ := (l.entry _ _ _).mp hit
    have b : k < h := old _ a
    have := ok i hi (by omega)
    exact ⟨(l.entry _ _ _).mpr ⟨k,a,by omega⟩,i,⟨hi,by omega⟩,rfl⟩

/-- Arbitrary computation at the handoff cannot recover a threshold
which splits two indistinguishable pasts. -/
theorem movable : l.CanMove cut after h ports ↔ Compatible cut after h ports := by
  constructor
  · rintro ⟨f,correct⟩ i hi pos
    have past (k : Nat) (lt : k < h) : Past h [(i,k)] := by simp [Past,lt]
    have value (k : Nat) (lt : k < h) :
        (f (l.bank cut [(i,k)])).testBit (l.index i) = true ↔ k < after i := by
      rw [correct _ (past k lt),Nat.testBit_and,Bool.and_eq_true,entry,named]
      simp [Hit,hi]
    have empty : (f 0).testBit (l.index i) ≠ true := by
      have := correct [] (by simp [Past])
      simp [bank] at this
      simp [this]
    by_cases less : cut i < min (after i) h
    · have bad := (value (cut i) (by omega)).mpr (by omega)
      simp [bank,row] at bad
      exact (empty bad).elim
    by_cases more : after i < min (cut i) h
    · have eq : l.bank cut [(i,0)] = l.bank cut [(i,after i)] := by
        have a : 0 < cut i := by omega
        have b : after i < cut i := by omega
        simp [bank,row,a,b]
      have atZero := (value 0 (by omega)).mpr (by omega)
      rw [eq] at atZero
      exact (Nat.lt_irrefl _ ((value (after i) (by omega)).mp atZero)).elim
    omega
  · intro compatible
    exact ⟨fun w => w &&& l.filterMask after h ports,l.project cut after h ports compatible⟩

/-- Different fragments of the old generation can be transferred before
or after a fresh target report. -/
theorem in_flight (ok : Compatible cut after h ports) (xs ys zs : List (Report E))
    (left : Past h xs) (right : Past h ys) :
    ((l.bank cut xs &&& l.filterMask after h ports) ||| l.bank after zs |||
       (l.bank cut ys &&& l.filterMask after h ports)) &&& l.mask ports =
        l.bank after (xs++ys++zs) &&& l.mask ports := by
  rw [l.project _ _ _ _ ok xs left,l.project _ _ _ _ ok ys right,split,split]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or,Nat.testBit_and]
  cases (l.mask ports).testBit i <;> simp <;> grind

end Layout

/-! The staging pass binds masks and the row table. The machine runs
one scratch register and the persistent bank, with no deadline list. -/
inductive Event (E : Type)
  | report (a : Report E)
  | merge (packet : Nat)
  | keep (ports : List E)
  | poll (ports : List E)

inductive Op (E : Type)
  | load (a : Report E)
  | absorb
  | join (w : Nat)
  | restrict (m : Nat)
  | test (m : Nat)
  | equal (m : Nat)

structure Result where
  word : Nat
  replies : List Bool

def exec (table : Report E → Nat) (w r : Nat) : List (Op E) → Result
  | [] => ⟨w,[]⟩
  | .load a :: tail => exec table w (table a) tail
  | .absorb :: tail => exec table (w ||| r) r tail
  | .join b :: tail => exec table (w ||| b) r tail
  | .restrict m :: tail => exec table (w &&& m) r tail
  | .test m :: tail => exec table w (w &&& m) tail
  | .equal m :: tail =>
    let out := exec table w r tail
    ⟨out.word,decide (r = m) :: out.replies⟩

namespace Layout
variable (l : Layout E) (cut : E → Nat)

def lower : Event E → List (Op E)
  | .report a => [.load a,.absorb]
  | .merge b => [.join b]
  | .keep is => [.restrict (l.mask is)]
  | .poll is => [.test (l.mask is),.equal (l.mask is)]

def directCost : Event E → Nat
  | .report _ | .poll _ => 2
  | _ => 1

def run (w : Nat) : List (Event E) → Result
  | [] => ⟨w,[]⟩
  | .report a :: tail => run (w ||| l.row cut a) tail
  | .merge b :: tail => run (w ||| b) tail
  | .keep is :: tail => run (w &&& l.mask is) tail
  | .poll is :: tail =>
    let out := run w tail
    ⟨out.word,l.grant is w :: out.replies⟩

theorem compiled (w r : Nat) (es : List (Event E)) :
    exec (l.row cut) w r (es.flatMap l.lower) = l.run cut w es ∧
      (es.flatMap l.lower).length = (es.map directCost).sum := by
  induction es generalizing w r with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have size := (ih 0 0).2
    constructor
    · cases e <;> simp [lower,exec,run,grant,fun a b => (ih a b).1]
    · cases e <;> simp [lower,directCost,size,Nat.add_comm] <;> omega

theorem accumulate (w : Nat) (xs : List (Report E)) (es : List (Event E)) :
    l.run cut w (xs.map Event.report ++ es) = l.run cut (w ||| l.bank cut xs) es := by
  induction xs generalizing w with
  | nil => simp [bank]
  | cons i is ih => simp [run,bank,ih,Nat.or_assoc]

theorem observation (xs : List (Report E)) (ports : List E) (r : Nat) :
    let es := xs.map Event.report ++ [.poll ports]
    let code := es.flatMap l.lower
    let out := exec (l.row cut) 0 r code
    out.word = l.bank cut xs ∧
    (out.replies = [true] ↔ ∀ i ∈ ports, Hit cut xs i) ∧
    code.length = 2 * xs.length + 2 := by
  dsimp only
  rw [(l.compiled _ _ _ _).1,accumulate,(l.compiled cut 0 r _).2]
  have size (ys : List (Report E)) :
      ((ys.map Event.report).map directCost).sum = 2 * ys.length := by
    induction ys with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.sum_cons,ih,directCost,List.length_cons]
      omega
  rw [List.map_append,List.sum_append,size]
  simp [run,accept,directCost]

end Layout
end Koto.Sundial
