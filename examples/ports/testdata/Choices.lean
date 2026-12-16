import Alternatives

/-! Three one-bit reports. A public rule fixes the third to the parity
    of the first two. Lifting that rule enlarges the population. -/
namespace Choices
open Alternatives Prediction

abbrev Turn := Bool × Bool

def parity (x : Turn) := xor x.1 x.2

def team : List (Board Turn Nat) :=
  [⟨0,Prod.fst⟩,⟨1,Prod.snd⟩,⟨2,parity⟩]

def pairs : List Turn := [(false,false),(false,true),(true,false),(true,true)]

theorem allPairs : ∀ x, x ∈ pairs := by simp only [Prod.forall]; decide

def ack := [0]
def issued := [0,1,2]

theorem alternatives :
    repairs (signals team) ack issued [1] ∧ repairs (signals team) ack issued [2] ∧
    ¬ ∃ b, repairs (signals team) ack issued b ∧
      ∀ c, repairs (signals team) ack issued c → b ⊆ c := by
  have known : ack ⊆ issued := by decide
  rw [least_iff _ allPairs known, worst _ known, worst _ known,
    ← accepts_iff _ allPairs, ← accepts_iff _ allPairs]
  decide +kernel

/-- A change to the population alone can invalidate a cached repair. -/
def free : List (Board (Turn × Bool) Nat) :=
  [⟨0,fun x => x.1.1⟩,⟨1,fun x => x.1.2⟩,⟨2,Prod.snd⟩]

def group (invert : Bool) := pairs.map fun x => (x,xor (parity x) invert)

def triples := group false ++ group true

/-- Both groups separately admit the same batch. When the worker
    cannot tell them apart the same two bits require different answers. -/
theorem crossing :
    accepts (signals free) (group false) [0,2] issued = true ∧
    accepts (signals free) (group true) [0,2] issued = true ∧
    accepts (signals free) triples [0,2] issued = false := by
  decide +kernel

theorem independent : ∀ b, b ⊆ issued → (repairs (signals free) ack issued b ↔
    1 ∈ b ∧ 2 ∈ b) := by
  intro b valid
  have known : ack ⊆ issued := by decide
  have all : ∀ x, x ∈ triples := by simp only [Prod.forall]; decide
  have necessary := forced_iff (signals free) all known
  constructor
  · exact fun ok => ⟨(necessary 1).mp (by decide +kernel) b ok,
      (necessary 2).mp (by decide +kernel) b ok⟩
  · rintro ⟨one,two⟩
    exact (worst _ known).mpr ⟨valid,includes _ (by simp [ack,issued,one,two])⟩

variable {R : Type}

/-- A single intact message works with any prior between ack and issued. -/
def works (msg : Turn → R) := ∀ d, ack ⊆ d → d ⊆ issued →
  Payload.works (views team d) (views team issued) msg

theorem criterion (msg : Turn → R) : works msg ↔
    ∀ x y, x.1 = y.1 → msg x = msg y → x = y := by
  have matchView (d x y) : views team d x = views team d y ↔
      ¬ separates (signals team) d x y := by rw [observed team]; simp
  have eqA : ∀ x y, ¬ separates (signals team) ack x y ↔ x.1 = y.1 := by
    simp only [Alternatives.split,team,ack,List.mem_cons,List.not_mem_nil]
    simp
  have eqI : ∀ x y, ¬ separates (signals team) issued x y ↔ x = y := by
    simp only [Alternatives.split,team,issued,List.mem_cons,List.not_mem_nil]
    simp [Prod.ext_iff,parity]
  rw [works,payload _ (observed team) (by decide : ack ⊆ issued)]
  simp only [Payload.works,matchView,eqA,eqI]

theorem decoders : works Prod.snd ∧ works parity := by
  rw [criterion,criterion]
  simp only [Prod.forall]
  decide

theorem lower {n} (msg : Turn → Fin n) (ok : works msg) : 2 ≤ n := by
  have ne : msg (false,false) ≠ msg (false,true) :=
    fun eq => absurd ((criterion msg).mp ok (false,false) (false,true) rfl eq) (by decide)
  have h := (msg (false,false)).isLt
  have k := (msg (false,true)).isLt
  omega

/-- Even an arbitrary deterministic message that is computable from
    either one-bit answer alone must be constant on a conflicting pair. -/
theorem no_common (msg : Turn → R)
    (direct : ∀ x y, x.2 = y.2 → msg x = msg y)
    (coded : ∀ x y, parity x = parity y → msg x = msg y) : ¬ works msg := by
  intro ok
  have eq := (direct (false,false) (true,false) rfl).trans
    (coded (true,false) (false,true) rfl)
  exact absurd ((criterion msg).mp ok (false,false) (false,true) rfl eq) (by decide)

/-- One owner can reveal the distinction through its move after two
    grants. Another can reveal it through the clock with one grant. -/
def mixed : Causes Bool Nat := fun x y => if x = y then [] else [[0,1],[2]]

open Koto.Port.Cut.Handoff Scoreboard in
def moveLabel (a b x : Bool) :=
  let keys := (if a then [Scoreboard.a] else []) ++ (if b then [Scoreboard.b] else [])
  (label score (xs := turns) List.mem_finRange loans score.base keys (if x then 2 else 0)).val

set_option maxHeartbeats 4000000 in
theorem move_iff : ∀ a b x y, moveLabel a b x ≠ moveLabel a b y ↔ a ∧ b ∧ x ≠ y := by
  decide +kernel

theorem mixed_iff : presents mixed (fun d x =>
    (moveLabel (d.contains 0) (d.contains 1) x,readBit (d.contains 2) x)) := by
  intro d x y
  by_cases eq : x = y
  · simp [eq,Prediction.separates,mixed]
  · have h := move_iff (d.contains 0) (d.contains 1) x y
    have k := bit_iff (d.contains 2) x y
    simp [Prediction.separates,mixed,eq,List.subset_def] at *
    grind

/-- Each column compares all continuations against a requested mask.
    Export the checks for comparison with uncompressed client traces. -/
def grants (m : Nat) := issued.filter m.testBit

def table {X : Type} (w : Causes X Nat) (xs : List X) :=
  (List.range 8).map fun d => (List.range 8).map fun i =>
    (accepts w xs (grants d) (grants i)).toNat

def tables := [table (signals team) pairs, table (signals free) triples,
  table mixed [false,true],table (signals free) (group true)]

end Choices

#print axioms Choices.allPairs
#print axioms Choices.alternatives
#print axioms Choices.crossing
#print axioms Choices.independent
#print axioms Choices.criterion
#print axioms Choices.decoders
#print axioms Choices.lower
#print axioms Choices.no_common
#print axioms Choices.move_iff
#print axioms Choices.mixed_iff
