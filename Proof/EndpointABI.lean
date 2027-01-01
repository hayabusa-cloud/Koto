import Proof.EndpointMemory

/-! A call returns a word and an ordered list of reads. Natural numbers
    denote word bit patterns. In particular the invalid result is all ones.
    The units are array indices for text and byte addresses for Wasm. -/
namespace Koto.EndpointABI
open EndpointRender EndpointTarget

inductive Call where
  | offer
  | next (committed received : Nat)
  deriving Repr

inductive Storage where
  | array
  | wasm

abbrev Result := Nat × List Nat
abbrev Driver := Nat → Call → Option Result
abbrev invalid : Nat := 4294967295

def Storage.header : Storage → List Nat
  | .array => []
  | .wasm => [0]

def Storage.address : Storage → Nat → Nat
  | .array, i => i
  | .wasm, i => 4 + 4*i

def answer (r : Row) (pc : Nat) : Call → Nat
  | .offer => r.offer
  | .next c b => r.next pc (c != 0) (b != 0)

def reads (pc : Nat) : Call → List Nat
  | .offer => [3*pc]
  | .next c b => if c = 0 then [] else [3*pc + if b = 0 then 2 else 1]

def spec (s : Storage) (rows : List Row) (pc : Nat) (q : Call) : Result :=
  match rows[pc]? with
  | none => (invalid,s.header)
  | some r => (answer r pc q,s.header ++ (reads pc q).map s.address)

def Implements (s : Storage) (rows : List Row) (d : Driver) :=
  ∀ pc q, d pc q = some (spec s rows pc q)

theorem Implements.miss {rs : List Row} {pc : Nat} (h : Implements s rs d)
    (absent : rs[pc]? = none) : d pc .offer = some (invalid,s.header) := by
  rw [h,spec,absent]

theorem table_bounds {rs : List Row} (fit : fits rs = true) :
    0 < rs.length ∧ rs.length ≤ 4096 ∧
    ∀ r ∈ rs, r.offer < 2^31 ∧ r.yes < rs.length ∧ r.no < rs.length := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at fit
  exact ⟨fit.1.1,fit.1.2,fun r h => ⟨(fit.2 r h).1.1,(fit.2 r h).1.2,(fit.2 r h).2⟩⟩

theorem read_bound (pc : Nat) (q : Call) {n : Nat} (inRange : pc < n) :
    (reads pc q).length ≤ 1 ∧ ∀ i ∈ reads pc q, i < 3*n := by
  cases q with
  | offer => simp [reads]; omega
  | next c b =>
    by_cases committed : c = 0
    · simp [reads,committed]
    simp [reads,committed]
    split <;> omega

end Koto.EndpointABI
