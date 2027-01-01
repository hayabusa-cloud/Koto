import WeftPlanner
import BraidTable

namespace Koto.Weft
open Braid

variable {m n : Nat}

def width (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => width n k * n

/-- A local symbol followed by exactly the incoming message symbols.
The first listed dependency occupies the least significant digit. -/
def address (u : Fin n) (v : Fin m → Fin n) :
    (ps : List (Fin m)) → Fin (width n ps.length)
  | [] => u
  | j::js => index (address u v js) (v j)

variable [NeZero n]

theorem addressEq (u w : Fin n) (v z : Fin m → Fin n) (ps : List (Fin m)) :
    address u v ps = address w z ps ↔ u = w ∧ ∀ j ∈ ps, v j = z j := by
  induction ps with
  | nil => simp [address]; exact Iff.rfl
  | cons j js ih =>
    constructor
    · intro h
      have k := congrArg (@unpack (width n js.length) n _) h
      rw [address,address,unpackIndex,unpackIndex] at k
      obtain ⟨a,b⟩ := Prod.mk.inj k
      obtain ⟨a,c⟩ := ih.mp a
      exact ⟨a,fun i h => (List.mem_cons.mp h).elim (by rintro rfl; exact b) (c i)⟩
    rintro ⟨a,b⟩
    rw [address,address,(ih.mpr ⟨a,fun i h => b i (List.mem_cons_of_mem _ h)⟩),
      b j (List.mem_cons_self)]

structure Image (m n : Nat) where
  deps : List (Fin m)
  data : Vector (Fin n) (width n deps.length)

def fetch (p : Image m n) (u : Fin n) (v : Fin m → Fin n) :=
  Braid.read p.data (address u v p.deps)

variable (ps : List (Fin m)) (sensor : Telltale.Row n) (r : Signals m n) (out : Telltale.Row n)

def point (x : Fin n) := address (sensor x) (fun e => r e x) ps

def emit : Image m n :=
  ⟨ps,Vector.ofFn (Telltale.lookup (point ps sensor r) out 0)⟩

/-- Observable output and vector-read count coincide with direct indexing.
The index computation itself has one multiply-add per dependency. -/
theorem direct (h : ∀ x y, sensor x = sensor y → (∀ j ∈ ps, r j x = r j y) → out x = out y)
    (x : Fin n) (v : Fin m → Fin n) (k : ∀ j ∈ ps, v j = r j x) :
    fetch (emit ps sensor r out) (sensor x) v = (out x,1) := by
  have eq := (addressEq (sensor x) (sensor x) v (fun j => r j x) ps).mpr ⟨rfl,k⟩
  have u (i j : Fin n) (e : point ps sensor r i = point ps sensor r j) : out i = out j := by
    obtain ⟨a,b⟩ := (addressEq _ _ _ _ ps).mp e
    exact h i j a b
  simp only [fetch,emit,Braid.read,fetched,eq]
  exact congrArg (fun i => (i,1)) (Telltale.lookup_ok _ _ 0 u x)

def offset (base u : Nat) (v : Fin m → Nat) : List (Fin m) → Nat
  | [] => u
  | j::js => v j + base * offset base u v js

omit [NeZero n] in
theorem arithmetic (u : Fin n) (v : Fin m → Fin n) :
    (address u v ps).val = offset n u.val (fun j => (v j).val) ps := by
  induction ps with
  | nil => rfl
  | cons j js ih => simp only [address,index,offset,ih]

end Koto.Weft
