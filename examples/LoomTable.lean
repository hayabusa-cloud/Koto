import LoomCircuit

namespace Koto.Loom
open Braid

variable {m n b : Nat} {V : Type}

def active (c : Rows m n b) (e : Fin m) :=
  (List.finRange n).any fun x => (List.finRange n).any fun y => c e x != c e y

theorem varies (c : Rows m n b) (e : Fin m) :
    active c e = true ↔ ∃ x y, c e x ≠ c e y := by simp [active]

theorem trim (c : Rows m n b) (l : List (Fin m)) (x y : Fin n) :
    Circuit.same c (l.filter (active c)) x y ↔ Circuit.same c l x y := by
  constructor
  · intro h e m
    exact Classical.byContradiction fun d =>
      d (h e (List.mem_filter.mpr ⟨m,(varies c e).mpr ⟨x,y,d⟩⟩))
  exact fun h e m => h e (List.mem_filter.mp m).1

def size (n b : Nat) : Nat → Nat
  | 0 => n
  | k+1 => size n b k * b

def addr (u : Fin n) (v : Fin m → Fin b) : (l : List (Fin m)) → Fin (size n b l.length)
  | [] => u
  | e :: l => index (addr u v l) (v e)

def offset (b u : Nat) (v : Fin m → Nat) : List (Fin m) → Nat
  | [] => u
  | e :: l => v e + b * offset b u v l

theorem arithmetic (u : Fin n) (v : Fin m → Fin b) (l : List (Fin m)) :
    (addr u v l).val = offset b u.val (fun e => (v e).val) l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [addr,index,offset,ih]

variable [NeZero b]

theorem equal_addr (u w : Fin n) (v z : Fin m → Fin b) (l : List (Fin m)) :
    addr u v l = addr w z l ↔ u = w ∧ ∀ j ∈ l, v j = z j := by
  induction l with
  | nil => simp [addr]; exact Iff.rfl
  | cons j js ih =>
    constructor
    · intro h
      have k := congrArg (@unpack (size n b js.length) b _) h
      rw [addr,addr,unpackIndex,unpackIndex] at k
      obtain ⟨a,y⟩ := Prod.mk.inj k
      obtain ⟨a,z⟩ := ih.mp a
      exact ⟨a,List.forall_mem_cons.mpr ⟨y,z⟩⟩
    rintro ⟨a,k⟩
    rw [addr,addr,(ih.mpr ⟨a,fun i h => k i (.tail _ h)⟩),k j List.mem_cons_self]

structure Image (m n b : Nat) (V : Type) where
  deps : List (Fin m)
  data : Vector V (size n b deps.length)

def fetch (p : Image m n b V) (u : Fin n) (v : Fin m → Fin b) :=
  Braid.read p.data (addr u v p.deps)

variable (l : List (Fin m)) (u : Fin n → Fin n) (c : Rows m n b) (out : Fin n → V) (z : V)

def key (x : Fin n) := addr (u x) (fun e => c e x) (l.filter (active c))

def emit : Image m n b V :=
  ⟨l.filter (active c),Vector.ofFn (Telltale.lookup (key l u c) out z)⟩

theorem fetched {d : Nat} {X : Type} (f : Fin d → X) : (Vector.ofFn f).get = f :=
  Telltale.tab_eq f

theorem direct (ok : ∀ x y, u x = u y → Circuit.same c l x y → out x = out y)
    (x : Fin n) (v : Fin m → Fin b)
    (h : ∀ e ∈ (emit l u c out z).deps, v e = c e x) :
    fetch (emit l u c out z) (u x) v = (out x,1) := by
  have a := (equal_addr (u x) (u x) v (fun e => c e x) (l.filter (active c))).mpr ⟨rfl,h⟩
  have k (i j : Fin n) (w : key l u c i = key l u c j) : out i = out j := by
    obtain ⟨d,g⟩ := (equal_addr _ _ _ _ _).mp w
    exact ok i j d ((trim c l i j).mp g)
  simp only [fetch,emit,Braid.read,fetched,a]
  exact congrArg (fun y => (y,1)) (Telltale.lookup_ok _ _ z k x)

end Koto.Loom
