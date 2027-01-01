import ShuttleSignal

/-! A public forecast arrives at each send. An allocator reacts without
knowledge of later forecasts. All histories reaching the same public
state and horizon share one row of the policy. -/
namespace Koto.Shuttle
open Braid
variable {n : Nat} {F D : Type}

structure Arena (n : Nat) (F D : Type) where
  signals : Cover F
  stay : Fin n → F → D
  routes : Fin n → F → List D
  next : Fin n → F → D → Fin n
  fee : Fin n → F → D → Nat

variable (B : Arena n F D)

def legal (p : Fin n) (f : F) (d : D) := d ∈ B.stay p f :: B.routes p f

def bid (v : Vector Nat n) (p : Fin n) (f : F) (d : D) :=
  B.fee p f d + v.get (B.next p f d)

def pick (v : Vector Nat n) (p : Fin n) (f : F) :=
  choose (bid B v p f) (B.stay p f) (B.routes p f)

def values : Nat → Vector Nat n
  | 0 => Vector.replicate n 0
  | k+1 =>
    let v := values k
    Vector.ofFn fun p => peak (fun f => bid B v p f (pick B v p f)) B.signals.items

def route (k : Nat) := pick B (values B k)

theorem validRoute (k : Nat) (p : Fin n) (f : F) : legal B p f (route B k p f) :=
  (choice (bid B (values B k) p f) (B.stay p f) (B.routes p f)).1

theorem bellman (k : Nat) (p : Fin n) (cap : Nat) :
    (values B (k+1)).get p ≤ cap ↔ ∀ f, bid B (values B k) p f (route B k p f) ≤ cap := by
  rw [values]
  simp only [Vector.get,Vector.ofFn,Array.getElem_ofFn,peakBound]
  exact ⟨fun h f => h f (B.signals.full _),fun h f _ => h f⟩

/-- A history-dependent strategy is free to choose any legal route
after each signal and to continue under the remaining budget. -/
def feasible : Nat → Fin n → Nat → Prop
  | 0,_,_ => True
  | k+1,p,c => ∀ f, ∃ d, legal B p f d ∧ B.fee p f d ≤ c ∧
      feasible k (B.next p f d) (c - B.fee p f d)

theorem optimal (k : Nat) (p : Fin n) (cap : Nat) :
    feasible B k p cap ↔ (values B k).get p ≤ cap := by
  induction k generalizing p cap with
  | zero => simp [feasible,values,Vector.get]
  | succ k ih =>
    rw [feasible,bellman]
    constructor
    · intro h f
      obtain ⟨d,m,a,e⟩ := h f
      have le := (ih _ _).mp e
      apply Nat.le_trans ((choice (bid B (values B k) p f) _ _).2 d m)
      unfold bid
      omega
    intro h f
    have le := h f
    unfold bid at le
    exact ⟨_,validRoute B k p f,by omega,(ih _ _).mpr (by omega)⟩

def paid (p : Fin n) : List F → Nat
  | [] => 0
  | f::fs =>
    let d := route B fs.length p f
    B.fee p f d + paid (B.next p f d) fs

theorem billed (p : Fin n) (fs : List F) :
    paid B p fs ≤ (values B fs.length).get p := by
  induction fs generalizing p with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    rw [paid,List.length_cons]
    exact Nat.le_trans (Nat.add_le_add_left (ih _) _)
      ((bellman B fs.length p _).mp (Nat.le_refl _) f)

end Koto.Shuttle
