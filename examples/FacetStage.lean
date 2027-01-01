import FacetLayout

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T J : Type} {D : J → Bag T} {n m : Nat}
  {a : Layout J n} {cj : Cover J} {x y : Bag T}

abbrev Cell (n : Nat) := Fin n × Bool

def stepCell (a : Layout J n) (cj : Cover J) (decode : Fin m → J → Bool)
    (q : Fin n) (r : Fin m) : Cell n :=
  let j := joinBits (a.unpack q) (decode r)
  (a.pack j,ready cj j)

def image [NeZero m] (a : Layout J n) (cj : Cover J) (decode : Fin m → J → Bool) :=
  flat (stepCell a cj decode)

/-- A selected page and wire value. No logical history, translation
map, coverage test or source schema survives in the data path. -/
structure Packet (n : Nat) where
  width : Nat
  page : Vector (Cell n) (n*width)
  code : Fin width

def issue [NeZero m] (a : Layout J n) (cj : Cover J)
    (e : Edition T J D m) (r : Fin m) : Packet n :=
  ⟨m,image a cj e.readout,r⟩

def applyPacket (q : Fin n) (p : Packet n) :=
  read p.page (index q p.code)

def depicts (D : J → Bag T) (a : Layout J n) (q : Fin n) (x : Bag T) :=
  meaning (a.unpack q) = status D x

def Sent (D : J → Bag T) (a : Layout J n) (cj : Cover J)
    (p : Packet n) (y : Bag T) :=
  ∃ m, ∃ _ : NeZero m, ∃ e : Edition T J D m, ∃ r, e.carries r y ∧ p = issue a cj e r

theorem lookup [NeZero m] (e : Edition T J D m) (q : Fin n) (r : Fin m) :
    applyPacket q (issue a cj e r) = (stepCell a cj e.readout q r,1) :=
  Braid.one _ q r

theorem receive {p : Packet n} {q : Fin n} (valid : depicts D a q x) (msg : Sent D a cj p y) :
    let z := applyPacket q p
    depicts D a z.1.1 (add x y) ∧ (z.1.2 = true ↔ wins D (add x y)) ∧ z.2 = 1 := by
  obtain ⟨m,nz,e,r,h,rfl⟩ := msg
  rw [lookup]
  have w : meaning (joinBits (a.unpack q) (e.readout r)) = status D (add x y) := by
    rw [joined,valid,e.sound h,report]
  refine ⟨?_,?_,rfl⟩
  · change meaning (a.unpack (a.pack _)) = _
    rw [a.restore,w]
  change ready cj _ = true ↔ _
  rw [ready,every]
  change (∀ j, meaning (joinBits _ _) j) ↔ _
  rw [w]
  exact Iff.rfl

def run : Fin n → List (Packet n) → Fin n × List Bool × Nat
  | q,[] => (q,[],0)
  | q,p::ps =>
    let z := applyPacket q p
    let u := run z.1.1 ps
    (u.1,z.1.2::u.2.1,z.2+u.2.2)

def answers (D : J → Bag T) : Bag T → List (Bag T) → List Prop
  | _,[] => []
  | x,y::ys => wins D (add x y) :: answers D (add x y) ys

inductive SentAll (D : J → Bag T) (a : Layout J n) (cj : Cover J) :
    List (Packet n) → List (Bag T) → Prop where
  | nil : SentAll D a cj [] []
  | more {p ps y ys} : Sent D a cj p y → SentAll D a cj ps ys →
      SentAll D a cj (p::ps) (y::ys)

theorem mixedTrace {ps : List (Packet n)} {ys : List (Bag T)} {q : Fin n}
    (valid : depicts D a q x) (trace : SentAll D a cj ps ys) :
    let z := run q ps
    depicts D a z.1 (ys.foldl add x) ∧
    z.2.1.map (fun b => b = true) = answers D x ys ∧ z.2.2 = ps.length := by
  induction trace generalizing q x with
  | nil => exact ⟨valid,rfl,rfl⟩
  | more h _ ih =>
    obtain ⟨a,b,c⟩ := receive valid h
    obtain ⟨l,v,w⟩ := ih a
    simp only [run,List.foldl_cons,List.map_cons,List.length_cons,answers,propext b,v,c,w]
    exact ⟨l,trivial,Nat.add_comm _ _⟩

end Koto.Facet
