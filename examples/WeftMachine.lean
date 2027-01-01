import WeftTable

namespace Koto.Weft

/-- The left instructions publish one packet. The right instructions
produce a terminal decision. Only active instructions are installed. -/
abbrev Job (s m : Nat) := Fin m ⊕ Fin s

variable {s m n : Nat} (c : Circuit s m n) (a : Mask m)

def enabled : Job s m → Bool := Sum.elim a (fun _ => true)

def site : Job s m → Fin s := Sum.elim c.src id
def time : Job s m → Nat := Sum.elim c.stamp c.due
def outcome : Job s m → Telltale.Row n := Sum.elim (labels c a) c.answer
def sample (j : Job s m) := c.read (site c j) (time c j)
def needs (j : Job s m) := parents c a (site c j) (time c j)

theorem precedes {j : Job s m} {e : Fin m} (k : e ∈ needs c a j) :
    enabled a (Sum.inl e : Job s m) = true ∧
    c.dst e = site c j ∧ time c (.inl e) + (c.extra e + 1) ≤ time c j :=
  (member c a).mp k

theorem localJob (h : feasible c a) (j : Job s m) (on : enabled a j = true)
    (x y : Fin n) (k : sample c j x = sample c j y)
    (g : ∀ e ∈ needs c a j, labels c a e x = labels c a e y) :
    outcome c a j x = outcome c a j y := by
  have b := (keyEq c a (labels c a) (site c j) (time c j) x y).mpr ⟨k,g⟩
  cases j with
  | inl e => exact localSend c a e on x y (.inl b)
  | inr i => exact (answers c a).mp h i x y b

variable [NeZero n]

def compile (j : Job s m) :=
  emit (needs c a j) (sample c j) (labels c a) (outcome c a j)

/-- The worker receives a local reading, a direct table and predecessor
values. It has no argument for the world or the planner. -/
theorem executes (h : feasible c a) (j : Job s m) (on : enabled a j = true)
    (x : Fin n) (v : Fin m → Fin n) (k : ∀ e ∈ needs c a j, v e = labels c a e x) :
    fetch (compile c a j) (sample c j x) v = (outcome c a j x,1) :=
  direct _ _ _ _ (localJob c a h j on) x v k

theorem installed {P : Type} (choices : Braid.Cover P) (atSite : P → Circuit s m n)
    (allow : P → Mask m → Bool) (fee : P × Mask m → Nat) (place : P)
    (h : plan choices atSite allow fee = some (place,a)) :
    eligible atSite allow (place,a) ∧
    (∀ b, eligible atSite allow b → fee (place,a) ≤ fee b) ∧
    ∀ (j : Job s m), enabled a j = true → ∀ (x : Fin n) (v : Fin m → Fin n),
      (∀ e ∈ needs (atSite place) a j, v e = labels (atSite place) a e x) →
        fetch (compile (atSite place) a j) (sample (atSite place) j x) v =
          (outcome (atSite place) a j x,1) := by
  have k := minimum choices atSite allow fee
  rw [h] at k
  exact ⟨k.1,k.2,executes _ _ k.1.2⟩

end Koto.Weft
