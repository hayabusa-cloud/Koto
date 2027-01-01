import SextantNormal

namespace Koto.Sextant

variable {Q R I M : Type} {q r i m : Nat}

theorem Size.functions (a : Size I i) (b : Size M m) : Size (I → M) (m^i) := by
  classical
  obtain ⟨xs,d,p,rfl⟩ := a
  let f := fun x => (⟨xs.idxOf x,List.idxOf_lt_length_of_mem (p x)⟩ : Fin xs.length)
  have left (x : I) : xs.get (f x) = x := List.getElem_idxOf _
  have right (j : Fin xs.length) : f (xs.get j) = j := by
    apply Fin.ext
    exact d.idxOf_getElem j.val j.isLt
  apply (b.power xs.length).via (fun g x => g (f x))
  · intro x y e
    exact funext fun j => by simpa only [right] using congrFun e (xs.get j)
  intro g
  exact ⟨fun j => g (xs.get j),funext fun x => congrArg g (left x)⟩

/-- Number of distinct Boolean observations up to depth n. -/
def decisions (q r : Nat) : Nat → Nat
  | 0 => 2
  | n+1 => 2 + q * (decisions q r n ^ r - 2)

/-- Capacity of a single joint test of the shared policy. -/
def capacity (q r i n : Nat) := (decisions q r n ^ r) ^ i - 2 ^ i

variable [Nonempty R]

theorem decisionCount (a : Size Q q) (b : Size R r) (n : Nat) :
    Size (Behavior Q R n) (decisions q r n) := by
  induction n with
  | zero => exact zeroSize
  | succ n ih =>
    have s := (b.functions ih).minus (P:=Active) idleSize
    exact (boolSize.plus (a.times s)).via normal canonical exhaustive

theorem deadCount (c : Size I i) (n : Nat) :
    Size {v : Profile I Q R n // ¬ Live v} (2^i) := by
  apply (c.functions (idleSize (Q:=Q) (R:=R) (n:=n))).via
    (fun f => ⟨fun j => (f j).val,fun ⟨j,h⟩ => (f j).property h⟩)
  · intro f g e
    exact funext fun j => Subtype.ext (congrFun (congrArg Subtype.val e) j)
  intro v
  exact ⟨fun j => ⟨v.val j,fun h => v.property ⟨j,h⟩⟩,rfl⟩

theorem liveCount (a : Size Q q) (b : Size R r) (c : Size I i) (n : Nat) :
    Size {v : Profile I Q R n // Live v} (capacity q r i n) :=
  (c.functions (b.functions (decisionCount a b n))).minus (P:=Live) (deadCount c n)

end Koto.Sextant
