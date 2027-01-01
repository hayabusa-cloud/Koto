import FacetPlanner

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {n cap u : Nat} {X T W : Type} {I : Fin u → Type}

def bake (xs : List X) (addr : X → Fin cap) (act : X → V) :=
  Vector.ofFn (fun k => (xs.find? (fun x => addr x == k)).map act)

theorem baked {xs : List X} {addr : X → Fin cap} {act : X → V} {x : X}
    (present : x ∈ xs) (consistent : ∀ y, addr y = addr x → act y = act x) :
    read (bake xs addr act) (addr x) = (some (act x),1) := by
  have lookup (f : Fin cap → Option V) : Braid.read (Vector.ofFn f) (addr x) = (f (addr x),1) := by
    simp [Braid.read,Vector.get,Vector.ofFn]
    rfl
  rw [bake,lookup]
  cases h : xs.find? (fun i => addr i == addr x) with
  | none =>
    have l := List.find?_eq_none.mp h x present
    simp at l
  | some y =>
    have l := List.find?_some h
    rw [Option.map_some,consistent y (beq_iff_eq.mp l)]

abbrev Bus (I : Fin u → Type) (cap : Nat) := Layout (Sigma I) cap

variable {a : Layout T n} {ct : Cover T} {bus : Bus I cap}
  {send : (i : Fin u) → I i → T → Bool}
  {act : (Fin u → T → Bool) → W → V} {view : (Fin u → Bag T) → W → V}

def address (ct : Cover T) (bus : Bus I cap) (send : (i : Fin u) → I i → T → Bool)
    (x : Fin u → T → Bool) :=
  bus.pack fun p => collect ct (send p.1) (x p.1) p.2

theorem equalAddress {x y : Fin u → T → Bool}
    (h : address ct bus send x = address ct bus send y) :
    (fun i => status (groups (send i)) (groups x i)) =
    (fun i => status (groups (send i)) (groups y i)) := by
  unfold address at h
  have eq := congrArg bus.unpack h
  rw [bus.restore,bus.restore] at eq
  funext i
  change status _ (meaning (x i)) = status _ (meaning (y i))
  rw [← collected (ct:=ct),← collected (ct:=ct)]
  exact congrArg meaning (funext fun k => congrFun eq ⟨i,k⟩)

def page (a : Layout T n) (ct : Cover T) (bus : Bus I cap)
    (send : (i : Fin u) → I i → T → Bool) (act : (Fin u → T → Bool) → W → V) (w : W) :=
  bake (assignments (indices n) u).items
    (fun q => address ct bus send (fun i => a.unpack (q i)))
    (fun q => act (fun i => a.unpack (q i)) w)

theorem installed (joint : Joint (fun i => status (groups (send i))) view)
    (spec : ∀ x w, act x w = view (groups x) w) (x : Fin u → T → Bool) (w : W) :
    read (page a ct bus send act w) (address ct bus send x) =
      (some (view (groups x) w),1) := by
  let k := fun i => a.pack (x i)
  let expand := fun q : Fin u → Fin n => fun i => a.unpack (q i)
  have same : expand k = x := funext fun _ => a.restore _
  rw [← same,← spec]
  unfold page
  apply baked (x:=k) ((assignments (indices n) u).full k)
  intro y eq
  obtain ⟨f,h⟩ := joint
  have law (p : Fin u → T → Bool) :
      f (fun i => status (groups (send i)) (groups p i)) = view (groups p) :=
    h (fun i => ⟨groups p i,finiteBag ct _⟩)
  rw [spec,spec,← law,← law,equalAddress eq]

end Koto.Facet
