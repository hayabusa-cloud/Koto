import PennonSharp
import PennonFair

namespace Koto.Pennon
open Skiff Braid
variable {E P K W : Type} {m h k : Nat}

/-- The public observer has no access to either concrete state. -/
def Same (a : Plant E P) (b : Plant K P) :=
  ∀ (X : Type) (c : Plant X P) i, Can a c i ↔ Can b c i

theorem same {a : Plant E P} {b : Plant K P} : Same a b ↔ a.Public = b.Public := by
  constructor
  · intro q
    have f : a.Refines b := full.mp fun X c i => (q X c i).mp
    have g : b.Refines a := full.mp fun X c i => (q X c i).mpr
    exact funext fun u => propext ⟨f u,g u⟩
  intro e X c i
  exact ⟨(full (a := a) (b := b)).mpr (fun s => (congrFun e s).mp) X c i,
    (full (a := b) (b := a)).mpr (fun s => (congrFun e s).mpr) X c i⟩

theorem widen {f : Family P} {n : Nat} (r : Width f (Fin n)) (l : n ≤ k) :
    Width f (Fin k) := by
  intro i u b
  obtain ⟨v,t⟩ := r i u b
  refine ⟨fun w => if h : w.val < n then v ⟨w.val,h⟩ else none,?_⟩
  intro s g z
  obtain ⟨w,j,y,p,q⟩ := t s g z
  exact ⟨⟨w.val,Nat.lt_of_lt_of_le w.isLt l⟩,j,by simp [y],p,q⟩

/-- No bound on the size of the new key space. A hidden worker has no
public name. Distinct workers cannot share a public name. -/
def Budget (m h k : Nat) :=
  ∀ (E P K : Type) (d : Law E K (Fin (m+1))) (names : E → Option P),
    Owners names → ∀ hs : List E, hs.length ≤ h → (∀ i, names i = none → i ∈ hs) →
      ∃ fresh : Law P (Mark P) (Fin k), Same (direct fresh) (expose d names)

theorem trade : Budget m h k ↔ m+1 + m*h ≤ k := by
  constructor
  · intro all
    obtain ⟨o,s,c,_,t⟩ := Tree.sharp m h
    obtain ⟨z,d⟩ := all _ _ _ (Tree.d m h) Tree.name o (Tree.silent m h) (by omega) c
    apply (t k).mp
    change Width (expose (Tree.d m h) Tree.name).Public _
    rw [← same.mp d]
    exact lower z
  intro l E P K d names o hs b t
  have w := price o hs t (lower d)
  rw [← project_eq] at w
  have z := widen w (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left m b) _) l)
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  exact ⟨_,same.mpr (compile z)⟩

theorem deployed [DecidableEq E] (ce : Cover E) (ck : Cover K) (cw : Cover W)
    (d : Matrix E K W) {u seen} (run : Execution (direct (meaning d)) u seen)
    (delivery : Persistent u seen) (serve : Service (direct (meaning d)) u seen)
    (i : E) : i ∈ solve ce ck cw d ↔ ∃ n, u n i := by
  rw [fair run delivery serve i]
  obtain ⟨s,g⟩ := largest ce ck cw d
  exact ⟨fun t => ⟨_,s,t⟩,fun ⟨_,h,t⟩ => g _ h i t⟩

end Koto.Pennon
