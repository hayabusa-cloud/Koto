import ShuttleRoute

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

/-- A controller which cannot distinguish which old history occurred
may promise precisely the intersection of the local continuations. -/
def promise (M : World S A V) (L K : Language A) (y : S) : Language A :=
  fun z => ∀ u, L u → Local M K (reach M y u) z

theorem promiseClosed : Prefixes (promise M L K y) := fun _ _ h u l =>
  (localAppend.mp (h u l)).1

theorem privateFuture (cl : Prefixes L) (ck : Prefixes K) (ok : Compatible M y L K)
    (l : L u) : Local M K y (u ++ z) ↔ Local M K (reach M y u) z := by
  rw [localAppend]
  exact ⟨fun h => h.2,fun h => ⟨(greatest ck cl).mp ok.flip u l,h⟩⟩

/-- The two unknowns are future demand and the sender's new grant.
The old grant stays fixed even when both unknowns are enlarged. -/
theorem trade (cl : Prefixes L) (cn : Prefixes N) (idle : N [])
    (ck : Prefixes K) (ok : Compatible M y L K) :
    Below K (reserve M L N y) ↔ Below N (promise M L K y) := by
  constructor
  · intro le z n u l
    have h := (greatest (blockClosed cl cn) ck).mpr le
    exact inevitable cn (((residualLaw cl cn idle ck).mp h).2 u l).flip n
  intro h
  apply (greatest (blockClosed cl cn) ck).mp
  apply (residualLaw cl cn idle ck).mpr
  refine ⟨ok,fun u l => ?_⟩
  exact ((greatest ck cn).mpr (fun z n => h z n u l)).flip

theorem keepsOld (cl : Prefixes L) (cn : Prefixes N) (idle : N []) :
    Compatible M y L (reserve M L N y) :=
  ((residualLaw cl cn idle (closedDual _ _ _)).mp (tight cl cn)).1

theorem enlargeDemand (cl : Prefixes L) (cn : Prefixes N) (idle : N []) :
    Below N (promise M L (reserve M L N y) y) :=
  (trade cl cn idle (closedDual _ _ _) (keepsOld cl cn idle)).mp (fun _ h => h)

theorem amend (cl : Prefixes L) (cn : Prefixes N) (idle : N []) :
    reserve M L (promise M L (reserve M L N y) y) y = reserve M L N y := by
  funext v
  apply propext
  constructor
  · apply antitone _ v
    rintro _ ⟨u,z,l,n,rfl⟩
    exact ⟨_,_,l,enlargeDemand cl cn idle _ n,rfl⟩
  exact (trade cl promiseClosed (fun _ _ => trivial) (closedDual _ _ _)
    (keepsOld cl cn idle)).mpr (fun _ h => h) v

theorem amendLive (cl : Prefixes L) (cn : Prefixes N) (idle : N [])
    (p : reserve M L N y v) :
    reserve M L (promise M L (reserve M L N y) y) (reach M y v) w ↔
      reserve M L N (reach M y v) w := by
  have e := amend (M:=M) (y:=y) cl cn idle
  have a : reserve M L (promise M L (reserve M L N y) y) y v := by rwa [e]
  exact (continuation a (Same.refl _ _)).symm.trans
    ((iff_of_eq (congrFun e _)).trans (continuation p (Same.refl _ _)))

end Koto.Shuttle
