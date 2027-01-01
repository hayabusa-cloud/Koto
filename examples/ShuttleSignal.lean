import ShuttleStage

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

variable {X : Type}

/-- The code depends on the sender's view only. Public information
(base, old grant, announced demand) is fixed for this comparison. -/
def Separating (M : World S A V) (s : S) (L : Language A) (send : S → X) :=
  ∀ y r, View M s L y → View M s L r → send y = send r → Same M y r

def Installs (M : World S A V) (s : S) (L : Language A) (send : S → X) :=
  ∃ get : S → X → S, Decoder M s L (fun x y => get x (send y))

theorem letters {send : S → X} {f : S → S → S} (dec : Decoder M s L f) (idle : L []) :
    Installs M s L send ↔ Separating M s L send := by
  classical
  constructor
  · rintro ⟨get,h⟩ y r v w e
    have z := h s y v [] idle rfl
    simp only [e] at z
    exact z.trans (h s r w [] idle rfl).symm
  intro h
  let has := fun m => ∃ r, View M s L r ∧ send r = m
  let representative := fun m => if e : has m then Classical.choose e else s
  refine ⟨fun x m => f x (representative m),?_⟩
  intro x y v u l a
  have good : has (send y) := ⟨y,v,rfl⟩
  have p : View M s L (representative (send y)) ∧ send (representative (send y)) = send y := by
    dsimp only [representative]
    rw [dite_eq_left good]
    exact Classical.choose_spec good
  exact ((h _ _ v p.1 p.2.symm).reach u).trans (dec _ _ p.1 _ l a)

/-- The in-flight invariant also supports a compressed delivery. -/
theorem deliverCode {r : S} {send : S → X} {get : S → X → S}
    (h : Flight M s L x y K r t) (cl : Prefixes L)
    (dec : Decoder M s L (fun i j => get i (send j))) :
    Together M y K r (get x (send y)) t :=
  delivery h cl dec

/-- If the receiver independently restores the representative of the
snapshot, recomputing the sender's promise must use that same base.
An exact restoration suffices without any quotient assumption on code. -/
theorem reconstruct {f : S → S → S} {send : S → X} {get : X → S}
    (dec : Decoder M s L f) (exactView : ∀ y, View M s L y → get (send y) = y) :
    Decoder M s L (fun x y => f x (get (send y))) := by
  intro x y p u l e
  change Same M (reach M y u) (f x (get (send y)))
  rw [exactView _ p]
  exact dec _ _ p _ l e

/-- The maximal mixed promise respects products with both replies visible. -/
theorem composed {T B : Type} {P : World T A B} {r : T} :
    reserve (product M P) L N (s,r) w ↔ reserve M L N s w ∧ reserve P L N r w :=
  intersect

end Koto.Shuttle
