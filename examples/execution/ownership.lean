import Proof.OwnedSurface
import Proof.LoanObservation

namespace OwnershipExample
open Koto Koto.LexicalOwnership Koto.OwnershipPlan
open Koto.Sequence (Resource)

def inputs : Schema := [(0,.buffer),(1,.buffer),(2,.fd)]
def swap : Term (.prod (.resource .buffer) (.resource .buffer)) :=
  .bind (.pair (.handle (k:=.buffer) 3) (.handle (k:=.buffer) 4)) (.pair (.get 0) (.get 1)) (.pair (.get 4) (.get 3))

-- A returning endpoint can expose both buffers in the opposite order, retaining its descriptor.
example : compile swap inputs = some ⟨.pair (.token 1) (.token 0),[(2,⟨.fd,2⟩)],[]⟩ := by decide
example : equivalent? inputs swap (.pair (.get 1) (.get 0)) = some true := by decide
example : equivalent? inputs swap (.pair (.get 0) (.get 1)) = some false := by decide

-- The caller observes its descriptor after both buffers have left in the returned pair.
example : leftover [(0,⟨.buffer,12⟩),(1,⟨.buffer,38⟩),(2,⟨.fd,12⟩)]
    (.pair (.token (k:=.buffer) 38) (.token (k:=.buffer) 12)) [] = [(2,⟨.fd,12⟩)] := by decide
example : equivalent? [(0,.buffer),(0,.buffer)] (.unit : Term .unit) .unit = none := by decide

def releaseBoth (first second : Nat) : Term .unit :=
  .bind .unit (.release (.get (k:=.buffer) first)) (.release (.get (k:=.buffer) second))

def moved : Term .unit := .bind (.handle (k:=.buffer) 3) (.get 0) (releaseBoth 1 3)

example : equivalent? inputs moved (releaseBoth 1 0) = some true := by decide
example : equivalent? inputs moved (releaseBoth 0 1) = some false := by decide
example : compile (.bind (.handle (k:=.buffer) 3) (.get 0) .unit) inputs = none := by decide

-- The observer counts commits while one buffer is borrowed. It supplies no action names.
def held : Resource := ⟨.buffer,0⟩
def spare : Resource := ⟨.buffer,1⟩
example : LoanObservation.experiment [held,spare] [spare,held] (some held) 1 = true := by decide
example : LoanObservation.experiment [held,spare] [held,spare] (some held) 1 = false := by decide
example : LoanObservation.experiment [held,spare] [held,spare] none 2 =
    LoanObservation.experiment [held,spare] [spare,held] none 2 := by decide

-- The unselected arm uses the former owner. Erasing the move before checking it would admit this source.
def stale : OwnedSurface.Source :=
  .seq (.move "local" "buffer") (.branch (.literal (.bool true))
    (.seq (.release "local") (.ret (.literal .unit)))
    (.seq (.release "buffer") (.ret (.literal .unit))))

example : OwnedSurface.elaborate [("buffer",.buffer)] stale = none := by decide

end OwnershipExample
