import Proof.RoundCoordination

/-! A shared prize. East, west and north each see the other two players.
    No site can distinguish an empty round from a win by its own player. -/
open Koto.Observation
open Koto.OpenHandler.Discard.Recursive (Domain)

def three : Domain (Fin 3) :=
  ⟨0,fun _ => List.finRange 3,List.mem_finRange,inferInstance⟩

def other (i p : Fin 3) := decide (i ≠ p)

#guard (Round.compile three three false other).isSome
#guard (Round.compile three three true other).isSome == false
#guard (Round.compile three three true (fun i p => i == 0 || other i p)).isSome

-- The compiler first tries a local judge. Otherwise it selects a sender
-- that sees every claim the judge misses.
#guard Round.coordinate three three other == some ⟨0,some 1⟩
#guard Round.coordinate three three (fun i p => i == 0 || other i p) == some ⟨0,none⟩

def playTwo : Bool := Id.run do
  let some r := Round.coordinate three three other | return false
  let tryEvent := r.table.attempt three r other
  let initial := Round.bits other none
  let (packet,empty) := tryEvent initial none
  unless packet == some false && empty.isNone do return false
  let (none,some won) := tryEvent initial (some 0) | return false
  unless (tryEvent won (some 2)).2.isNone do return false
  -- Site 0 missed the win. Site 1 supplies the deciding bit.
  let (some true,some next) := tryEvent won none | return false
  unless (tryEvent next none).2.isNone do return false
  -- This time site 1 missed the win. Site 0 can still close.
  let (none,some again) := tryEvent next (some 1) | return false
  let (some false,some last) := tryEvent again none | return false
  return (three.enumerate ()).all fun i => !last i

#guard playTwo

-- Two disjoint watchers could compare notes at close, too late to
-- prevent a second winner. Conversely every two lines of the Fano
-- plane meet, but two points cannot cover all seven lines.
#guard (Round.coordinate Domain.bool Domain.bool (fun i p => i == p)).isNone

def seven : Domain (Fin 7) :=
  ⟨0,fun _ => List.finRange 7,List.mem_finRange,inferInstance⟩

def line (i p : Fin 7) := [0,1,3].contains ((i.val + 7 - p.val) % 7)

#guard (Round.compile seven seven false line).isSome
#guard (Round.coordinate seven seven line).isNone

-- One administrative step exposes a single visible action. A single
-- site can distinguish acceptance from refusal only if it sees the bit.
def game : Search.Graph Bool Bool :=
  ⟨Domain.bool,Domain.bool,fun x y => !x && y,fun x e y => x && e && !y⟩

def site (visible : Bool) : Search.Architecture Bool (fun _ : Unit => Bool) (fun _ => Unit) :=
  ⟨Domain.unit,fun _ => Domain.bool,fun _ => Domain.unit,
    fun _ e => some (visible && e)⟩

#guard ((site true).synthesize game false 1).isSome
#guard ((site false).synthesize game false 1).isSome == false
#guard ((site true).synthesize game false 0).isSome == false

-- Admit one join (false), then any number of turns (true). Only
-- site 0 observes the events. The first solution starts in its second
-- state and leaves the two uninvolved sites at their first choice.
def joinThenPlay : Search.Graph Bool Bool :=
  ⟨Domain.bool,Domain.bool,fun _ _ => false,fun joined turn next => joined == turn && next⟩

def room : Search.Architecture Bool (fun _ : Fin 3 => Bool) (fun _ => Bool) :=
  ⟨three,fun _ => Domain.bool,fun _ => Domain.bool,
    fun i e => if i == 0 then some e else none⟩

#guard match room.synthesize joinThenPlay false 0 with
  | none => false
  | some (ops,start) =>
    start 0 && !start 1 && !start 2 &&
    ops 0 true false == some false && (ops 0 true true).isNone &&
    (ops 0 false false).isNone && ops 0 false true == some false
