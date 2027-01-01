import Proof.KernelFusion

/-! A ballot is suspended while its receipt is still live. The second
    worker carries a private number and stores the complement of the vote.
    The third worker keeps only the vote. -/
namespace Ballot
open Koto Koto.Kernel Koto.Kernel.Sites

def tag : Layout Bool (Nat × Bool) :=
  ⟨fun b => (0,!b),fun p => !p.2,by intro b; cases b <;> rfl⟩

def buffer : Sequence.Resource := ⟨.buffer,4⟩
def key : Lifetime.Key := ⟨7,2⟩
def loans : Lifetime.Loans := fun _ => [buffer]

def ballot : Term Bool :=
  .bind (.perform .ask (.lit true))
    (.branch id (.var 0) (.action (.release buffer)) (.ret (.lit false)))

def program : Program Bool where
  code _ := .ret (.var 0)
  handler _ := ⟨.ret (.var 0),fun _ => none⟩
  pureValue _ := false
  reply _ b := b

def gate : Gate Bool Unit := ⟨fun _ _ => true,fun _ _ question _ => question⟩
def start : Node Bool Unit := ⟨.active ballot,⟨(),3,1⟩,⟨[buffer],{}⟩⟩
def plain := Layout.same Bool

abbrev Plan := Layout.Schedule Bool Unit Bool Bool

def vote (ticket privateID : Nat) (bit : Bool) (rest : Plan := .done) : Plan :=
  .issue .save (.move plain (.move tag (.issue (.resume ticket () (privateID,bit))
    (.move plain (.issue .tick (.issue .tick rest))))))

def play (n k : Nat) (b : Bool) :=
  ((vote n k b).play program gate plain (plain.launch program start)).map plain.observe

-- The same ticket works with arbitrary private data. Flipping the public
-- answer still changes the result. A stale ticket cannot spend the credit.
example (k : Nat) : play 3 k false = some (.offer (.release buffer),⟨(),4,0⟩) := rfl
example (k : Nat) : play 3 k true = some (.returned false,⟨(),4,0⟩) := rfl
example (k : Nat) : play 2 k false = none := rfl

def order (more : Bool) : List (Input Bool Unit) :=
  [.inr (.admit key),.inl .save,.inr (.result key),.inr (.cqe key more),
   .inl (.resume 3 () true),.inl .tick,.inl .tick,
   .inl (.poll (.release buffer) ⟨⟨0,.ok⟩,true⟩)]

def settleVote (more : Bool) :=
  Independent.run (settle loans) start.host (Independent.reports signal (order more))

def release (k : Nat) : Plan :=
  vote 3 k false (.issue (.poll (.release buffer) ⟨⟨0,.ok⟩,true⟩) .done)

#guard (release 8).moves == 3
#guard (release 8).fuse.moves == 2

-- Link the two private histories. The completion arrives while the
-- ballot is parked. Only the last completion authorizes the release.
example (k : Nat) (more : Bool) :
    (Kernel.execute program gate loans start ((order more).map label)).map
      (Relational.read program id) =
    ((release k).fuse.play program gate plain (plain.launch program start)).bind fun w =>
      (settleVote more).map fun h => ((plain.observe w).1,(plain.observe w).2,h) :=
  plain.exact program gate (release k).fuse (Independent.projections signal (order more)) start

example (k : Nat) :
    ((release k).fuse.play program gate plain (plain.launch program start)).map plain.observe =
      some (.returned true,⟨(),4,0⟩) := rfl

#guard (settleVote true).isNone
#guard (settleVote false).any fun h =>
  h.held.isEmpty && h.ledger.live.isEmpty && h.ledger.issued == [key] &&
    h.ledger.retired == [buffer]

end Ballot
