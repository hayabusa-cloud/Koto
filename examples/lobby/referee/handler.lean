import Proof.Audit

/-! The referee asks whether each ballot counts. A shallow handler answers
the first question and an enclosing policy answers the second. A final
frame releases the ballot after both peers receive the verdict. -/
namespace Koto.RefereeHandler
open Sequence (Value State Result)
open EffectHandler

abbrev Ballot := Tree Unit (fun _ => Bool)
abbrev Policy := Handler Unit (fun _ => Bool) Value Value Value

def openPolicy (binding : Bool) : OpenHandler.Handler Unit (fun _ => Bool) Value Value Value where
  onReturn := .ret id
  clause _ := some (.resume binding (.ret id))

def policy (binding : Bool) : Policy := (openPolicy binding).tree

def openBallots : OpenHandler.Frames Unit (fun _ => Bool) Unit Value :=
  let verdict : (((Unit × Bool) × Bool) × Bool) × Bool → Value :=
    fun ((((_,left),countLeft),right),countRight) =>
      .bool ((!countLeft || left) && (!countRight || right))
  let send := fun votes => Sequence.Action.send (verdict votes)
  .recv (.ask () (.recv (.ask () (.act send (.act send (.act (fun _ => .close) (.ret verdict)))))))

def ballots : Ballot Value := OpenHandler.erase openBallots ()

abbrev VoteStack := SavedStack.Stack (SavedStack.OpenFrame Unit (fun _ => Bool))

def voteStack (first rest : Bool) : VoteStack Value Value :=
  .push (.delimiter .shallow (openPolicy first))
    (.push (.delimiter .deep (openPolicy rest)) .done)

def referee := handle .deep (policy true) ballots
def handled := SavedStack.plug (voteStack true true) openBallots
def body : Branch.Program := (OpenHandler.extract handled ()).get (by decide)
theorem extracted : OpenHandler.extract handled () = some body := rfl
theorem derived : endpoint referee.code = some body := by
  exact ((SavedStack.extract_iff (voteStack true true) openBallots () body).mp extracted).2

section Peer
open SessionTrace SessionPeer

private def vote := Behavior.input .data (.ret true) (.ret false)

private def tally (countRight : Bool) : Behavior Bool :=
  vote.bind fun left => vote.bind fun right =>
    .ret (left && (!countRight || right))

private def announce (verdict : Bool) : Behavior Value :=
  .output .data verdict (.output .data verdict (.close (.ret (.bool verdict))))

private def votes := (tally true).bind announce

private def dataStep (d : Side) (s : Protocol) := Protocol.node d .data s s
private def verdictProtocol := dataStep .send (dataStep .send .endp)
private def voteProtocol := dataStep .recv (dataStep .recv verdictProtocol)

private def conversation (l r : Bool) : Word :=
  [.input .data l,.input .data r,.output .data (l && r),.output .data (l && r),.close]

/-- The return-sensitive specification extracts the actual referee body. -/
theorem votes_image : endpoint votes.tree = some body := rfl

theorem ballot_cut (l r : Bool) :
    splitAt (some voteProtocol) (some verdictProtocol) (conversation l r) =
      some ([.input .data l,.input .data r],[.output .data (l && r),.output .data (l && r),.close]) := by
  have h : Fits (tally true) (some voteProtocol) (some verdictProtocol) := by repeat constructor
  have path : Path (tally true) [.input .data l,.input .data r] (l && r) := by
    cases l <;> cases r <;> repeat constructor
  exact split_exact h path _

/-- Every pair of ballots has a synthesized closing peer. Running that exact
peer produces both verdict messages and the referee's specified return. -/
theorem votes_peer (l r : Bool) :
    let w := conversation l r
    let built := peer (some voteProtocol) none w
    built.code.isSome = true ∧
      ∀ q, built.code = some q →
        Fits q (opposite (some voteProtocol)) none ∧ interact votes q = some (w,.bool (l && r),()) := by
  dsimp only
  have path : Path votes (conversation l r) (.bool (l && r)) := by
    cases l <;> cases r <;> repeat constructor
  have hp : Fits votes (some voteProtocol) none := by
    repeat constructor
  exact ⟨closed_peer hp path,fun _ h => peer_runs path h⟩

private def extractPeer (l r : Bool) : Option Branch.Program := do
  let q ← (peer (some voteProtocol) none (conversation l r)).code
  endpoint ((q.bind fun _ => .ret Value.unit).tree)

def peerProgram (l r : Bool) := (extractPeer l r).get (by cases l <;> cases r <;> decide)

def peerSource (l r : Bool) : String :=
  s!"session !Bool.!Bool.?Bool.?Bool.end;\nsend {l};\nsend {r};\n" ++
  "recv Bool as first;\nrecv Bool as second;\nclose;\nreturn ();\n"

private def peerSurface (l r : Bool) : Surface.Program :=
  .send (.literal (.bool l)) (.send (.literal (.bool r)) (.receive .bool "first"
    (.receive .bool "second" (.action .close (.pure (.literal .unit))))))

theorem peer_surface (l r : Bool) :
    Surface.specialize (peerSurface l r) [] = some (peerProgram l r) := by
  cases l <;> cases r <;> rfl

end Peer

def input : State := ⟨[],some (.recv .bool (.recv .bool (.send .bool (.send .bool .end))))⟩
def output : Result := ⟨.bool,⟨[],none⟩⟩

theorem before_handling : ballots.pre (fun v s => (⟨v.type,s⟩ : Result) = output) input := by
  intro left countLeft right countRight
  cases left <;> cases countLeft <;> cases right <;> cases countRight <;> rfl

theorem admitted : referee.accepts (fun v s => (⟨v.type,s⟩ : Result) = output) input := by
  rw [referee, immediate_iff _ _ (fun _ => Or.inr ⟨_,_,rfl⟩)]
  change referee.code.pre _ input
  rw [(endpoint_exact _ _).mp derived,endpoint_pre]
  exact Branch.infer_sound (by decide)

def shallow := handle .shallow (policy true) ballots
theorem shallow_offers_again : endpoint shallow.code = none := rfl

private def advisory := SavedStack.plug (voteStack true false) openBallots
private def mixed : Branch.Program := (OpenHandler.extract advisory ()).get (by decide)

/-- The advisory handler and the binding handler have the same residual
after collecting both ballots. Their returned decisions distinguish them
in an application allowed to continue on that residual. -/
theorem policy_at_cut :
    endpoint ((tally false).bind announce).tree = some mixed ∧
    ¬SessionPeer.SameInContinuations (some voteProtocol) (some verdictProtocol) (tally true) (tally false) := by
  refine ⟨rfl,fun same => ?_⟩
  have typed (mode : Bool) : SessionPeer.Fits (tally mode) (some voteProtocol) (some verdictProtocol) := by
    repeat constructor
  have eq := (SessionPeer.normalized_iff (typed true) (typed false)).mp same
  exact (by decide : tally true ≠ tally false) eq

/-- A binding first vote and an advisory second vote change the observable
    verdict for the same two ballots, although the protocol types agree. -/
theorem different_votes :
    Branch.Typed body input output ∧ Branch.Typed mixed input output ∧
    EndpointBehavior.observe body [true,false] = .offered (.send (.bool false)) ∧
    EndpointBehavior.observe mixed [true,false] = .offered (.send (.bool true)) :=
  ⟨Branch.infer_sound (by decide),Branch.infer_sound (by decide),rfl,rfl⟩

private def stopping : Policy := { onReturn := Tree.ret, clause := fun _ => some (.ret (.stop .unit)) }

/-- Returning a verdict at the first question would abandon the other
    table's ballot and the sends back to both peers. -/
theorem rejects_early_verdict :
    let early := {openPolicy true with clause := fun _ => some (.stop (.bool true))}
    OpenHandler.extract (OpenHandler.handle .deep early openBallots) () = none := rfl

/-- Stopping at one question cannot hide a close owed after a later one. -/
theorem owed_close (n : Nat) :
    let start : State := ⟨[],some .end⟩
    let p : Ballot Value := .act .close (.ret .unit)
    let res := handle .deep stopping (repeatOp () (n+1) p)
    endpoint res.code = some (.pure .unit) ∧ ¬res.accepts (fun _ _ => True) start := by
  dsimp only
  have h := repeated_stop stopping (op := ()) (v := Value.unit) rfl n
    (.act .close (.ret .unit)) (fun _ _ => True) ⟨[],some .end⟩
  refine ⟨by rw [h.1]; rfl,fun ok => ?_⟩
  exact (h.2.mp ok).1.1

def ballot : Sequence.Resource := ⟨.buffer,0⟩
def release : VoteStack Value Value := .push (.bind (.act (fun _ => .release ballot) (.ret id))) .done
def role := (voteStack true true).append release
def program : Branch.Program := (OpenHandler.extract (SavedStack.plug role openBallots) ()).get (by decide)

theorem role_image :
    OpenHandler.obligations (SavedStack.plug role openBallots) () ∧
    endpoint ((role.map SavedStack.OpenFrame.lower).interpret
      (V := Ballot) SavedStack.Frame.run ballots) = some program :=
  (SavedStack.extract_iff role openBallots () program).mp rfl

/-- Counting both votes with the two handlers emits the same endpoint as
    one deep policy followed directly by the ballot release. -/
theorem same_as_single_policy :
    (endpoint referee.code).map (fun votes =>
      HandlerCut.bind votes (fun v => .seq (.release ballot) (.pure v))) = some program := rfl

/-- This example uses a direct unshared layout. The ordinary Koto image
    reader independently checks the named source against every address. -/
private def layout : Branch.Program → Nat → Branch.Code
  | .pure v, _ => [.ret v]
  | .seq a p, pc => .action a (pc+1) :: layout p (pc+1)
  | .receive y n, pc =>
    let yes := layout y (pc+1)
    let no := pc+1+yes.length
    .receive (pc+1) no :: (yes ++ layout n no)

def code := layout program 0
def peerCode (l r : Bool) := layout (peerProgram l r) 0

theorem peer_represented (l r : Bool) :
    Branch.Represents (peerCode l r) 0 (peerProgram l r) ∧
    EndpointImage.covers (peerCode l r) (peerProgram l r) = true := by
  refine ⟨Branch.matchCode_sound ?_,?_⟩ <;> cases l <;> cases r <;> decide

theorem represented : Branch.Represents code 0 program := Branch.matchCode_sound (by decide)
theorem covers : EndpointImage.covers code program = true := by decide
theorem checked : Branch.check program {input with owned := [ballot]} = some output := by decide

def source := include_str "role.koto"
private def document (src : String) (graph : Branch.Code) : Lean.Json :=
  .arr #[.str "koto/ir/1",.str src,.arr (graph.map EndpointImage.row).toArray]

def image := document source code

private def writeImage (out src : String) (graph : Branch.Code) : IO UInt32 := do
  IO.FS.writeFile out ((document src graph).compress ++ "\n")
  EndpointImage.replay src.toUTF8 graph [out]

def emit (args : List String) : IO UInt32 := do
  match args with
  | [out] => writeImage out source code
  | ["--peer",left,right,out] =>
    let ballot := fun s => IO.ofExcept ((Lean.Json.parse s).bind Lean.Json.getBool?)
    let l ← ballot left
    let r ← ballot right
    writeImage out (peerSource l r) (peerCode l r)
  | _ => throw <| IO.userError "supply an output .kir path, or --peer LEFT RIGHT output.kir"

#koto_audit before_handling
#koto_audit extracted
#koto_audit admitted
#koto_audit votes_image
#koto_audit ballot_cut
#koto_audit votes_peer
#koto_audit peer_surface
#koto_audit peer_represented
#koto_audit different_votes
#koto_audit policy_at_cut
#koto_audit rejects_early_verdict
#koto_audit owed_close
#koto_audit role_image
#koto_audit same_as_single_policy
#koto_audit represented
#koto_audit covers
#koto_audit checked
end Koto.RefereeHandler

def main := Koto.RefereeHandler.emit
