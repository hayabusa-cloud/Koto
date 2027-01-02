import Proof.FiniteTheory
import Proof.SessionPeer

/-! Relate a successful peer exchange to both owners' concrete poll histories.
    The shared word forgets release events. Each local history keeps them. -/
namespace Koto.Branch.Pair

open Sequence (Value Session State Action Result)
open SessionTrace (Behavior Word Path Joint dualWord)
open SessionPeer (Protocol Fits opposite)
open EndpointBehavior (Fresh free_commit)
open BranchExecution (Event)

def bit : Value → Bool
  | .unit => false
  | .bool b => b

def shape : Session → Protocol
  | .end => .endp
  | .send _ s => .node .send .data (shape s) (shape s)
  | .recv _ s => .node .recv .data (shape s) (shape s)

theorem dual (s : Option Session) :
    (s.map Session.dual).map shape = opposite (s.map shape) := by
  have aux (t : Session) : shape t.dual = (shape t).dual := by
    induction t <;> simp_all [shape, Session.dual, Protocol.dual, SessionPeer.Side.dual]
  cases s <;> simp [opposite, aux]

def wire : Program → Behavior Value
  | .pure v => .ret v
  | .seq (.release _) p => wire p
  | .seq (.send v) p => .output .data (bit v) (wire p)
  | .seq (.recv _) p => .input .data (wire p) (wire p)
  | .seq .close p => .close (wire p)
  | .receive y n => .input .data (wire y) (wire n)

theorem fits (t : Typed p s out) :
    Fits (wire p) (s.session.map shape) (out.state.session.map shape) := by
  induction t with
  | pure => exact .ret
  | seq valid _ ih =>
    cases valid with
    | release => exact ih
    | recv => exact .recv ih ih
    | close => exact .close ih
    | @send v =>
      simp only [wire, Option.map, shape]
      cases bit v
      · exact .sendNo ih
      · exact .sendYes ih
  | receive valid _ _ y n => cases valid; exact .recv y n

def project : Event → Word
  | .host _ => []
  | .poll a r =>
    if r.observation.control = .ok then
      match a with
      | .send v => [.output .data (bit v)]
      | .recv _ => [.input .data r.value]
      | .close => [.close]
      | .release _ => []
    else []

def Plays (loans : Lifetime.Loans) (p : Program) (s : State) (l : Lifetime.State)
    (out : Result) (w : Word) (v : Value) : Prop :=
  v.type = out.type ∧ ∃ es final,
    BranchExecution.Run loans ⟨⟨p,s⟩,l⟩ es ⟨⟨.pure v,out.state⟩,final⟩ ∧ es.flatMap project = w ∧
    final.live = [] ∧ Fresh out.state final

private theorem prepend (step : BranchExecution.Step loans ⟨⟨p,s⟩,l⟩ e ⟨⟨q,s'⟩,l'⟩)
    (rest : Plays loans q s' l' out w v) :
    Plays loans p s l out (project e ++ w) v := by
  obtain ⟨h,es,f,run,rfl,empty,fresh⟩ := rest
  exact ⟨h,e :: es,f,.cons step run,List.flatMap_cons,empty,fresh⟩

theorem realize (loans : Lifetime.Loans) (t : Typed p s out) (path : Path (wire p) w v)
    (wf : s.WF) (idle : Lifetime.State.live l = []) (fresh : Fresh s l) :
    Plays loans p s l out w v := by
  induction t generalizing w v l with
  | pure =>
    cases path
    exact ⟨rfl,[],_,.nil,rfl,idle,fresh⟩
  | @seq a s mid p out valid _ ih =>
    obtain ⟨f,flow,empty,unused⟩ := free_commit valid wf idle fresh loans
    have extend {bs} (b : Bool) (tail : Path (wire p) bs v) :=
      prepend (BranchExecution.Step.commit (progress := 0) (value := b) valid flow)
        (ih tail (valid.preserves_wf wf) empty unused)
    cases a with
    | release => exact extend false path
    | send => cases path with | output tail => exact extend false tail
    | close => cases path with | close tail => exact extend false tail
    | recv =>
      cases path with
      | yes tail => exact extend true tail
      | no tail => exact extend false tail
  | @receive s mid y out n valid _ _ iy ino =>
    cases valid
    cases path with
    | yes tail =>
      exact prepend (.receive (progress := 0) (value := true) (yes := y) (no := n) .recv)
        (iy tail wf idle fresh)
    | no tail =>
      exact prepend (.receive (progress := 0) (value := false) (yes := y) (no := n) .recv)
        (ino tail wf idle fresh)


private theorem shrinks (run : BranchExecution.Run loans c es d) :
    d.source.state.owned.Sublist c.source.state.owned := by
  induction run with
  | nil => exact .refl _
  | cons step _ ih =>
    apply ih.trans
    cases step with
    | host | wait | waitReceive => exact .refl _
    | receive valid => cases valid; exact .refl _
    | commit valid =>
      cases valid with
      | release => exact List.erase_sublist
      | send | recv | close => exact .refl _

def Apart (s t : State) := ∀ r ∈ s.owned, r ∉ t.owned

/-- Even prefixes of different lengths preserve separation. -/
theorem prefixes (left : BranchExecution.Run loans c es d)
    (right : BranchExecution.Run loans' c' es' d')
    (split : Apart c.source.state c'.source.state) : Apart d.source.state d'.source.state :=
  fun r u v => split r ((shrinks left).subset u) ((shrinks right).subset v)

/-- The common word can stop at a live cut. Duality is checked on the
    original session types before interpreting unit as a dummy bit. -/
theorem exchange (left : check p s = some x) (right : check q t = some y)
    (start : t.session = s.session.map Session.dual)
    (finish : y.state.session = x.state.session.map Session.dual) (split : Apart s t)
    (loans loans' : Lifetime.Loans) (l l' : Lifetime.State)
    (idle : l.live = []) (idle' : l'.live = []) (fresh : Fresh s l) (fresh' : Fresh t l') :
    Apart x.state y.state ∧ ∃ w a b, Joint (wire p) (wire q) w a b ∧
      Plays loans p s l x w a ∧ Plays loans' q t l' y (dualWord w) b := by
  obtain ⟨wf,tp⟩ := check_iff.mp left
  obtain ⟨wf',tq⟩ := check_iff.mp right
  have oppositeSide := fits tq
  rw [start, finish, dual, dual] at oppositeSide
  obtain ⟨w,a,b,joint⟩ := SessionPeer.pair_progress (fits tp) oppositeSide
  obtain ⟨pa,pb⟩ := SessionTrace.joint_paths.mp joint
  have first := realize loans tp pa wf idle fresh
  have second := realize loans' tq pb wf' idle' fresh'
  refine ⟨?_,w,a,b,joint,first,second⟩
  obtain ⟨_,_,_,ra,_⟩ := first
  obtain ⟨_,_,_,rb,_⟩ := second
  exact prefixes ra rb split

end Koto.Branch.Pair
