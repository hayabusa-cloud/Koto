import Proof.Audit

/-! A finite local component can make several visits to the same ballot
state. A single conversation may admit two legal cuts. Observing messages
and returned answers across all peers still determines the component. -/
namespace Koto.BallotRounds
open SessionTrace

def firstDepth : Behavior A → Nat
  | .ret _ => 0
  | .output _ _ p | .close p => firstDepth p + 1
  | .input _ y _ => firstDepth y + 1

def firstResult : Behavior A → A
  | .ret a => a
  | .output _ _ p | .close p => firstResult p
  | .input _ y _ => firstResult y

/-- At each branch, the path always taking its first input arm tells us
whether the original participant had already returned there. -/
def decode (n : Nat) : Behavior A → Behavior A
  | .ret a => .ret a
  | .output k b p => if firstDepth p + 1 = n then .ret (firstResult p) else .output k b (decode n p)
  | .input k y no => if firstDepth y + 1 = n then .ret (firstResult y) else .input k (decode n y) (decode n no)
  | .close p => if firstDepth p + 1 = n then .ret (firstResult p) else .close (decode n p)

private theorem decode_at (p : Behavior A) : decode (firstDepth p) p = .ret (firstResult p) := by
  cases p <;> simp [decode,firstDepth,firstResult]

private theorem depth_bind (tail : A → Behavior B) (h : ∀ a, firstDepth (tail a) = n) (p : Behavior A) :
    firstDepth (p.bind tail) = firstDepth p + n := by
  induction p <;> simp_all [Behavior.bind,firstDepth] <;> omega

/-- A closing continuation may choose its other branches from the incoming
answer. If its first path has fixed depth and returns that answer, binding
the continuation has a left inverse on finite behavior trees. -/
theorem recover (tail : A → Behavior A) (length : ∀ a, firstDepth (tail a) = n)
    (value : ∀ a, firstResult (tail a) = a) (p : Behavior A) :
    decode n (p.bind tail) = p := by
  induction p with
  | ret a => simp only [Behavior.bind,← length a,decode_at,value a]
  | output k b p ih =>
    have bound := depth_bind tail length p
    have neq : firstDepth (p.bind tail) + 1 ≠ n := by omega
    simp [Behavior.bind,decode,neq,ih]
  | input k y no iy ino =>
    have bound := depth_bind tail length y
    have neq : firstDepth (y.bind tail) + 1 ≠ n := by omega
    simp [Behavior.bind,decode,neq,iy,ino]
  | close p ih =>
    have bound := depth_bind tail length p
    have neq : firstDepth (p.bind tail) + 1 ≠ n := by omega
    simp [Behavior.bind,decode,neq,ih]

theorem cancel (tail : A → Behavior A) (length : ∀ a, firstDepth (tail a) = n)
    (value : ∀ a, firstResult (tail a) = a) {p q : Behavior A} :
    p.bind tail = q.bind tail ↔ p = q :=
  ⟨fun same => (recover tail length value p).symm.trans
    ((congrArg (decode n) same).trans (recover tail length value q)), fun h => congrArg (·.bind tail) h⟩

inductive Phase where | ballot | decision | endp | closed
  deriving DecidableEq, Repr

/-- From a ballot receive either bit. A positive decision starts another
ballot and a negative one exits. The role can always elect to finish. -/
inductive Admits : Behavior A → Phase → Phase → Prop where
  | ret : Admits (.ret a) s s
  | ballot : Admits y .decision t → Admits no .decision t → Admits (.input .data y no) .ballot t
  | again : Admits p .ballot t → Admits (.output .data true p) .decision t
  | done : Admits p .endp t → Admits (.output .data false p) .decision t
  | close : Admits p .closed t → Admits (.close p) .endp t

def halt (a : A) := Behavior.output .data false (.close (.ret a))
def once (a : A) := Behavior.input .data (halt a) (halt a)
def finish (a : A) := Behavior.input .data (.output .data true (once a)) (halt a)
def round (a : A) := Behavior.input .data (.output .data true (.ret a)) (.output .data true (.ret a))

def loopWord : Word := [.input .data true,.output .data true]
def exitWord : Word := [.input .data false,.output .data false,.close]

theorem typed_roles (a : A) :
    Admits (.ret a) .ballot .ballot ∧ Admits (round a) .ballot .ballot ∧
    Admits (finish a) .ballot .closed := by repeat constructor

/-- The first component can have returned either before the first ballot or
after the first decision in precisely the same complete conversation. -/
theorem two_cuts (a : A) :
    Path (.ret a) [] a ∧ Path (finish a) (loopWord ++ exitWord) a ∧
    Path (round a) loopWord a ∧ Path (finish a) exitWord a ∧ loopWord ≠ [] := by
  refine ⟨.ret,?_,?_,?_,by decide⟩ <;> repeat constructor

/-- Full completed observations still distinguish every pair of finite
original behaviors, including those typed at this recurrent cut. -/
theorem recurrent_completion (p q : Behavior A) :
    (∀ w a, Path (p.bind finish) w a ↔ Path (q.bind finish) w a) ↔ p = q := by
  constructor
  · intro h
    exact (cancel finish (n := 5) (fun _ => rfl) (fun _ => rfl)).mp (SessionPeer.path_ext h)
  · rintro rfl _ _
    rfl

/-- A peer produces a ballot and accepts either decision. The protocol
determines whether the next interaction starts another round or closes. -/
structure Peer (M : Type) where
  vote : M → Bool × M
  decision : M → Bool → M

private def prepend (e : Event) : Option (Word × A) → Option (Word × A)
  | none => none
  | some (w,a) => some (e :: w,a)

private theorem prepend_result {r : Option (Word × A)} (h : prepend e r = some (w,a)) :
    ∃ v, r = some (v,a) ∧ w = e :: v := by
  cases r with
  | none => cases h
  | some x => obtain ⟨v,b⟩ := x; cases h; exact ⟨v,rfl,rfl⟩

/-- Play the finite local component against a peer that can accept any
number of further rounds. Only the local component is the recursion index. -/
def Peer.play (peer : Peer M) : Behavior A → Phase → M → Option (Word × A)
  | .ret a, _, _ => some ([],a)
  | .input .data y no, .ballot, m =>
    match peer.vote m with
    | (true,m') => prepend (.input .data true) (peer.play y .decision m')
    | (false,m') => prepend (.input .data false) (peer.play no .decision m')
  | .output .data b p, .decision, m =>
    prepend (.output .data b) (peer.play p (bif b then .ballot else .endp) (peer.decision m b))
  | .close p, .endp, m => prepend .close (peer.play p .closed m)
  | _, _, _ => none

def scripted : Peer (List Bool) where
  vote := fun | [] => (false,[]) | b :: bs => (b,bs)
  decision := fun bs _ => bs

def ballots : Word → List Bool
  | [] => []
  | .input .data b :: w => b :: ballots w
  | _ :: w => ballots w

theorem scripted_path (typed : Admits p s t) (path : Path p w a) (rest : List Bool) :
    scripted.play p s (ballots w ++ rest) = some (w,a) := by
  induction typed generalizing w with
  | ret => cases path; rfl
  | ballot _ _ iy ino =>
    cases path with
    | yes tail => exact congrArg (prepend (.input .data true)) (iy tail)
    | no tail => exact congrArg (prepend (.input .data false)) (ino tail)
  | again _ ih => cases path with | output tail => exact congrArg (prepend (.output .data true)) (ih tail)
  | done _ ih => cases path with | output tail => exact congrArg (prepend (.output .data false)) (ih tail)
  | close _ ih => cases path with | close tail => exact congrArg (prepend .close) (ih tail)

theorem play_path (typed : Admits p s t) (peer : Peer M) (run : peer.play p s m = some (w,a)) :
    Path p w a := by
  induction typed generalizing m w a with
  | ret => cases run; exact .ret
  | ballot _ _ iy ino =>
    cases v : peer.vote m with
    | mk b m' =>
      cases b
      · rw [Peer.play,v] at run
        obtain ⟨_,rest,rfl⟩ := prepend_result run
        exact .no (ino rest)
      · rw [Peer.play,v] at run
        obtain ⟨_,rest,rfl⟩ := prepend_result run
        exact .yes (iy rest)
  | again _ ih | done _ ih =>
    rw [Peer.play] at run
    obtain ⟨_,rest,rfl⟩ := prepend_result run
    exact .output (ih rest)
  | close _ ih =>
    rw [Peer.play] at run
    obtain ⟨_,rest,rfl⟩ := prepend_result run
    exact .close (ih rest)

def SameWithPeers (s : Phase) (p q : Behavior A) :=
  ∀ (M : Type) (peer : Peer M) (m : M), peer.play p s m = peer.play q s m

theorem peers_complete (hp : Admits p s t) (hq : Admits q s t) :
    SameWithPeers s p q ↔ (∀ w a, Path p w a ↔ Path q w a) := by
  constructor
  · intro same w a
    have obs := same _ scripted (ballots w ++ [])
    exact ⟨fun path => play_path hq scripted (obs.symm.trans (scripted_path hp path [])),
      fun path => play_path hp scripted (obs.trans (scripted_path hq path []))⟩
  · intro same
    obtain rfl := SessionPeer.path_ext same
    exact fun _ _ _ => rfl

theorem Admits.bind {p : Behavior A} (h : Admits p s t) (k : A → Behavior B) (ok : ∀ a, Admits (k a) t f) :
    Admits (p.bind k) s f := by
  induction h with
  | ret => exact ok _
  | ballot _ _ iy ino => exact .ballot (iy ok) (ino ok)
  | again _ ih => exact .again (ih ok)
  | done _ ih => exact .done (ih ok)
  | close _ ih => exact .close (ih ok)

theorem through_ballot {p q : Behavior A} (hp : Admits p .ballot .ballot) (hq : Admits q .ballot .ballot) :
    SameWithPeers .ballot (p.bind finish) (q.bind finish) ↔ p = q := by
  have h (a : A) : Admits (finish a) .ballot .closed := (typed_roles a).2.2
  exact (peers_complete (hp.bind _ h) (hq.bind _ h)).trans (recurrent_completion p q)

def InContinuations (p q : Behavior A) :=
  ∀ (B : Type) (f : Phase) (k : A → Behavior B),
    (∀ w a, Path p w a ∨ Path q w a → Admits (k a) .ballot f) →
      SameWithPeers .ballot (p.bind k) (q.bind k)

theorem all_continuations {p q : Behavior A} (hp : Admits p .ballot .ballot) (hq : Admits q .ballot .ballot) :
    InContinuations p q ↔ SameWithPeers .ballot (p.bind finish) (q.bind finish) := by
  constructor
  · intro same
    exact same _ _ finish fun _ a _ => (typed_roles a).2.2
  · intro same
    obtain rfl := (through_ballot hp hq).mp same
    intro _ _ _ _ _ _ _
    rfl

/-- Both programs produce the same conversation for a yes followed by a
no. Starting with a no distinguishes them on the same guarded peer. -/
theorem two_executions (a : A) :
    scripted.play ((.ret a : Behavior A).bind finish) .ballot [true,false] =
      some (loopWord ++ exitWord,a) ∧
    scripted.play ((round a).bind finish) .ballot [true,false] =
      some (loopWord ++ exitWord,a) ∧
    scripted.play ((.ret a : Behavior A).bind finish) .ballot [false] = some (exitWord,a) ∧
    scripted.play ((round a).bind finish) .ballot [false] =
      some ([.input .data false,.output .data true] ++ exitWord,a) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#koto_audit recover
#koto_audit cancel
#koto_audit typed_roles
#koto_audit two_cuts
#koto_audit scripted_path
#koto_audit play_path
#koto_audit peers_complete
#koto_audit recurrent_completion
#koto_audit through_ballot
#koto_audit all_continuations
#koto_audit two_executions

end Koto.BallotRounds
