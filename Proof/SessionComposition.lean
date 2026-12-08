import Proof.SessionPeer

/-! What a participant may forget before another component continues on the
same session. The declared finite residual delimits a word without a marker. -/
namespace Koto.SessionPeer
open SessionTrace

theorem Fits.bind (hp : Fits p s t)
    (hk : ∀ u a, Path p u a → Fits (k a) t f) : Fits (p.bind k) s f := by
  induction hp with
  | ret => exact hk [] _ .ret
  | sendYes _ ih => exact .sendYes (ih fun _ _ h => hk _ _ (.output h))
  | sendNo _ ih => exact .sendNo (ih fun _ _ h => hk _ _ (.output h))
  | recv _ _ iy ino =>
    exact .recv (iy fun _ _ h => hk _ _ (.yes h)) (ino fun _ _ h => hk _ _ (.no h))
  | close _ ih => exact .close (ih fun _ _ h => hk _ _ (.close h))

private def advance : Frontier → Event → Option Frontier
  | some (.node .send c l r), .output k b
  | some (.node .recv c l r), .input k b =>
    if c = k then some (some (bif b then l else r)) else none
  | some .endp, .close => some none
  | _, _ => none

/-- Read the unique initial segment ending at the declared exit. -/
def splitAt (s t : Frontier) (word : Word) : Option (Word × Word) :=
  if s = t then some ([],word) else
    match word with
    | [] => none
    | e :: es => do
      let next ← advance s e
      let (u,v) ← splitAt next t es
      return (e :: u,v)

private theorem moves {p : Behavior A} (h : Fits p s t) (step : ∀ a, p ≠ .ret a) : s ≠ t := by
  intro eq
  subst t
  obtain ⟨a,same⟩ := h.same_returns
  exact step a same

theorem split_exact (h : Fits p s t) (path : Path p u a) (v : Word) :
    splitAt s t (u ++ v) = some (u,v) := by
  induction path generalizing s with
  | ret => cases h; cases v <;> simp [splitAt]
  | output _ ih =>
    have ne := moves h (by intro a; simp)
    cases h with
    | sendYes hp | sendNo hp => simp [splitAt,ne,advance,ih hp]
  | yes _ ih =>
    have ne := moves h (by intro a; simp)
    cases h with | recv hy _ => simp [splitAt,ne,advance,ih hy]
  | no _ ih =>
    have ne := moves h (by intro a; simp)
    cases h with | recv _ hn => simp [splitAt,ne,advance,ih hn]
  | close _ ih =>
    have ne := moves h (by intro a; simp)
    cases h with | close hp => simp [splitAt,ne,advance,ih hp]

theorem split_unique (hp : Fits p s t) (hq : Fits q s t) (left : Path p u a)
    (right : Path q u' b) (same : u ++ v = u' ++ v') : u = u' ∧ v = v' := by
  have eq := (split_exact hp left v).symm.trans <| (congrArg (splitAt s t) same).trans (split_exact hq right v')
  simpa using eq

/-- Finish the residual session while retaining the original source result. -/
def closeWith (t : Frontier) (a : A) : Behavior A :=
  (t.elim (.ret ()) finish).bind fun _ => .ret a

theorem closeWith_typed (t : Frontier) (a : A) : Fits (closeWith t a) t none := by
  cases t with
  | none => exact .ret
  | some s => exact (finish_typed s).bind fun _ _ _ => .ret

theorem closeWith_result (path : Path (closeWith t a) v b) : b = a := by
  obtain ⟨_,_,_,_,h,_⟩ := (bind_path _ _ _ _).mp path
  cases h
  rfl

private def finishWord : Protocol → Word
  | .endp => [.close]
  | .node .send k l _ => .output k true :: finishWord l
  | .node .recv k l _ => .input k true :: finishWord l

def closingWord (s : Frontier) := s.elim [] finishWord

private theorem finish_path (s : Protocol) : Path (finish s) (finishWord s) () := by
  induction s with
  | endp => exact .close .ret
  | node d _ _ _ ih _ => cases d <;> first | exact .output ih | exact .yes ih

theorem closing_path (s : Frontier) (a : A) : Path (closeWith s a) (closingWord s) a := by
  cases s with
  | none => exact .ret
  | some s =>
    have h := (finish_path s).append (k := fun _ => .ret a) Path.ret
    simpa [closeWith,closingWord] using h

private theorem one_path (p : Behavior A) : ∃ u a, Path p u a := by
  induction p with
  | ret a => exact ⟨_,a,.ret⟩
  | output _ _ _ ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.output h⟩
  | input _ _ _ ih _ => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.yes h⟩
  | close _ ih => obtain ⟨_,_,h⟩ := ih; exact ⟨_,_,.close h⟩

private theorem recover (hp : Fits p s t) (hq : Fits q s t)
    (whole : ∀ w a, Path (p.bind (closeWith t)) w a → Path (q.bind (closeWith t)) w a)
    (path : Path p u a) : Path q u a := by
  obtain ⟨u',a',v',other,last,eq⟩ :=
    (bind_path _ _ _ _).mp (whole _ _ (path.append (closing_path t a)))
  obtain ⟨rfl,rfl⟩ := split_unique hp hq path other eq
  cases closeWith_result last
  exact other

private theorem bind_same {p q : Behavior A} (same : ∀ u a, Path p u a ↔ Path q u a) (k : A → Behavior B)
    (w : Word) (b : B) : Path (p.bind k) w b ↔ Path (q.bind k) w b := by
  simp only [bind_path]
  constructor <;> rintro ⟨u,a,v,head,tail,eq⟩
  · exact ⟨u,a,v,(same u a).mp head,tail,eq⟩
  · exact ⟨u,a,v,(same u a).mpr head,tail,eq⟩

/-- One fixed closing continuation recovers every local word and answer,
including words invisible to peers required to stop at the live cut. -/
theorem closing_iff (hp : Fits p s t) (hq : Fits q s t) :
    SameAt s none (p.bind (closeWith t)) (q.bind (closeWith t)) ↔
      ∀ u a, Path p u a ↔ Path q u a := by
  rw [closed_tests_complete (hp.bind fun _ a _ => closeWith_typed t a)
    (hq.bind fun _ a _ => closeWith_typed t a)]
  constructor
  · intro same u a
    exact ⟨recover hp hq (fun w v => (same w v).mp), recover hq hp (fun w v => (same w v).mpr)⟩
  · exact fun same => bind_same same (closeWith t)

/-- Contexts append any continuation typed at the reachable returns, then
observe the conversation and final value with a peer at its declared exit. -/
def SameInContinuations {A : Type} (s t : Frontier) (p q : Behavior A) : Prop :=
  ∀ (B : Type) (f : Frontier) (k : A → Behavior B),
    (∀ u a, Path p u a ∨ Path q u a → Fits (k a) t f) →
    SameAt s f (p.bind k) (q.bind k)

theorem composition_iff (hp : Fits p s t) (hq : Fits q s t) :
    SameInContinuations s t p q ↔ ∀ u a, Path p u a ↔ Path q u a := by
  constructor
  · intro all
    exact (closing_iff hp hq).mp (all _ none (closeWith t) (fun _ a _ => closeWith_typed t a))
  · intro same B f k _ok
    exact same_iff_testable.mpr fun w b _ => bind_same same k w b

theorem one_closing_context (hp : Fits p s t) (hq : Fits q s t) :
    SameInContinuations s t p q ↔ SameAt s none (p.bind (closeWith t)) (q.bind (closeWith t)) :=
  (composition_iff hp hq).trans (closing_iff hp hq).symm

private theorem output_path : Path (.output k b p) (.output k b :: w) a ↔ Path p w a := by
  exact ⟨fun h => by cases h; assumption, Path.output⟩

private theorem yes_path : Path (.input k y n) (.input k true :: w) a ↔ Path y w a := by
  exact ⟨fun h => by cases h; assumption, Path.yes⟩

private theorem no_path : Path (.input k y n) (.input k false :: w) a ↔ Path n w a := by
  exact ⟨fun h => by cases h; assumption, Path.no⟩

private theorem close_path : Path (.close p) (.close :: w) a ↔ Path p w a := by
  exact ⟨fun h => by cases h; assumption, Path.close⟩

theorem path_ext {p q : Behavior A} (same : ∀ w a, Path p w a ↔ Path q w a) : p = q := by
  induction p generalizing q with
  | ret a => have h := (same [] a).mp .ret; cases h; rfl
  | output k b p ih =>
    obtain ⟨w,a,path⟩ := one_path p
    have root := (same _ _).mp (.output path)
    cases root with | output _ =>
      exact congrArg (Behavior.output k b) (ih fun v x =>
        output_path.symm.trans ((same (.output k b :: v) x).trans output_path))
  | input k y n iy ino =>
    obtain ⟨w,a,path⟩ := one_path y
    have root := (same _ _).mp (.yes path)
    cases root with | yes _ =>
      have hy := iy fun v x => yes_path.symm.trans ((same (.input k true :: v) x).trans yes_path)
      have hn := ino fun v x => no_path.symm.trans ((same (.input k false :: v) x).trans no_path)
      rw [hy,hn]
  | close p ih =>
    obtain ⟨w,a,path⟩ := one_path p
    have root := (same _ _).mp (.close path)
    cases root with | close _ =>
      exact congrArg Behavior.close (ih fun v x => close_path.symm.trans ((same (.close :: v) x).trans close_path))

/-- For finite normalized participants, equality of the trees decides
substitution under all local continuations and every typed peer. -/
theorem normalized_iff (hp : Fits p s t) (hq : Fits q s t) :
    SameInContinuations s t p q ↔ p = q :=
  (composition_iff hp hq).trans ⟨path_ext,fun eq => by subst eq; intros; rfl⟩

/-- Turn a differing local observation into a peer that can run across
the cut. The additional actions use only the residual protocol. -/
def experiment (s t : Frontier) (u : Word) := peer s none (u ++ closingWord t)

theorem separates (hp : Fits p s t) (hq : Fits q s t) (path : Path p u a) (diff : ¬Path q u a) :
    let w := u ++ closingWord t
    let test := experiment s t u
    test.code.isSome = true ∧ ∀ r, test.code = some r →
      Fits r (opposite s) none ∧
      interact (p.bind (closeWith t)) r = some (w,a,()) ∧
      interact (q.bind (closeWith t)) r ≠ some (w,a,()) := by
  dsimp only
  have whole := path.append (closing_path t a)
  refine ⟨closed_peer (hp.bind fun _ x _ => closeWith_typed t x) whole,fun r built => ?_⟩
  obtain ⟨typed,run⟩ := peer_runs whole built
  refine ⟨typed,run,fun wrong => ?_⟩
  obtain ⟨v,b,z,other,last,eq⟩ := (bind_path _ _ _ _).mp ((interact_exact _ _).mp wrong).1
  obtain ⟨rfl,_⟩ := split_unique hp hq path other eq
  cases closeWith_result last
  exact diff other

/-- Requiring the peer to end its test at the intermediate frontier can
identify components that a closing continuation distinguishes. -/
theorem live_equality_not_compositional :
    ∃ (s t : Frontier) (p q : Behavior Bool), Fits p s t ∧ Fits q s t ∧
      (∃ partner : Behavior Unit, Fits partner (opposite s) (opposite t) ∧
        Joint p partner [.input .label true] true ()) ∧
      SameAt s t p q ∧ ¬SameAt s none (p.bind (closeWith t)) (q.bind (closeWith t)) := by
  obtain ⟨hp,hq,works,same,apart⟩ := live_tests_incomplete
  exact ⟨_,_,_,_,hp,hq,works,same,fun h => apart ((closing_iff hp hq).mp h)⟩

end Koto.SessionPeer
