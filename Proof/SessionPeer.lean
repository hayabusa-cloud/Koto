import Proof.SessionTrace

/-! Finite binary session witnesses. A live cut names the residual protocol
on both sides. A closed cut has no residual endpoint. -/
namespace Koto.SessionPeer
open SessionTrace

inductive Side where | send | recv
  deriving DecidableEq, Repr

def Side.dual : Side → Side
  | .send => .recv
  | .recv => .send

inductive Protocol where
  | endp
  | node (side : Side) (kind : Kind) (yes no : Protocol)
  deriving DecidableEq, Repr

def Protocol.dual : Protocol → Protocol
  | .endp => .endp
  | .node d k l r => .node d.dual k l.dual r.dual

abbrev Frontier := Option Protocol
def opposite (s : Frontier) := s.map Protocol.dual

@[simp] theorem dual_twice (s : Protocol) : s.dual.dual = s := by
  induction s with
  | endp => rfl
  | node d k l r hl hr => cases d <;> simp [Protocol.dual, Side.dual, hl, hr]

@[simp] theorem opposite_twice (s : Frontier) : opposite (opposite s) = s := by
  cases s <;> simp [opposite]

inductive Fits : Behavior A → Frontier → Frontier → Prop where
  | ret : Fits (.ret a) s s
  | sendYes : Fits p (some l) t → Fits (.output k true p) (some (.node .send k l r)) t
  | sendNo : Fits p (some r) t → Fits (.output k false p) (some (.node .send k l r)) t
  | recv : Fits y (some l) t → Fits n (some r) t → Fits (.input k y n) (some (.node .recv k l r)) t
  | close : Fits p none t → Fits (.close p) (some .endp) t

private def Protocol.size : Protocol → Nat
  | .endp => 1
  | .node _ _ l r => l.size + r.size + 1

private def rank : Frontier → Nat
  | none => 0
  | some s => s.size

theorem Fits.rank_bound (h : Fits p s t) :
    rank t ≤ rank s ∧ (rank t = rank s → ∃ a, p = .ret a) := by
  induction h with
  | ret => exact ⟨Nat.le_refl _,fun _ => ⟨_,rfl⟩⟩
  | sendYes _ ih | sendNo _ ih | recv _ _ ih _ =>
    simp only [rank, Protocol.size] at ih ⊢
    obtain ⟨bound,_⟩ := ih
    exact ⟨by omega,by intro eq; omega⟩
  | close _ ih =>
    simp only [rank, Protocol.size] at ih ⊢
    exact ⟨by omega,by intro eq; omega⟩

theorem Fits.same_returns (h : Fits p s s) : ∃ a, p = .ret a := h.rank_bound.2 rfl

private theorem opposite_changes {p : Behavior A} (h : Fits p s t) (moves : ∀ a, p ≠ .ret a) :
    opposite s ≠ opposite t := by
  intro eq
  have same : s = t := by simpa only [opposite_twice] using congrArg opposite eq
  subst t
  obtain ⟨a,eq⟩ := h.same_returns
  exact moves a eq

private theorem at_input (h : Fits q (some (.node .recv k l r)) t)
    (moves : some (.node .recv k l r) ≠ t) :
    ∃ y n, q = .input k y n ∧ Fits y (some l) t ∧ Fits n (some r) t := by
  cases h with
  | ret => exact False.elim (moves rfl)
  | recv hy hn => exact ⟨_,_,rfl,hy,hn⟩

private theorem at_output (h : Fits q (some (.node .send k l r)) t)
    (moves : some (.node .send k l r) ≠ t) :
    (∃ p, q = .output k true p ∧ Fits p (some l) t) ∨
    (∃ p, q = .output k false p ∧ Fits p (some r) t) := by
  cases h with
  | ret => exact False.elim (moves rfl)
  | sendYes hp => exact .inl ⟨_,rfl,hp⟩
  | sendNo hp => exact .inr ⟨_,rfl,hp⟩

private theorem at_close (h : Fits q (some .endp) t) (moves : some .endp ≠ t) :
    ∃ p, q = .close p ∧ Fits p none t := by
  cases h with
  | ret => exact False.elim (moves rfl)
  | close hp => exact ⟨_,rfl,hp⟩

/-- Every pair typed to dual cuts has a successful joint trace, including
two closes and a pair returning with both endpoints still live. -/
theorem pair_progress {p : Behavior A} {q : Behavior B} (left : Fits p s t)
    (right : Fits q (opposite s) (opposite t)) : ∃ w a b, Joint p q w a b := by
  induction left generalizing q with
  | ret =>
    obtain ⟨b,rfl⟩ := right.same_returns
    exact ⟨_,_,_,.ret⟩
  | sendYes h ih =>
    obtain ⟨_,_,rfl,hy,_⟩ := at_input right (opposite_changes (Fits.sendYes h) (by intro a; simp))
    obtain ⟨_,_,_,j⟩ := ih hy
    exact ⟨_,_,_,.sendYes j⟩
  | sendNo h ih =>
    obtain ⟨_,_,rfl,_,hn⟩ := at_input right (opposite_changes (Fits.sendNo h) (by intro a; simp))
    obtain ⟨_,_,_,j⟩ := ih hn
    exact ⟨_,_,_,.sendNo j⟩
  | recv hy hn iy ino =>
    rcases at_output right (opposite_changes (Fits.recv hy hn) (by intro a; simp)) with
      ⟨_,rfl,h⟩ | ⟨_,rfl,h⟩
    · obtain ⟨_,_,_,j⟩ := iy h
      exact ⟨_,_,_,.recvYes j⟩
    · obtain ⟨_,_,_,j⟩ := ino h
      exact ⟨_,_,_,.recvNo j⟩
  | close h ih =>
    obtain ⟨_,rfl,hp⟩ := at_close right (opposite_changes (Fits.close h) (by intro a; simp))
    obtain ⟨_,_,_,j⟩ := ih hp
    exact ⟨_,_,_,.close j⟩

/-- A successful search supplies executable code. Failure excludes every
finite participant meeting the same specification. -/
inductive Search (P : Behavior Unit → Prop) where
  | found (code : Behavior Unit) (valid : P code)
  | absent (reject : ∀ code, ¬ P code)

def Search.code : Search P → Option (Behavior Unit)
  | .found p _ => some p
  | .absent _ => none

theorem Search.exact (x : Search P) : x.code.isSome = true ↔ ∃ p, P p := by
  cases x with
  | found p h => exact ⟨fun _ => ⟨p,h⟩,fun _ => rfl⟩
  | absent h => exact ⟨by simp [Search.code],fun ⟨p,ok⟩ => False.elim (h p ok)⟩

theorem Search.valid (x : Search P) (h : x.code = some p) : P p := by
  cases x with
  | found q ok => cases h; exact ok
  | absent _ => cases h

private def vacant (t : Frontier) : Search (fun p => Fits p none t) := by
  cases t with
  | none => exact .found (.ret ()) .ret
  | some t => exact .absent (by intro p h; cases h)

private def completeAt (s : Protocol) (t : Frontier) : Search (fun p => Fits p (some s) t) :=
  match s with
  | .endp => by
    if eq : some Protocol.endp = t then
      subst t
      exact .found (.ret ()) .ret
    else
      cases vacant t with
      | found p h => exact .found (.close p) (.close h)
      | absent h =>
        exact .absent (by intro p hp; obtain ⟨q,_,hq⟩ := at_close hp eq; exact h q hq)
  | .node d k l r => by
    if eq : some (.node d k l r) = t then
      subst t
      exact .found (.ret ()) .ret
    else
      cases d with
      | send =>
        cases completeAt l t with
        | found p hp => exact .found (.output k true p) (.sendYes hp)
        | absent noLeft =>
          cases completeAt r t with
          | found p hp => exact .found (.output k false p) (.sendNo hp)
          | absent noRight =>
            refine .absent fun p hp => ?_
            rcases at_output hp eq with ⟨q,_,hq⟩ | ⟨q,_,hq⟩
            · exact noLeft q hq
            · exact noRight q hq
      | recv =>
        cases completeAt l t with
        | absent noLeft =>
          refine .absent fun p hp => ?_
          obtain ⟨q,_,_,hq,_⟩ := at_input hp eq
          exact noLeft q hq
        | found y hy =>
          cases completeAt r t with
          | found n hn => exact .found (.input k y n) (.recv hy hn)
          | absent noRight =>
            refine .absent fun p hp => ?_
            obtain ⟨_,q,_,_,hq⟩ := at_input hp eq
            exact noRight q hq

/-- Reach the declared cut by any legal behavior. On output, either arm can
work. On input, both arms must reach that same cut. -/
def completion (s t : Frontier) : Search (fun p => Fits p s t) :=
  match s with
  | none => vacant t
  | some p => completeAt p t

private def branch (s : Frontier) (d : Side) (k : Kind) : Option (Protocol × Protocol) :=
  match s with
  | some (.node side kind l r) => if side = d ∧ kind = k then some (l,r) else none
  | _ => none

private theorem branch_some : branch s d k = some (l,r) ↔ s = some (.node d k l r) := by
  cases s with
  | none => simp [branch]
  | some s =>
    cases s with
    | endp => simp [branch]
    | node side kind a b =>
      by_cases hd : side = d <;> by_cases hk : kind = k <;> simp_all [branch]

private theorem sent (h : Fits p s t) (path : Path p (.output k b :: w) a) :
    ∃ l r n, branch s .send k = some (l,r) ∧ Fits n (some (bif b then l else r)) t ∧ Path n w a := by
  cases path with
  | output rest =>
    cases h with
    | sendYes hp => exact ⟨_,_,_,branch_some.mpr rfl,hp,rest⟩
    | sendNo hp => exact ⟨_,_,_,branch_some.mpr rfl,hp,rest⟩

private theorem received (h : Fits p s t) (path : Path p (.input k b :: w) a) :
    ∃ l r y n, branch s .recv k = some (l,r) ∧ Fits y (some l) t ∧ Fits n (some r) t ∧
      Path (bif b then y else n) w a := by
  cases path with
  | yes rest => cases h with | recv hy hn => exact ⟨_,_,_,_,branch_some.mpr rfl,hy,hn,rest⟩
  | no rest => cases h with | recv hy hn => exact ⟨_,_,_,_,branch_some.mpr rfl,hy,hn,rest⟩

private theorem closed (h : Fits p s t) (path : Path p (.close :: w) a) :
    s = some .endp ∧ ∃ q, Fits q none t ∧ Path q w a := by
  cases path with
  | close rest => cases h with | close hq => exact ⟨rfl,_,hq,rest⟩

abbrev Witness (s t : Frontier) (w : Word) (p : Behavior Unit) := Fits p s t ∧ Path p w ()

/-- Construct a typed participant exhibiting a prescribed successful word.
At an input, the unused arm must still implement the declared live cut. -/
def witness (s t : Frontier) (w : Word) : Search (Witness s t w) :=
  match w with
  | [] => by
    if eq : s = t then
      subst t
      exact .found (.ret ()) ⟨.ret,.ret⟩
    else
      refine .absent fun p ⟨hp,h⟩ => ?_
      cases h
      cases hp
      exact eq rfl
  | .close :: rest => by
    if eq : s = some .endp then
      subst s
      cases witness none t rest with
      | found q ok => exact .found (.close q) ⟨.close ok.1,.close ok.2⟩
      | absent no =>
        refine .absent fun p ⟨hp,h⟩ => ?_
        obtain ⟨q,hq⟩ := (closed hp h).2
        exact no q hq
    else
      exact .absent fun _ ⟨hp,h⟩ => eq (closed hp h).1
  | .output k b :: rest => by
    cases hs : branch s .send k with
    | none =>
      refine .absent fun p ⟨hp,h⟩ => ?_
      obtain ⟨_,_,_,hb,_⟩ := sent hp h
      simp [hs] at hb
    | some lr =>
      obtain ⟨l,r⟩ := lr
      have eq := branch_some.mp hs
      subst s
      cases witness (some (bif b then l else r)) t rest with
      | found q ok =>
        cases b with
        | true => exact .found (.output k true q) ⟨.sendYes ok.1,.output ok.2⟩
        | false => exact .found (.output k false q) ⟨.sendNo ok.1,.output ok.2⟩
      | absent no =>
        refine .absent fun p ⟨hp,h⟩ => ?_
        obtain ⟨l',r',q,hb,hq,path⟩ := sent hp h
        obtain ⟨rfl,rfl⟩ : l = l' ∧ r = r' := by simpa [hs] using hb
        exact no q ⟨hq,path⟩
  | .input k b :: rest => by
    cases hs : branch s .recv k with
    | none =>
      refine .absent fun p ⟨hp,h⟩ => ?_
      obtain ⟨_,_,_,_,hb,_⟩ := received hp h
      simp [hs] at hb
    | some lr =>
      obtain ⟨l,r⟩ := lr
      have eq := branch_some.mp hs
      subst s
      have unpack {p : Behavior Unit} (ok : Witness (some (.node .recv k l r)) t (.input k b :: rest) p) :
          ∃ y n, Fits y (some l) t ∧ Fits n (some r) t ∧ Path (bif b then y else n) rest () := by
        obtain ⟨l',r',y,n,hb,hy,hn,path⟩ := received ok.1 ok.2
        obtain ⟨rfl,rfl⟩ : l = l' ∧ r = r' := by simpa [hs] using hb
        exact ⟨y,n,hy,hn,path⟩
      cases b with
      | true =>
        cases witness (some l) t rest with
        | absent no =>
          refine .absent fun p ok => ?_
          obtain ⟨y,_,hy,_,path⟩ := unpack ok
          exact no y ⟨hy,path⟩
        | found y hy =>
          cases completion (some r) t with
          | found n hn => exact .found (.input k y n) ⟨.recv hy.1 hn,.yes hy.2⟩
          | absent no =>
            refine .absent fun p ok => ?_
            obtain ⟨_,n,_,hn,_⟩ := unpack ok
            exact no n hn
      | false =>
        cases witness (some r) t rest with
        | absent no =>
          refine .absent fun p ok => ?_
          obtain ⟨_,n,_,hn,path⟩ := unpack ok
          exact no n ⟨hn,path⟩
        | found n hn =>
          cases completion (some l) t with
          | found y hy => exact .found (.input k y n) ⟨.recv hy hn.1,.no hn.2⟩
          | absent no =>
            refine .absent fun p ok => ?_
            obtain ⟨y,_,hy,_,_⟩ := unpack ok
            exact no y hy

/-- Search the dual cut for precisely the peer required by a local word. -/
def peer (s t : Frontier) (w : Word) := witness (opposite s) (opposite t) (dualWord w)

theorem peer_exact (localPath : Path p w a) :
    (peer s t w).code.isSome = true ↔ ∃ q : Behavior Unit,
      Fits q (opposite s) (opposite t) ∧ Joint p q w a () := by
  rw [peer, Search.exact]
  constructor
  · rintro ⟨q,hp,h⟩
    exact ⟨q,hp,joint_paths.mpr ⟨localPath,h⟩⟩
  · rintro ⟨q,hp,h⟩
    exact ⟨q,hp,(joint_paths.mp h).2⟩

theorem peer_runs (localPath : Path p w a) (built : (peer s t w).code = some q) :
    Fits q (opposite s) (opposite t) ∧ interact p q = some (w,a,()) := by
  have h := (peer s t w).valid built
  exact ⟨h.1,(interact_exact p q).mpr ⟨localPath,h.2⟩⟩

/-- One closing participant for each finite protocol. -/
def finish : Protocol → Behavior Unit
  | .endp => .close (.ret ())
  | .node .send k l _ => .output k true (finish l)
  | .node .recv k l r => .input k (finish l) (finish r)

theorem finish_typed (s : Protocol) : Fits (finish s) (some s) none := by
  induction s with
  | endp => exact .close .ret
  | node d _ _ _ hl hr => cases d <;> first | exact .sendYes hl | exact .recv hl hr

/-- Every successful local path down to a closed frontier can be exercised by
a typed peer. Its other input branches can always run to close. -/
theorem closed_peer (h : Fits p s none) (path : Path p w a) :
    (peer s none w).code.isSome = true := by
  apply (peer_exact path).mpr
  induction path generalizing s with
  | ret => cases h; exact ⟨.ret (),.ret,.ret⟩
  | output _ ih =>
    cases h with
    | sendYes hp =>
      obtain ⟨q,hq,j⟩ := ih hp
      exact ⟨_,.recv hq (finish_typed _),.sendYes j⟩
    | sendNo hp =>
      obtain ⟨q,hq,j⟩ := ih hp
      exact ⟨_,.recv (finish_typed _) hq,.sendNo j⟩
  | yes _ ih =>
    cases h with | recv hy _ =>
      obtain ⟨q,hq,j⟩ := ih hy
      exact ⟨_,.sendYes hq,.recvYes j⟩
  | no _ ih =>
    cases h with | recv _ hn =>
      obtain ⟨q,hq,j⟩ := ih hn
      exact ⟨_,.sendNo hq,.recvNo j⟩
  | close _ ih =>
    cases h with | close hp =>
      obtain ⟨q,hq,j⟩ := ih hp
      exact ⟨_,.close hq,.close j⟩

/-- A test observes the exact joint word and the local returned value. -/
def SameAt (s t : Frontier) (p p' : Behavior A) : Prop :=
  ∀ q : Behavior Unit, Fits q (opposite s) (opposite t) →
    ∀ w a, Joint p q w a () ↔ Joint p' q w a ()

theorem same_iff_testable : SameAt s t p p' ↔
    ∀ w a, (peer s t w).code.isSome = true → (Path p w a ↔ Path p' w a) := by
  constructor
  · intro same w a ok
    obtain ⟨q,hq,path⟩ := ((peer s t w).exact).mp ok
    constructor
    · exact fun h => (joint_paths.mp ((same q hq w a).mp (joint_paths.mpr ⟨h,path⟩))).1
    · exact fun h => (joint_paths.mp ((same q hq w a).mpr (joint_paths.mpr ⟨h,path⟩))).1
  · intro same q hq w a
    constructor <;> intro joint
    all_goals
      obtain ⟨h,path⟩ := joint_paths.mp joint
      have ok := ((peer s t w).exact).mpr ⟨q,hq,path⟩
      first | exact joint_paths.mpr ⟨(same w a ok).mp h,path⟩
            | exact joint_paths.mpr ⟨(same w a ok).mpr h,path⟩

theorem closed_tests_complete (hp : Fits p s none) (hq : Fits q s none) :
    SameAt s none p q ↔ ∀ w a, Path p w a ↔ Path q w a := by
  rw [same_iff_testable]
  constructor
  · intro same w a
    exact ⟨fun h => (same w a (closed_peer hp h)).mp h,fun h => (same w a (closed_peer hq h)).mpr h⟩
  · exact fun same w a _ => same w a

/-- The unselected right arm has reached end and cannot implement the live
binary choice required at the cut. The same local word has no typed peer. -/
theorem live_cut_obstruction :
    let residual := Protocol.node .send .label .endp .endp
    let start := some (.node .send .label residual .endp)
    let word := [Event.output .label true]
    let p := Behavior.output .label true (.ret ())
    Fits p start (some residual) ∧ Path p word () ∧ (peer start (some residual) word).code = none :=
  ⟨.sendYes .ret,.output .ret,by decide⟩

private def residual := Protocol.node .send .label .endp .endp
private def fork := Protocol.node .recv .label residual (.node .send .label residual .endp)
private def answer (v : Bool) : Behavior Bool :=
  .input .label (.ret true) (.output .label true (.ret v))

/-- At a live cut two returning, well-typed participants can agree for every
typed peer even though their local path/return pairs differ. The left choice
supplies a peer that actually interacts with both. -/
theorem live_tests_incomplete :
    Fits (answer true) (some fork) (some residual) ∧ Fits (answer false) (some fork) (some residual) ∧
    (∃ q : Behavior Unit, Fits q (opposite (some fork)) (opposite (some residual)) ∧
        Joint (answer true) q [.input .label true] true ()) ∧
    SameAt (some fork) (some residual) (answer true) (answer false) ∧
    ¬ (∀ w a, Path (answer true) w a ↔ Path (answer false) w a) := by
  refine ⟨.recv .ret (.sendYes .ret),.recv .ret (.sendYes .ret),
    ⟨_,.sendYes .ret,.recvYes .ret⟩,?_,?_⟩
  · apply same_iff_testable.mpr
    intro w a ok
    constructor <;> intro h <;> cases h with
    | yes tail => cases tail; exact .yes .ret
    | no tail =>
      cases tail with | output last =>
        cases last
        exact False.elim (by contradiction : False)
  · intro same
    have h := (same [.input .label false,.output .label true] true).mp (.no (.output .ret))
    cases h with | no rest => cases rest with | output leaf => cases leaf

end Koto.SessionPeer
