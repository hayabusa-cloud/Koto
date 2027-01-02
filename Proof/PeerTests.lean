import Proof.EndpointPair

/-! A complete class of peer tests for a resource-free finite session cut.
    The tester may send constants and discard inputs. It needs no branching,
    no private state and no inspection of the tested endpoint's cursor. -/
namespace Koto.Branch.Pair

open Sequence (Value Session State Action Result)
open SessionTrace (Behavior Word Path Joint dualWord)
open Theory (Law)

theorem same_wire (h : Law p q) : wire p = wire q := by
  induction h with
  | refl | discard => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | @seq _ _ op _ ih => cases op <;> simp only [wire, ih]
  | receive _ _ h k => simp only [wire, h, k]

/-- No branch is needed in the peer. -/
def Probe (s t : Option Session) (p : Sequence.Program) :=
  Typed (embed p) ⟨[],s.map Session.dual⟩ ⟨.unit,⟨[],t.map Session.dual⟩⟩

def Refines (s t : Option Session) (p q : Program) :=
  ∀ z, Probe s t z → ∀ w a, Joint (wire p) (wire (embed z)) w a .unit →
    Joint (wire q) (wire (embed z)) w a .unit

-- Make every Boolean receive explicit. The result type and the session
-- after the cut are independent of which input is chosen.
private inductive Form : Option Session → Option Session → Program → Prop where
  | ret : Form s s (.pure v)
  | send : v.type = ty → Form (some s) t p →
      Form (some (.send ty s)) t (.seq (.send v) p)
  | tick : Form (some s) t p → Form (some (.recv .unit s)) t (.seq (.recv .unit) p)
  | ask : Form (some s) t p → Form (some s) t q → Form (some (.recv .bool s)) t (.receive p q)
  | close : Form none t p → Form (some .end) t (.seq .close p)

private theorem expose (h : Typed p s out) (empty : s.owned = []) :
    ∃ q, Law p q ∧ Form s.session out.state.session q := by
  induction h with
  | pure => exact ⟨_,.refl,.ret⟩
  | seq valid _ ih =>
    cases valid with
    | release mem => simp at empty; simp [empty] at mem
    | send =>
      obtain ⟨_,law,shape⟩ := ih empty
      exact ⟨_,.seq law,.send rfl shape⟩
    | @recv ty =>
      obtain ⟨_,law,shape⟩ := ih empty
      cases ty
      · exact ⟨_,.seq law,.tick shape⟩
      · exact ⟨_,.trans (.seq law) (.symm .discard),.ask shape shape⟩
    | close =>
      obtain ⟨_,law,shape⟩ := ih empty
      exact ⟨_,.seq law,.close shape⟩
  | receive valid _ _ y n =>
    cases valid
    obtain ⟨_,ly,fy⟩ := y empty
    obtain ⟨_,ln,fn⟩ := n empty
    exact ⟨_,.receive ly ln,.ask fy fn⟩

private theorem output (b : Bool) (h : Joint p q w a v) :
    Joint (.output .data b p) (.input .data q q) (.output .data b :: w) a v := by
  cases b
  · exact .sendNo h
  · exact .sendYes h

private theorem sample (f : Form s t p) :
    ∃ z w a, Probe s t z ∧ Joint (wire p) (wire (embed z)) w a .unit := by
  induction f with
  | ret => exact ⟨.pure .unit,_,_,.pure,.ret⟩
  | @send ty _ _ _ v _ _ ih =>
    obtain ⟨z,w,a,ok,play⟩ := ih
    exact ⟨.seq (.recv ty) z,_,_,.seq .recv ok,output (bit v) play⟩
  | tick _ ih =>
    obtain ⟨z,w,a,ok,play⟩ := ih
    exact ⟨.seq (.send .unit) z,_,_,.seq .send ok,.recvNo play⟩
  | ask _ _ ih _ =>
    obtain ⟨z,w,a,ok,play⟩ := ih
    exact ⟨.seq (.send (.bool true)) z,_,_,.seq .send ok,.recvYes play⟩
  | close _ ih =>
    obtain ⟨z,w,a,ok,play⟩ := ih
    exact ⟨.seq .close z,_,_,.seq .close ok,.close play⟩

private def depth : Session → Nat
  | .end => 0
  | .send _ s | .recv _ s => depth s + 1

private def length : Option Session → Nat
  | none => 0
  | some s => depth s + 1

private theorem shorter (f : Form s t p) : length t ≤ length s := by
  induction f with
  | ret => exact Nat.le_refl _
  | _ => simp only [length, depth] at *; omega


private theorem at_end (f : Form s s p) : ∃ v, p = .pure v := by
  cases f with
  | ret => exact ⟨_,rfl⟩
  | send _ f | tick f | ask f _ | close f =>
    have h := shorter f
    simp only [length, depth] at h
    omega

private theorem output_inv
    (h : Joint (.output .data b p) (.input .data q q) (.output .data c :: w) a v) :
    b = c ∧ Joint p q w a v := by
  cases h <;> exact ⟨rfl,by assumption⟩

private theorem same_value {v u : Value} (ty : v.type = u.type) (b : bit v = bit u) : v = u := by
  cases v <;> cases u <;> simp_all [Value.type, bit]

private theorem detects (f : Form s t p) (g : Form s t q) (h : Refines s t p q) : p = q := by
  induction f generalizing q with
  | ret =>
    obtain ⟨_,rfl⟩ := at_end g
    have result := h (.pure .unit) .pure _ _ .ret
    cases result
    rfl
  | @send ty _ _ _ v hv f ih =>
    cases g with
    | ret => have k := shorter f; simp only [length, depth] at k; omega
    | @send _ _ _ _ u hu _ =>
      obtain ⟨z,w,a,test,play⟩ := sample f
      have eq := output_inv (h (.seq (.recv ty) z) (.seq .recv test) _ _ (output (bit v) play))
      have same := same_value (hu.trans hv.symm) eq.1
      subst u
      congr 1
      apply ih (by assumption)
      intro y hy w a play
      exact (output_inv (h (.seq (.recv ty) y) (.seq .recv hy) _ _ (output (bit v) play))).2
  | tick f ih =>
    cases g with
    | ret => have k := shorter f; simp only [length, depth] at k; omega
    | tick g =>
      congr 1
      apply ih g
      intro z hz w a play
      have k := h (.seq (.send .unit) z) (.seq .send hz) _ _ (.recvNo play)
      cases k; assumption
  | ask f _ ih other =>
    cases g with
    | ret => have k := shorter f; simp only [length, depth] at k; omega
    | ask y n =>
      congr 1
      · apply ih y
        intro z hz w a play
        have k := h (.seq (.send (.bool true)) z) (.seq .send hz) _ _ (.recvYes play)
        cases k; assumption
      · apply other n
        intro z hz w a play
        have k := h (.seq (.send (.bool false)) z) (.seq .send hz) _ _ (.recvNo play)
        cases k; assumption
  | close f ih =>
    cases g with
    | ret => have k := shorter f; simp only [length, depth] at k; omega
    | close g =>
      congr 1
      apply ih g
      intro z hz w a play
      have k := h (.seq .close z) (.seq .close hz) _ _ (.close play)
      cases k; assumption

/-- At a common resource-free cut, even one-way inclusion against all
    straight-line peers implies the full endpoint equation. -/
theorem peer_iff (left : Typed p ⟨[],s⟩ out) (right : Typed q ⟨[],s⟩ out) :
    Law p q ↔ Refines s out.state.session p q := by
  constructor
  · intro eq z _ w a play
    rwa [← same_wire eq]
  intro tests
  obtain ⟨p',lp,fp⟩ := expose left rfl
  obtain ⟨q',lq,fq⟩ := expose right rfl
  have eq : p' = q' := detects fp fq (by unfold Refines at *; rwa [← same_wire lp, ← same_wire lq])
  subst q'
  exact .trans lp (.symm lq)


/-- A peer sees no local releases. This projection is for observation
    only. It cannot replace a program running against the actual owner. -/
def strip : Program → Program
  | .pure v => .pure v
  | .seq (.release _) p => strip p
  | .seq a p => .seq a (strip p)
  | .receive p q => .receive (strip p) (strip q)

theorem strip_typed (h : Typed p s out) :
    Typed (strip p) ⟨[],s.session⟩ ⟨out.type,⟨[],out.state.session⟩⟩ := by
  induction h with
  | pure => exact .pure
  | seq valid _ ih =>
    cases valid with
    | release => exact ih
    | send => exact .seq .send ih
    | recv => exact .seq .recv ih
    | close => exact .seq .close ih
  | receive valid _ _ y n => cases valid; exact .receive .recv y n

theorem strip_wire (p : Program) : wire (strip p) = wire p := by
  induction p with
  | pure => rfl
  | seq a p ih => cases a <;> simp only [strip, wire, ih]
  | receive _ _ y n => simp only [strip, wire, y, n]

theorem peer_projection (left : Typed p s out) (right : Typed q s out) :
    Law (strip p) (strip q) ↔ Refines s.session out.state.session p q := by
  rw [peer_iff (strip_typed left) (strip_typed right)]
  simp only [Refines, strip_wire]

/-- Allowing the peer to branch on replies, own resources and return its
    own value yields the same test equivalence. -/
theorem all_peers (left : Typed p s out) (right : Typed q s out) :
    Refines s.session out.state.session p q ↔
      ∀ z t y, Typed z t y → t.session = s.session.map Session.dual →
        y.state.session = out.state.session.map Session.dual →
        ∀ w a b, Joint (wire p) (wire z) w a b ↔ Joint (wire q) (wire z) w a b := by
  constructor
  · intro h z t y _ _ _ w a b
    have eq := same_wire ((peer_projection left right).mpr h)
    rw [strip_wire, strip_wire] at eq
    rw [eq]
  · intro h z probe w a play
    exact (h (embed z) _ _ probe rfl rfl w a .unit).mp play

/-- A distinguishing peer produces two different actual exchanges. The
    two trials use the same input ledgers, each from its own initial cut. -/
theorem experiment (left : check p s = some out) (right : check q s = some out)
    (diff : ¬ Law (strip p) (strip q))
    (loans loans' : Lifetime.Loans) (l l' : Lifetime.State)
    (idle : l.live = []) (idle' : l'.live = []) (fresh : EndpointBehavior.Fresh s l) :
    let t : State := ⟨[],s.session.map Session.dual⟩
    let y : Result := ⟨.unit,⟨[],out.state.session.map Session.dual⟩⟩
    ∃ z w a w' a', Probe s.session out.state.session z ∧ (w,a) ≠ (w',a') ∧
      Joint (wire p) (wire (embed z)) w a .unit ∧
      Joint (wire q) (wire (embed z)) w' a' .unit ∧
      Plays loans p s l out w a ∧ Plays loans' (embed z) t l' y (dualWord w) .unit ∧
      Plays loans q s l out w' a' ∧ Plays loans' (embed z) t l' y (dualWord w') .unit := by
  intro t y
  obtain ⟨wf,tp⟩ := check_iff.mp left
  have bad : ¬ Refines s.session out.state.session p q := mt (peer_projection tp (check_iff.mp right).2).mpr diff
  simp only [Refines, Classical.not_forall] at bad
  obtain ⟨z,ok,w,a,play,refused⟩ := bad
  have accepted : check (embed z) t = some y := check_iff.mpr ⟨List.nodup_nil,ok⟩
  have split : Apart s t := by simp [Apart,t]
  have unused : EndpointBehavior.Fresh t l' := by simp [EndpointBehavior.Fresh,t]
  obtain ⟨_,w',a',b,joint,r1,r2⟩ :=
    exchange right accepted rfl rfl split loans loans' l l' idle idle' fresh unused
  have unit : b.type = .unit := r2.1
  have eq : b = .unit := by cases b <;> first | rfl | cases unit
  subst b
  obtain ⟨pa,pb⟩ := SessionTrace.joint_paths.mp play
  refine ⟨z,w,a,w',a',ok,?_,play,joint,realize loans tp pa wf idle fresh,
    realize loans' ok pb List.nodup_nil idle' unused,r1,r2⟩
  rintro eq
  cases eq
  exact refused joint

def releaseBoth (a b : Sequence.Resource) (p : Program) : Program :=
  .seq (.release a) (.seq (.release b) p)

/-- Even all peer exchanges together fail to determine release order. -/
theorem private_order (a b : Sequence.Resource) (ne : a ≠ b)
    (body : Typed p ⟨[],session⟩ out) :
    let s : State := ⟨[a,b],session⟩
    check (releaseBoth a b p) s = some out ∧ check (releaseBoth b a p) s = some out ∧
    Refines session out.state.session (releaseBoth a b p) (releaseBoth b a p) ∧
    ¬ Law (releaseBoth a b p) (releaseBoth b a p) := by
  intro s
  have wf : s.WF := by simp [s,State.WF,ne]
  refine ⟨check_iff.mpr ⟨wf,?_⟩,check_iff.mpr ⟨wf,?_⟩,?_,?_⟩
  · exact .seq (.release (by simp)) (.seq (.release (by simp)) (by simpa using body))
  · exact .seq (.release (by simp)) (.seq (.release (by simp [ne])) (by simpa [ne] using body))
  · exact fun _ _ _ _ h => h
  · intro eq
    have f := EndpointBehavior.same_frontier (Theory.complete.mp eq)
    cases f
    exact ne rfl

end Koto.Branch.Pair
