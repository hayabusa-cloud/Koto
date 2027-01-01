import Proof.KernelJointInspect

/-! A cut has one clock, one owner and two typed views of the private
    computation. The raw answer relation can include refused inputs. -/
namespace Koto.Kernel.Joint
open Sequence (State Resource)
open Installed (Slots observe)
open Relational (Match Labels History)

variable {V U W : Type}

structure Gates (I : Signature V U) (ambient : W → Prop) (R : V → U → Prop)
    (g : Gate V W) (f : Gate U W) : Prop where
  world : ∀ w u, ambient w → g.extendsTo w u = f.extendsTo w u
  extend : ∀ w u, ambient w → g.extendsTo w u = true → ambient u
  decision : ∀ w o a b x y, ambient w → I.input o (a,b) → R x y →
    g.permits w o a x = f.permits w o b y
  answer : ∀ w o a b x y, ambient w → I.input o (a,b) → R x y →
    g.permits w o a x = true → I.answer o (x,y)

inductive Focuses (I : Signature V U) (Z : Port (V × U)) (s : State) : Focus V → Focus U → Prop where
  | active : Terms I [] Z.effects s p q Z.result Z.finish → Focuses I Z s (.active p) (.active q)
  | parked : I.input o (a,b) → Z.effects o s → Stacks I ⟨d,I.answer o,s⟩ ks js Z →
      Focuses I Z s (.parked o a ks) (.parked o b js)

inductive Cut (I : Signature V U) (ambient : W → Prop) (slots : Slots)
    (loans : Lifetime.Loans) (initial : List Resource) (Z : Port (V × U)) :
    Node V W → Node U W → Prop where
  | atCut {t : Clock W} : ambient t.world → Physical slots loans initial s h → Focuses I Z s p q →
      Cut I ambient slots loans initial Z ⟨p,t,h⟩ ⟨q,t,h⟩

variable {I : Signature V U} {P : Program V} {Q : Program U}
  {ambient : W → Prop} {R : V → U → Prop} {g : Gate V W} {f : Gate U W}
  {slots : Slots} {loans : Lifetime.Loans} {initial : List Resource} {Z : Port (V × U)}

theorem Cut.project (ok : Cut I ambient slots loans initial Z m n) :
    Safe I.first ambient slots loans initial (fst.port Z) m ∧
    Safe I.second ambient slots loans initial (snd.port Z) n := by
  cases ok with
  | atCut world phys pos =>
    refine ⟨⟨world,_,phys,?_⟩,⟨world,_,phys,?_⟩⟩
    all_goals
      cases pos with
      | active h => first | exact h.project.1 | exact h.project.2
      | parked arg row k =>
        first | exact ⟨⟨_,arg⟩,row,k.holes.1⟩ | exact ⟨⟨_,arg⟩,row,k.holes.2⟩

private theorem enter (phys : Physical slots loans initial s h) (start : Entry word s u p) :
    Physical slots loans initial u h := by
  cases start with
  | same => exact phys
  | turn => exact ⟨phys.wf,phys.schema,phys.held,phys.owned,phys.partition,phys.safe,phys.valid⟩

private theorem poll {t : Clock W} (env : Definitions word I P Q) (world : ambient t.world)
    (phys : Physical slots loans initial s h)
    (body : Terms I [] Z.effects s p q Z.result Z.finish) (a : Sequence.Action) (r : Branch.Reply) :
    Match (Cut I ambient slots loans initial Z)
      (advance P g loans ⟨.active p,t,h⟩ (.io (.poll a r)))
      (advance Q f loans ⟨.active q,t,h⟩ (.io (.poll a r))) := by
  have law := inspection env body
  simp only [advance]
  generalize inspect P p = x, inspect Q q = y at *
  cases law with
  | @action _ b _ _ _ act k =>
    by_cases eq : a = b
    · subst b
      cases obs : observe loans h (.poll a r) with
      | none => simp [guard]; exact .none
      | some j =>
        rcases r with ⟨⟨progress,ctrl⟩,v⟩
        by_cases done : ctrl = .ok
        · subst ctrl
          simp [guard,deliver]
          exact .both (.atCut world (phys.commit act obs)
            (.active (k.plug (.ret (.lit (env.reply _ _))))))
        · simp [observe,done] at obs
          subst j
          simp [guard,deliver,done]
          exact .both (.atCut world phys (.active body))
    · simp [guard,eq,Option.bind]
      exact .none
  | _ => exact .none

private theorem resume (gates : Gates I ambient R g f)
    (world : ambient w) (phys : Physical slots loans initial s h)
    (arg : I.input o (a,b)) (k : Stacks I ⟨d,I.answer o,s⟩ ks js Z) (raw : R x y)
    (n token credit : Nat) (u : W) :
    Match (Cut I ambient slots loans initial Z)
      (advance P g loans ⟨.parked o a ks,⟨w,n,credit⟩,h⟩ (.resume token u x))
      (advance Q f loans ⟨.parked o b js,⟨w,n,credit⟩,h⟩ (.resume token u y)) := by
  cases credit with
  | zero => exact .none
  | succ =>
    simp [advance,guard,← gates.world w u world]
    by_cases ext : g.extendsTo w u = true
    · have next := gates.extend _ _ world ext
      simp [ext,← gates.decision _ _ _ _ _ _ next arg raw]
      split
      · rename_i ok
        have answer := gates.answer _ _ _ _ _ _ next arg raw ok.2
        exact .both (.atCut next phys (.active (k.plug (.ret (.lit answer)))))
      · exact .none
    · simp [ext]
      exact .none

theorem step (env : Definitions word I P Q) (gates : Gates I ambient R g f)
    (cut : Cut I ambient slots loans initial Z m n) (event : Labels R l r) :
    Match (Cut I ambient slots loans initial Z) (advance P g loans m l) (advance Q f loans n r) := by
  cases cut with
  | @atCut _ h _ _ _ world phys pos =>
    cases event with
    | @io e =>
      cases e with
      | host e =>
        cases obs : observe loans h (.host e) with
        | none => simp [advance,obs]; exact .none
        | some => simp [advance,obs]; exact .both (.atCut world (phys.host obs) pos)
      | poll a r =>
        cases pos with
        | active h => exact poll env world phys h a r
        | parked => exact .none
    | silent | save =>
      cases pos with
      | parked => exact .none
      | @active p q body =>
        have law := inspection env body
        simp only [advance]
        generalize inspect P p = x, inspect Q q = y at *
        cases law with
        | next start _ h => first | exact .none | exact .both (.atCut world (enter phys start) (.active h))
        | save arg row k => first | exact .none | exact .both (.atCut world phys (.parked arg row k))
        | _ => exact .none
    | resume raw =>
      cases pos with
      | active => exact .none
      | parked arg _ k => exact resume gates world phys arg k raw _ _ _ _

private theorem strengthen {S T : V → U → Prop} (h : Match S x y)
    (lift : ∀ a b, S a b → T a b) : Match T x y := by
  cases h with
  | none => exact .none
  | both ok => exact .both (lift _ _ ok)

/-- Either both interpreters refuse the schedule or both produce genuine
    source runs to a new typed cut. The invariant applies again there. -/
theorem execution (env : Definitions word I P Q) (gates : Gates I ambient R g f)
    (cut : Cut I ambient slots loans initial Z m n) (events : History R ls rs) :
    Match (fun x y => Cut I ambient slots loans initial Z x y ∧
      Run P g loans m ls x ∧ Run Q f loans n rs y)
      (execute P g loans m ls) (execute Q f loans n rs) := by
  induction events generalizing m n with
  | nil => exact .both ⟨cut,.nil,.nil⟩
  | @cons l r _ _ pair _ ih =>
    have law := step env gates cut pair
    simp only [execute]
    generalize el : advance P g loans m l = a, er : advance Q f loans n r = b at *
    cases law with
    | none => exact .none
    | both next =>
      have left := (advance_iff cut.project.1).mp el
      have right := (advance_iff cut.project.2).mp er
      exact strengthen (ih next) fun _ _ proof =>
        ⟨proof.1,.cons left proof.2.1,.cons right proof.2.2⟩

end Koto.Kernel.Joint
