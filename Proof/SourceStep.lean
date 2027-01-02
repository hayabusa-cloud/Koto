import Proof.KernelExecute

/-! Compatible closure on the administrative source. A redex is selected
    by a syntactic decomposition, independently of the executable inspector.
    The outer evaluation context is unrestricted. The inner context of a
    capture must be transparent to this particular operation. -/
namespace Koto.SourceStep
open Kernel
open Installed (Slots observe)
open Sequence (Resource Action)
variable {V W : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {I : Interface V} {Z : Port V} {ambient : W → Prop} {slots : Slots}
  {initial : List Resource}

def Passes (P : Program V) (o : Op) (ks : Stack V) :=
  ∀ h, Frame.handler h ∈ ks → (P.handler h).lookup o = none

def Request (P : Program V) (p : Term V) (o : Op) (v : V) (ks : Stack V) :=
  ∃ a : Atom V, p = plug ks (.perform o a) ∧ a.read = some v ∧ Passes P o ks

theorem request_iff : Request P p o v ks ↔ Exposed P p o v ks := by
  constructor
  · rintro ⟨a,rfl,read,pass⟩
    induction ks with
    | nil => exact .perform read
    | cons f ks ih =>
      have inner := ih (fun i mem => pass i (.tail _ mem))
      cases f with
      | bind => exact .bind inner
      | handler => exact .forward inner (pass _ (.head _))
  · intro h
    induction h with
    | perform r => exact ⟨_,rfl,r,by simp [Passes]⟩
    | bind _ ih =>
      obtain ⟨a,rfl,r,t⟩ := ih
      exact ⟨a,rfl,r,by simpa [Passes] using t⟩
    | forward _ skip ih =>
      obtain ⟨a,rfl,r,t⟩ := ih
      refine ⟨a,rfl,r,?_⟩
      intro i mem
      rcases List.mem_cons.mp mem with eq | later
      · cases eq; exact skip
      · exact t i later

theorem offer_iff {p : Term V} : p = plug ks (.action a) ↔ Offer p a ks := by
  constructor
  · rintro rfl
    induction ks with
    | nil => exact .action
    | cons f _ ih => cases f; exact .bind ih; exact .handle ih
  · intro h
    induction h <;> simp_all [plug]

/-- No typing premise, fuel or success check on a compiled term. -/
inductive Head (P : Program V) : Term V → Term V → Prop where
  | beta : a.read = some v → Head P (.bind (.ret a) k) (k.sub (single v))
  | branch : a.read = some v → Head P (.branch b a p q) (if b v then p else q)
  | finish : a.read = some v →
      Head P (.handle h (.ret a)) ((P.handler h).onReturn.sub (single v))
  | catchOp : Request P p o v js → (P.handler h).lookup o = some (m,c) →
      Head P (.handle h p) ((c.sub (single v)).fill (capture m h js))
  | call : a.read = some v → Head P (.call f a) ((P.code (f v)).sub (single v))
  | eval : xs.close e = some z → RecursiveFunctions.Step z f →
      Head P (.runPure e xs) (.eval f)
  | result : xs.close e = some z → RecursiveFunctions.Value z →
      Head P (.runPure e xs) (.ret (.lit (P.pureValue z)))

def Reduce (P : Program V) (p q : Term V) :=
  ∃ ks a b, p = plug ks a ∧ Head P a b ∧ q = plug ks b

theorem Head.step (h : Head P p q) : Step P p q := by
  cases h with
  | beta r => exact .beta r
  | branch r => exact .branch r
  | finish r => exact .finish r
  | catchOp r hit => exact .capture (request_iff.mp r) hit
  | call r => exact .call r
  | eval r act => exact .runPure r act
  | result r val => exact .pureValue r val

theorem reduce_iff : Reduce P p q ↔ Step P p q := by
  constructor
  · rintro ⟨ks,a,b,rfl,h,rfl⟩
    induction ks with
    | nil => exact h.step
    | cons f _ ih => cases f; exact .bind ih; exact .handle ih
  · intro h
    induction h with
    | bind _ ih =>
      obtain ⟨ks,a,b,rfl,m,rfl⟩ := ih
      exact ⟨.bind _ :: ks,a,b,rfl,m,rfl⟩
    | handle _ ih =>
      obtain ⟨ks,a,b,rfl,m,rfl⟩ := ih
      exact ⟨.handler _ :: ks,a,b,rfl,m,rfl⟩
    | beta r => exact ⟨[],_,_,rfl,.beta r,rfl⟩
    | branch r => exact ⟨[],_,_,rfl,.branch r,rfl⟩
    | finish r => exact ⟨[],_,_,rfl,.finish r,rfl⟩
    | capture r hit => exact ⟨[],_,_,rfl,.catchOp (request_iff.mpr r) hit,rfl⟩
    | call r => exact ⟨[],_,_,rfl,.call r,rfl⟩
    | runPure r act => exact ⟨[],_,_,rfl,.eval r act,rfl⟩
    | pureValue r val => exact ⟨[],_,_,rfl,.result r val,rfl⟩

/-- A reply commits its action exactly at ok. Other controls retain the
    original context, including the action itself. Host events can also
    occur between saving and resuming. -/
inductive Transition (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → Label V W → Node V W → Prop where
  | contract : Reduce P p q →
      Transition P g loans ⟨.active p,t,h⟩ .silent ⟨.active q,t,h⟩
  | suspend : Request P p o a ks →
      Transition P g loans ⟨.active p,t,h⟩ .save ⟨.parked o a ks,t,h⟩
  | resume : g.extendsTo w u = true → g.permits u o a v = true →
      Transition P g loans ⟨.parked o a ks,⟨w,n,k+1⟩,h⟩ (.resume n u v)
        ⟨.active (plug ks (.ret (.lit v))),⟨u,n+1,k⟩,h⟩
  | host : observe loans h (.host e) = some j →
      Transition P g loans ⟨f,t,h⟩ (.io (.host e)) ⟨f,t,j⟩
  | commit : r.observation.control = .ok → observe loans h (.poll a r) = some j →
      Transition P g loans ⟨.active (plug ks (.action a)),t,h⟩ (.io (.poll a r))
        ⟨.active (plug ks (.ret (.lit (P.reply a r.value)))),t,j⟩
  | pending : r.observation.control ≠ .ok → observe loans h (.poll a r) = some j →
      Transition P g loans ⟨.active (plug ks (.action a)),t,h⟩ (.io (.poll a r))
        ⟨.active (plug ks (.action a)),t,j⟩

theorem transition_iff : Transition P g loans m l n ↔ Move P g loans m l n := by
  constructor
  · intro step
    cases step with
    | contract h => exact .reduce (reduce_iff.mp h)
    | suspend h => exact .save (request_iff.mp h)
    | resume ext pass => exact .resume ext pass
    | host obs => exact .host obs
    | @commit _ _ _ _ ks t eq obs | @pending _ _ _ _ ks t eq obs =>
      simpa [deliver,eq] using Move.poll (P := P) (g := g) (t := t) (ks := ks)
        (offer_iff.mp rfl) obs
  · intro move
    cases move with
    | reduce h => exact .contract (reduce_iff.mpr h)
    | save h => exact .suspend (request_iff.mpr h)
    | resume ext pass => exact .resume ext pass
    | host obs => exact .host obs
    | poll offer obs =>
      cases offer_iff.mpr offer
      unfold deliver
      split
      · exact .commit (by assumption) obs
      · exact .pending (by assumption) obs

inductive Steps (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → List (Label V W) → Node V W → Prop where
  | nil : Steps P g loans m [] m
  | cons : Transition P g loans m l n → Steps P g loans n ls u → Steps P g loans m (l::ls) u

theorem steps_iff : Steps P g loans m ls n ↔ Run P g loans m ls n := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons a _ ih => exact .cons (transition_iff.mp a) ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons a _ ih => exact .cons (transition_iff.mpr a) ih

theorem no_reuse (first : Transition P g loans m (.resume token w v) n)
    (tail : Steps P g loans n ls t) :
    ¬ Transition P g loans t (.resume token u a) last :=
  fun again => Run.no_reuse (transition_iff.mp first) (steps_iff.mp tail)
    (transition_iff.mp again)

/-- A suspended question keeps the actual open answer hole. In
    particular an empty answer type does not erase the session index. -/
theorem saved (checked : Checked I P) (typed : Typed I [] d s p A t)
    (r : Request P p o v ks) :
    I.input o v ∧ d o s ∧
    Typed I [I.answer o] d s (plug ks (.ret (.var 0))) A t := by
  obtain ⟨arg,row,hole⟩ := (request_iff.mp r).cut checked typed
  exact ⟨arg,row,hole.formal⟩

theorem progress (P : Program V) (typed : Typed I [] d s p A t) :
    (∃ a : Atom V, p = .ret a ∧ ∃ v, a.read = some v ∧ A v) ∨
    (∃ q, Reduce P p q) ∨ (∃ o v ks, Request P p o v ks) ∨
    (∃ a ks, p = plug ks (.action a)) := by
  cases Kernel.progress P typed with
  | done read =>
    cases typed with
    | ret arg => exact .inl ⟨_,rfl,_,read,arg.read read⟩
  | step h => exact .inr (.inl ⟨_,reduce_iff.mpr h⟩)
  | request h => exact .inr (.inr (.inl ⟨_,_,_,request_iff.mpr h⟩))
  | action h => exact .inr (.inr (.inr ⟨_,_,offer_iff.mpr h⟩))

theorem correspondence (checked : Checked I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) :
    Frontier P g loans Z m ∧
    (∀ ls n, Steps P g loans m ls n ↔ execute P g loans m ls = some n) ∧
    (∀ ls, execute P g loans m ls = none ↔ ¬ ∃ n, Steps P g loans m ls n) ∧
    ∀ ls n, Steps P g loans m ls n →
      Safe I ambient slots loans initial Z n ∧ Frontier P g loans Z n ∧
      (∀ l y, Transition P g loans n l y ↔ advance P g loans n l = some y) := by
  have exactRun : ∀ ls n, Steps P g loans m ls n ↔ execute P g loans m ls = some n :=
    fun _ _ => steps_iff.trans (execute_iff checked gate ok).symm
  refine ⟨ok.frontier,exactRun,?_,?_⟩
  · intro ls
    simp only [exactRun]
    cases execute P g loans m ls <;> simp
  · intro ls n run
    have next := (steps_iff.mp run).preserves checked gate ok
    exact ⟨next,next.frontier,fun _ _ => transition_iff.trans (advance_iff next).symm⟩

end Koto.SourceStep
