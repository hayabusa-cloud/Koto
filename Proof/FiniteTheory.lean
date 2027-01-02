import Proof.SurfaceExecution
import Proof.SurfaceTyping

/-! A presentation of the finite endpoint theory. The read itself is
    observable even when its two continuations agree. -/
namespace Koto.Branch.Theory

open Sequence (Value Action State Result)
open EndpointBehavior (choose normal observe normal_iff_tests Fresh physical_iff)

structure Algebra (α : Type) where
  ret : Value → α
  step : Action → α → α
  read : α → α → α
  discard : ∀ x, read x x = step (.recv .bool) x

def fold (a : Algebra α) : Program → α
  | .pure v => a.ret v
  | .seq op p => a.step op (fold a p)
  | .receive p q => a.read (fold a p) (fold a q)

theorem unique (a : Algebra α) (h : Program → α)
    (ret : ∀ v, h (.pure v) = a.ret v)
    (step : ∀ op p, h (.seq op p) = a.step op (h p))
    (read : ∀ p q, h (.receive p q) = a.read (h p) (h q)) : h = fold a := by
  funext p
  induction p <;> simp_all [fold]

inductive Law : Program → Program → Prop where
  | refl : Law p p
  | symm : Law p q → Law q p
  | trans : Law p q → Law q r → Law p r
  | seq : Law p q → Law (.seq op p) (.seq op q)
  | receive : Law p q → Law r s → Law (.receive p r) (.receive q s)
  | discard : Law (.receive p p) (.seq (.recv .bool) p)

theorem Law.sound (eq : Law p q) (a : Algebra α) : fold a p = fold a q := by
  induction eq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | seq _ ih => exact congrArg (a.step _) ih
  | receive _ _ left right => simp only [fold, left, right]
  | discard => exact a.discard _

theorem derive (p : Program) : Law p (normal p) := by
  induction p with
  | pure => exact .refl
  | seq _ _ ih => exact .seq ih
  | receive p q left right =>
    refine .trans (.receive left right) ?_
    simp only [normal, choose]
    split
    next eq => rw [eq]; exact .discard
    next => exact .refl

def canonical : Algebra Program :=
  ⟨.pure, .seq, choose, fun x => by simp [choose]⟩

theorem canonical_fold : normal = fold canonical :=
  unique canonical normal (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem complete : Law p q ↔ normal p = normal q := by
  constructor
  · intro eq
    rw [canonical_fold]
    exact eq.sound canonical
  · intro eq
    exact (derive p).trans (eq ▸ (derive q).symm : Law (normal p) q)

theorem all_models : (∀ (α : Type) (a : Algebra α), fold a p = fold a q) ↔ Law p q := by
  refine ⟨fun eq => complete.mpr ?_, fun eq _ a => eq.sound a⟩
  rw [canonical_fold]
  exact eq _ canonical

theorem idempotent (p : Program) : normal (normal p) = normal p :=
  (complete.mp (derive p)).symm

theorem Law.bind (eq : Law p q) {f g : Value → Program} (body : ∀ v, Law (f v) (g v)) :
    Law (HandlerCut.bind p f) (HandlerCut.bind q g) := by
  have left : Law (HandlerCut.bind p f) (HandlerCut.bind q f) := by
    induction eq with
    | refl => exact .refl
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
    | seq _ ih => exact .seq ih
    | receive _ _ a b => exact .receive a b
    | discard => exact .discard
  apply left.trans
  clear left eq
  induction q with
  | pure v => exact body v
  | seq _ _ ih => exact .seq ih
  | receive _ _ a b => exact .receive a b

/-- The equations characterize entire owner histories, including wait
    observations and settlement events at a cut with outstanding loans. -/
theorem full (typed : Typed p s out) (wf : s.WF) (fresh : Fresh s life) :
    Law p q ↔ HandlerCut.Equivalent loans s life p q :=
  complete.trans (physical_iff typed wf fresh).symm

open Surface (Specializes EnvModels)

/-- Evaluate definitions after closing and retain the same checked
    judgment at the canonical tree. -/
theorem close (typed : Surface.Typed forbidden ctx src s out) (env : EnvModels names ctx) :
    ∃ p, Surface.specialize src names = some p ∧ Typed (normal p) s out ∧
      Surface.inspect src names = some (HandlerCut.frontier (normal p)) ∧ Law p (normal p) := by
  obtain ⟨p, sp⟩ := typed.specializable env
  refine ⟨p, Surface.specialize_complete sp, infer_sound ?_, ?_, derive p⟩
  · rw [EndpointBehavior.infer_normal]
    exact infer_complete (typed.specializes env sp)
  · rw [sp.inspect_eq, ← EndpointBehavior.same_frontier (complete.mp (derive p))]

theorem closed_full (t : Surface.Typed forbidden ctx src s out) (env : EnvModels names ctx)
    (left : Specializes src names p) (right : Specializes dst other q)
    (wf : s.WF) (fresh : Fresh s life) (loans : Lifetime.Loans) :
    Law p q ↔ ∀ es f after ledger,
      Surface.Observes loans ⟨src,names,s⟩ life es f after ledger ↔
      Surface.Observes loans ⟨dst,other,s⟩ life es f after ledger :=
  complete.trans (Surface.equivalent_iff left right (t.specializes env left) wf fresh).symm

end Koto.Branch.Theory

namespace Koto.Branch.Theory.Inputs

open Sequence (Session State Result)
open EndpointBehavior (observe)

def inputs : Nat → Session
  | 0 => .end
  | n + 1 => .recv .bool (inputs n)

def start (n : Nat) : State := ⟨[], some (inputs n)⟩
def done : Result := ⟨.bool, ⟨[], none⟩⟩

/-- An arbitrary Boolean function on exactly n received bits. -/
def tree : Nat → (List Bool → Bool) → Program
  | 0, f => .seq .close (.pure (.bool (f [])))
  | n + 1, f => .receive (tree n (fun w => f (true :: w))) (tree n (fun w => f (false :: w)))

theorem typed (n : Nat) (f : List Bool → Bool) : Typed (tree n f) (start n) done := by
  induction n generalizing f with
  | zero => exact .seq .close .pure
  | succ n ih => exact .receive .recv (ih _) (ih _)

theorem answer (f : List Bool → Bool) (w : List Bool) :
    observe (tree w.length f) (w ++ [false]) = .returned (.bool (f w)) := by
  induction w generalizing f with
  | nil => rfl
  | cons bit w ih => cases bit <;> exact ih (fun v => f (_ :: v))

theorem result {p} (t : Typed p ⟨[], none⟩ done) : ∃ b, p = .pure (.bool b) := by
  generalize hx : done = out at t
  cases t with
  | @pure v => cases v <;> simp_all [done, Sequence.Value.type]
  | seq a _ => cases a with | release h => cases h
  | receive a _ _ => cases a

/-- Every implementation of this interface has a truth function, including
    implementations which discard some inputs. -/
theorem represent (t : Typed p (start n) done) : ∃ f, Law p (tree n f) := by
  induction n generalizing p with
  | zero =>
    generalize hx : done = out at t
    cases t with
    | pure => exact absurd (congrArg (fun o => o.state.session) hx) (by simp [done,start])
    | seq a rest =>
      subst out
      cases a with
      | release h => cases h
      | close =>
        obtain ⟨v, rfl⟩ := result rest
        exact ⟨fun _ => v, .refl⟩
    | receive a _ _ => cases a
  | succ n ih =>
    generalize hx : done = out at t
    cases t with
    | pure => exact absurd (congrArg (fun o => o.state.session) hx) (by simp [done,start])
    | seq a rest =>
      subst out
      cases a with
      | release h => cases h
      | recv =>
        obtain ⟨f, law⟩ := ih rest
        exact ⟨fun w => f w.tail, .trans (.seq law) (.symm .discard)⟩
    | receive a y z =>
      subst out
      cases a
      obtain ⟨f, left⟩ := ih y
      obtain ⟨g, right⟩ := ih z
      exact ⟨fun w => match w with | true :: v => f v | _ => g w.tail, .receive left right⟩

theorem extensional (n : Nat) (f g : List Bool → Bool)
    (eq : ∀ w : List Bool, w.length = n → f w = g w) : tree n f = tree n g := by
  induction n generalizing f g with
  | zero => rw [tree, tree, eq [] rfl]
  | succ n ih =>
    rw [tree, tree]
    exact congr (congrArg Program.receive (ih _ _ (fun w h => eq (true :: w) (by simp [h]))))
      (ih _ _ (fun w h => eq (false :: w) (by simp [h])))

/-- A test supplies n successful reads, then acknowledges close. -/
def Covers (n : Nat) (admit : List Bool → Prop) : Prop :=
  ∀ p q, Typed p (start n) done → Typed q (start n) done →
    (∀ w : List Bool, w.length = n → admit w →
      observe p (w ++ [false]) = observe q (w ++ [false])) → Law p q

theorem covers_iff (n : Nat) (admit : List Bool → Prop) :
    Covers n admit ↔ ∀ w : List Bool, w.length = n → admit w := by
  constructor
  · intro tests missing len
    apply Classical.byContradiction
    intro absent
    let f := fun w : List Bool => decide (w = missing)
    let g := fun _ : List Bool => false
    have law := tests _ _ (typed n f) (typed n g) (by
      intro w hw ok
      have ne : w ≠ missing := fun eq => absent (eq ▸ ok)
      rw [← hw, answer, answer]
      simp [f, g, ne])
    have eq := EndpointBehavior.normal_iff_tests.mp (complete.mp law) (missing ++ [false])
    rw [← len, answer, answer] at eq
    simp [f, g] at eq
  · intro all p q tp tq same
    obtain ⟨f, left⟩ := represent tp
    obtain ⟨g, right⟩ := represent tq
    have eq : tree n f = tree n g := by
      apply extensional
      intro w len
      have a := EndpointBehavior.normal_iff_tests.mp (complete.mp left) (w ++ [false])
      have b := EndpointBehavior.normal_iff_tests.mp (complete.mp right) (w ++ [false])
      have e := a.symm.trans ((same w len (all w len)).trans b)
      rw [← len, answer, answer] at e
      simpa using e
    rw [eq] at left
    exact left.trans right.symm

end Koto.Branch.Theory.Inputs

namespace Koto.Branch.Theory
open HandlerCut (Frontier frontier)
open EndpointBehavior (normal normal_iff_tests observe next Fresh)
open BranchExecution (Event)

/-- The observer requests replies and inspects the current offer or
    return. Owner events and both final inventories are hidden. -/
def Visible (loans : Lifetime.Loans) (s : Sequence.State) (life : Lifetime.State)
    (p : Program) (rs : List Reply) (f : Frontier) :=
  ∃ es after ledger, es.flatMap Event.replies = rs ∧
    HandlerCut.Observes loans ⟨⟨p,s⟩,life⟩ es f after ledger

def ack (b : Bool) : Reply := ⟨⟨0,.ok⟩,b⟩

/-- For unequal trees, prefer false whenever it preserves the difference.
    A true reply can be necessary even if one endpoint discards the bit. -/
def test : Nat → Program → Program → List Bool
  | 0, _, _ => []
  | k+1, p, q =>
    if frontier p = frontier q then
      let b := decide (normal (next p false) = normal (next q false))
      b :: test k (next p b) (next q b)
    else []

theorem test_length (n : Nat) (p q : Program) : (test n p q).length ≤ n := by
  induction n generalizing p q with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [test]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

private theorem choice (same : frontier p = frontier q) (ne : normal p ≠ normal q) :
    let b := decide (normal (next p false) = normal (next q false))
    normal (next p b) ≠ normal (next q b) := by
  dsimp only
  by_cases h : normal (next p false) = normal (next q false)
  · rw [decide_eq_true h]
    intro yes
    apply ne
    apply normal_iff_tests.mpr
    intro bs
    cases bs with
    | nil => exact same
    | cons b bs => cases b with
      | false => exact normal_iff_tests.mp h bs
      | true => exact normal_iff_tests.mp yes bs
  · rw [decide_eq_false h]
    exact h

/-- The replies follow identical actions and stop at the first difference.
    This part of the argument is independent of what a host can observe. -/
inductive Difference : Program → Program → List Bool → Prop where
  | here : frontier p ≠ frontier q → Difference p q []
  | step : frontier p = .offered a → frontier q = .offered a →
      Difference (next p b) (next q b) bs → Difference p q (b :: bs)

theorem first_difference (ne : normal p ≠ normal q) (bound : p.depth ≤ n) :
    Difference p q (test n p q) := by
  induction n generalizing p q with
  | zero =>
    apply Difference.here
    obtain ⟨v,rfl⟩ := Program.depth_zero.mp (Nat.eq_zero_of_le_zero bound)
    intro eq
    cases q <;> cases eq
    exact ne rfl
  | succ n ih =>
    rw [test]
    split
    next same =>
      let b := decide (normal (next p false) = normal (next q false))
      have diff := choice same ne
      cases h : frontier p with
      | returned v =>
        have e := same.symm.trans h
        cases p <;> cases h
        cases q <;> cases e
        exact False.elim (ne rfl)
      | offered a =>
        have smaller : (next p b).depth ≤ n := by
          cases p <;> cases h
          · simpa [Program.depth,next] using bound
          · rw [Program.depth] at bound
            simp only [next]; split <;> omega
        exact .step h (same.symm.trans h) (ih diff smaller)
    next different => exact .here different

private theorem Difference.reaches (d : Difference p q bs) (loans : Lifetime.Loans)
    (typed : Typed p s out) (wf : s.WF) (fresh : Fresh s life) (empty : life.live = []) :
    Visible loans s life p (bs.map ack) (observe p bs) ∧ observe p bs ≠ observe q bs := by
  induction d generalizing s life with
  | here ne => exact ⟨⟨[],_,_,rfl,_,.nil,rfl⟩,ne⟩
  | @step _ a _ b _ h _ _ ih =>
    obtain ⟨_,valid,tails⟩ := EndpointBehavior.typed_offer typed h
    obtain ⟨_,flow,idle,unused⟩ := EndpointBehavior.free_commit valid wf empty fresh loans
    obtain ⟨⟨es,_,_,inputs,_,run,last⟩,sep⟩ :=
      ih (tails b) (valid.preserves_wf wf) unused idle
    exact ⟨⟨.poll a (ack b)::es,_,_,congrArg (ack b :: ·) inputs,_,
      .cons (EndpointBehavior.commit h valid flow) run,last⟩,sep⟩

private theorem replay (h : Run c rs d) (eq : rs = bits.map ack) :
    observe c.program bits = frontier d.program := by
  induction h generalizing bits with
  | nil => cases bits <;> cases eq; rfl
  | cons step _ ih =>
    cases bits with
    | nil => cases eq
    | cons b bits =>
      obtain ⟨first,rest⟩ := List.cons.inj eq
      subst_vars
      cases step with
      | commit => exact ih rfl
      | receive => cases b <;> exact ih rfl
      | wait _ bad => exact False.elim (bad rfl)

private theorem append (a : BranchExecution.Run l x es y) (b : BranchExecution.Run l y fs z) :
    BranchExecution.Run l x (es ++ fs) z := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

/-- The computed test has a legal realization after the owner drains.
    Its endpoint observation cannot be matched by any hidden history. -/
theorem separate (loans : Lifetime.Loans) (typed : Typed p s out) (wf : s.WF)
    (fresh : Fresh s life) (different : ¬ Law p q) :
    let bs := test p.depth p q
    Visible loans s life p (bs.map ack) (observe p bs) ∧
      ¬ Visible loans s life q (bs.map ack) (observe p bs) := by
  obtain ⟨pre,clean,retired,_,live,drain⟩ := EndpointBehavior.drain_keys life.live life s
  have idle : clean.live = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [live])
  have silent : pre.flatMap Event.replies = [] := by
    have run := (drain loans (.pure .unit)).source_run
    generalize pre.flatMap Event.replies = rs at run ⊢
    cases run with
    | nil => rfl
    | cons step _ =>
      cases step with
      | wait active _ => exact False.elim (active _ rfl)
  have unused : Fresh s clean := fun r h => retired ▸ fresh r h
  obtain ⟨⟨es,_,_,inputs,_,run,last⟩,diff⟩ :=
    (first_difference (mt complete.mpr different) (Nat.le_refl _)).reaches loans typed wf unused idle
  refine ⟨⟨pre ++ es,_,_,?_,_,append (drain loans p) run,last⟩,?_⟩
  · rw [List.flatMap_append, silent, List.nil_append, inputs]
  · rintro ⟨_,_,_,replies,_,other,answer⟩
    exact diff (answer.symm.trans (replay other.source_run replies).symm)

theorem visible_iff (loans : Lifetime.Loans) (typed : Typed p s out) (wf : s.WF)
    (fresh : Fresh s life) :
    Law p q ↔ ∀ rs f, Visible loans s life p rs f ↔ Visible loans s life q rs f := by
  constructor
  · intro eq rs f
    have same := (full (loans := loans) typed wf fresh).mp eq
    unfold Visible
    exact exists_congr fun es => exists_congr fun s => exists_congr fun l =>
      and_congr_right fun _ => same es f s l
  · intro same
    by_cases h : Law p q
    · exact h
    · obtain ⟨yes,no⟩ := separate loans typed wf fresh h
      exact False.elim (no ((same _ _).mp yes))

end Koto.Branch.Theory
