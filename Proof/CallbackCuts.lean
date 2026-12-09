import Proof.HandlerObservation

/-! Ordinary discard at a finite cut of a possibly nonreturning callback. Execute the installed frames on an unfolding or pull its observation back to a word. -/

namespace Koto.OpenHandler.Discard.Recursive
open SavedStack (Stack OpenFrame)

inductive Boundary where
  | pending | returned
  deriving DecidableEq, Repr, Inhabited

abbrev Observer (Op : Type) := List Op → Boundary → Bool

variable {Op : Type} {R : Op → Type}

/-- Only a real return enters the following computation. -/
def follow (q : Frames Op R X Y) (k : Observer Op) (w : List Op) : Boundary → Bool
  | .pending => k w .pending
  | .returned => test q fun v => k (w ++ v) .returned

/-- Pull a test through a delimiter at a finite cut of a possibly unbounded word. -/
def handleCut (deep : Bool) (h : Handler Op R X Y Z) : List Op → Observer Op → Boundary → Bool
  | [], k, .pending => k [] .pending
  | [], k, .returned => test h.onReturn fun u => k u .returned
  | a::w, k, b =>
    let saved := fun t => if deep then handleCut deep h w t b else t w b
    match h.clause a with
    | none => handleCut deep h w (fun u e => k (a::u) e) b
    | some (.stop _) => saved (fun _ _ => true) && k [] .returned
    | some (.resume _ q) => saved (follow q k)

def install : Stack (OpenFrame Op R) X Y → Observer Op → Observer Op
  | .done, k => k
  | .push (.bind q) s, k => follow q (install s k)
  | .push (.delimiter m h) s, k => fun w => handleCut (reinstalls m) h w (install s k)

/-- Every delimiter is shallow. The stack may contain arbitrary bind frames. -/
def Shallow : Stack (OpenFrame Op R) X Y → Prop
  | .done => True
  | .push (.bind _) s | .push (.delimiter .shallow _) s => Shallow s
  | .push (.delimiter .deep _) _ => False

theorem handle_return (d : Bool) (h : Handler Op R X Y Z) (w : List Op) (k : Observer Op) :
    handleCut d h w k .returned = handleWord d h w (fun v => k v .returned) := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    cases hit : h.clause a with
    | none => simp only [handleCut, handleWord, hit, ih]
    | some c => cases c <;> cases d <;> simp [handleCut, handleWord, hit, ih, follow]

theorem install_return (s : Stack (OpenFrame Op R) X Y) (k : Observer Op) (w : List Op) :
    install s k w .returned = pull s (fun v => k v .returned) w := by
  induction s generalizing w with
  | done => rfl
  | push f s ih =>
    cases f with
    | bind q => simp [install, pull, follow, ih]
    | delimiter m h => simp only [install, pull, handle_return, ih]

/-- A successful longer observation entails success at each unfinished prefix. -/
def PrefixClosed (k : Observer Op) : Prop :=
  ∀ u v b, k (u ++ v) b = true → k u .pending = true

theorem follow_false (q : Frames Op R X Y) (w : List Op) (e : Boundary) :
    follow q (fun _ _ => false) w e = false := by
  cases e <;> simp [follow, test_false]

theorem handle_false (d : Bool) (h : Handler Op R X Y Z) (w : List Op) (e : Boundary) :
    handleCut d h w (fun _ _ => false) e = false := by
  induction w with
  | nil => cases e <;> simp [handleCut, test_false]
  | cons a w ih =>
    cases hit : h.clause a with
    | none => simpa [handleCut, hit] using ih
    | some c =>
      cases c with
      | stop => simp [handleCut, hit]
      | resume r q =>
        have eq : follow q (fun _ _ => false) = fun _ _ => false :=
          funext fun u => funext fun b => follow_false q u b
        cases d <;> simp [handleCut, hit, eq, ih]

private theorem refused_extensions {k : Observer Op} (down : PrefixClosed k) (u : List Op)
    (bad : k u .pending = false) (v : List Op) (b : Boundary) : k (u ++ v) b = false := by
  cases hb : k (u ++ v) b with
  | false => rfl
  | true => simpa [bad] using down u v b hb

theorem follow_closed (q : Frames Op R X Y) {k : Observer Op} (down : PrefixClosed k) :
    PrefixClosed (follow q k) := by
  intro u v b ok
  cases b with
  | pending => exact down u v .pending ok
  | returned =>
    change k u .pending = true
    cases no : k u .pending with
    | true => rfl
    | false =>
      have eq : (fun w => k ((u ++ v) ++ w) .returned) = fun _ => false :=
        funext fun w => by simpa [List.append_assoc] using refused_extensions down u no (v ++ w) .returned
      change test q (fun w => k ((u ++ v) ++ w) .returned) = true at ok
      rw [eq, test_false] at ok
      exact ok

theorem handle_closed (d : Bool) (h : Handler Op R X Y Z) {k : Observer Op}
    (down : PrefixClosed k) : PrefixClosed (fun w => handleCut d h w k) := by
  intro u
  induction u generalizing k with
  | nil =>
    intro v b ok
    change k [] .pending = true
    cases bad : k [] .pending with
    | true => rfl
    | false =>
      have eq : k = fun _ _ => false := funext fun w => funext fun e => by
        simpa using refused_extensions down [] bad w e
      simp [eq, handle_false] at ok
  | cons a u ih =>
    intro v b ok
    cases hit : h.clause a with
    | none =>
      simp only [List.cons_append, handleCut, hit] at ok ⊢
      exact ih (k := fun w e => k (a::w) e) (fun p t e => down (a::p) t e) v b ok
    | some c =>
      cases c with
      | stop x =>
        cases d with
        | false => simpa [handleCut, hit] using ok
        | true =>
          simp [List.cons_append, handleCut, hit, Bool.and_eq_true] at ok ⊢
          exact ⟨ih (k := fun _ _ => true) (by intro _ _ _ _; rfl) v b ok.1,ok.2⟩
      | resume r q =>
        cases d with
        | false =>
          simp only [List.cons_append, handleCut, hit, Bool.false_eq_true, ite_false] at ok ⊢
          exact follow_closed q down u v b ok
        | true =>
          simp only [List.cons_append, handleCut, hit, ite_true] at ok ⊢
          exact ih (k := follow q k) (follow_closed q down) v b ok

theorem install_closed (s : Stack (OpenFrame Op R) X Y) {k : Observer Op} (down : PrefixClosed k) :
    PrefixClosed (install s k) := by
  induction s with
  | done => exact down
  | push f s ih =>
    cases f with
    | bind q => exact follow_closed q ih
    | delimiter m h => exact handle_closed (reinstalls m) h ih

/-- The source supplies its symbolic cuts and its intrinsic permission for ordinary discard.
    An unfinished cut includes the emitted prefix even if the path never returns. -/
structure Source (Op : Type) where
  permits : Prop
  cut : List Op → Boundary → Prop

def Accepts (p : Source Op) (s : Stack (OpenFrame Op R) X Y) : Prop :=
  p.permits ∧ ∀ w b, p.cut w b → install s (fun _ _ => true) w b = true

def ReturnDense (p : Source Op) : Prop :=
  ∀ w, p.cut w .pending → ∃ t, p.cut (w ++ t) .returned

theorem by_returns (p : Source Op) (dense : ReturnDense p) (s : Stack (OpenFrame Op R) X Y) :
    Accepts p s ↔ p.permits ∧ ∀ w, p.cut w .returned → pull s (fun _ => true) w = true := by
  constructor
  · intro h
    exact ⟨h.1, fun w hw => by simpa [install_return] using h.2 w .returned hw⟩
  · rintro ⟨ok,g⟩
    refine ⟨ok,?_⟩
    intro w b hw
    cases b with
    | returned => simpa [install_return] using g w hw
    | pending =>
      obtain ⟨t, ht⟩ := dense w hw
      exact install_closed s (k := fun _ _ => true) (by intro _ _ _ _; rfl) w t .returned
        (by simpa [install_return] using g _ ht)

end Koto.OpenHandler.Discard.Recursive

namespace Koto.OpenHandler.Discard.Recursive
open SavedStack (Stack OpenFrame)
variable {Op : Type} {R : Op → Type}

/-- Finite unfolding with a hole where computation is still pending.
    Both symbolic branches count. A compulsory action or failed exit forbids discard. -/
inductive Tree (Op : Type) where
  | hole | ret | blocked
  | ask (a : Op) (next : Tree Op)
  | fork (left right : Tree Op)
  deriving Inhabited, Repr

namespace Tree
def quote : Frames Op R E X → Tree Op
  | .ret _ => .ret
  | .act .. | .recv _ => .blocked
  | .guard b p => if b then quote p else .blocked
  | .ask a p => .ask a (quote p)
  | .branch _ p q => .fork (quote p) (quote q)

def check (p : Tree Op) (k : Observer Op) : Bool :=
  match p with
  | .hole => k [] .pending
  | .ret => k [] .returned
  | .blocked => false
  | .ask a t => t.check fun w e => k (a::w) e
  | .fork l r => l.check k && r.check k

def seq (p q : Tree Op) : Tree Op :=
  match p with
  | .hole => .hole
  | .ret => q
  | .blocked => .blocked
  | .ask a t => .ask a (t.seq q)
  | .fork l r => .fork (l.seq q) (r.seq q)

def applyHandler (deep : Bool) (h : Handler Op R X Y Z) : Tree Op → Tree Op
  | .hole => .hole
  | .ret => quote h.onReturn
  | .blocked => .blocked
  | .fork l r => .fork (applyHandler deep h l) (applyHandler deep h r)
  | .ask a t =>
    let under := applyHandler deep h t
    let saved := if deep then under else t
    match h.clause a with
    | none => .ask a under
    | some (.resume _ q) => saved.seq (quote q)
    | some (.stop _) => if saved.check (fun _ _ => true) then .ret else .blocked

def plug : Stack (OpenFrame Op R) X Y → Tree Op → Tree Op
  | .done, t => t
  | .push (.bind q) s, t => plug s (t.seq (quote q))
  | .push (.delimiter m h) s, t => plug s (applyHandler (reinstalls m) h t)

theorem check_quote (p : Frames Op R E X) (k : Observer Op) :
    (quote p).check k = test p fun w => k w .returned := by
  induction p generalizing k with
  | guard b _ ih => cases b <;> simp [quote, check, test, ih]
  | _ => simp_all [quote, check, test]

theorem check_seq (p : Tree Op) (q : Frames Op R X Y) (k : Observer Op) :
    (p.seq (quote q)).check k = p.check (follow q k) := by
  induction p generalizing k with
  | ret => simp [seq, check, follow, check_quote]
  | ask a t ih =>
    simp only [seq, check, ih]
    congr 1
  | _ => simp_all [check, seq, follow]

private theorem check_false (p : Tree Op) : p.check (fun _ _ => false) = false := by
  induction p <;> simp_all [check]

private theorem check_const (p : Tree Op) (k : Observer Op) (b : Bool) :
    p.check (fun w e => k w e && b) = (p.check k && b) := by
  cases b <;> simp [check_false]

private theorem guard_check (b : Bool) (k : Observer Op) :
    (if b then (Tree.ret : Tree Op) else .blocked).check k = (b && k [] .returned) := by
  cases b <;> rfl

theorem check_handler (d : Bool) (h : Handler Op R X Y Z) (t : Tree Op) (k : Observer Op) :
    (applyHandler d h t).check k = t.check (fun w e => handleCut d h w k e) := by
  induction t generalizing k with
  | hole | blocked => rfl
  | ret => exact check_quote _ _
  | fork l r hl hr => simp [applyHandler, check, hl, hr]
  | ask a t ih =>
    cases hit : h.clause a with
    | none => simp [applyHandler, check, handleCut, hit, ih]
    | some c =>
      cases c with
      | stop x =>
        cases d with
        | true => simp [applyHandler, hit, guard_check, check, handleCut, ih, check_const]
        | false =>
          simp only [applyHandler, hit, Bool.false_eq_true, ite_false, guard_check, check, handleCut,
            Bool.true_and]
          cases eq : k [] .returned <;> simp [check_false]
      | resume a q => cases d <;> simp [applyHandler, hit, check, check_seq, handleCut, ih]

/-- Executing each frame on the tree and pulling a test through its words
    agree even at unfinished leaves and early exits. -/
theorem check_plug (s : Stack (OpenFrame Op R) X Y) (t : Tree Op) (k : Observer Op) :
    (plug s t).check k = t.check (install s k) := by
  induction s generalizing t with
  | done => rfl
  | push f s ih =>
    cases f with
    | bind q => exact (ih _).trans (check_seq ..)
    | delimiter m h => exact (ih _).trans (check_handler ..)

theorem finite_compatibility (s : Stack (OpenFrame Op R) X Y) (p : Frames Op R E X) :
    (plug s (quote p)).check (fun _ _ => true) = quiet (SavedStack.plug s p) := by
  simp [check_plug, check_quote, install_return, discard_plug]

end Tree
end Koto.OpenHandler.Discard.Recursive
