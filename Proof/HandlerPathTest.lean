import Proof.HandlerTests
import Proof.CallbackCuts

/-! A finite observation of an operation path. A failed observation leaves a
    compulsory close in a stack of ordinary, shallow one-shot handlers. -/
namespace Koto.OpenHandler.Discard
variable {Op : Type} {R : Op → Type} [DecidableEq Op]

/-- Inspect the next visible label, supply one reply, or forward one label
    through all remaining matchers. `none` names the fresh end marker. -/
inductive PathTest (R : Op → Type) where
  | first (label : Option Op)
  | answer (label : Op) (reply : R label) (rest : PathTest R)
  | ignoreLabel (label : Op) (rest : PathTest R)

namespace PathTest
private def starts (a : A) [DecidableEq A] : List A → Bool
  | [] => false
  | b::_ => decide (b = a)

private def read : PathTest R → List (Option Op) → Bool
  | .first a, w => starts a w
  | .answer a _ q, some b::w => b == a && read q w
  | .answer .., _ => false
  | .ignoreLabel a q, w => read q (w.filter (· != some a))

/-- A match is the path on which the observer refuses discard. -/
def detects (q : PathTest R) (w : List Op) : Bool := read q (w.map some ++ [none])

@[simp] theorem first_end (w : List Op) : detects (.first none : PathTest R) w = w.isEmpty := by
  cases w <;> rfl

@[simp] theorem first_label (a : Op) (w : List Op) : detects (.first (some a) : PathTest R) w = (w.head? == some a) := by
  cases w <;> apply Bool.eq_iff_iff.mpr <;> simp [detects,read,starts]

@[simp] theorem next_nil (q : PathTest R) (a : Op) (r : R a) : detects (.answer a r q) [] = false := rfl
@[simp] theorem next_cons (q : PathTest R) (a b : Op) (r : R a) (w : List Op) :
    detects (.answer a r q) (b::w) = (b == a && q.detects w) := rfl

@[simp] theorem omit_word (q : PathTest R) (a : Op) (w : List Op) :
    detects (.ignoreLabel a q) w = q.detects (w.filter (· != a)) := by
  have eq : (fun x : Op => some x != some a) = (· != a) := by
    funext b; apply Bool.eq_iff_iff.mpr; simp [bne_iff_ne]
  simp [detects,read,List.filter_map,Function.comp_def,eq]

private abbrev Stage (R : Op → Type) := Handler (Option Op) (Reply R) Unit Unit Unit
private abbrev Keep (Op : Type) := Option Op → Bool

/-- A forwarded prefix permits discard when it contains a retained label.
    Reaching the return clause without such a label leaves a close. -/
private def nonempty (keep : Keep Op) : Stage R where
  onReturn := .act (fun _ => .close) (.ret id)
  clause o := if keep o then some (.stop ()) else none

private def cutAt (a : Option Op) : Stage R where
  onReturn := .ask a (.ret fun _ => ())
  clause b := if b = a then some (.stop ()) else none

private def consume (keep : Keep Op) (a : Op) (r : R a) : Stage R :=
  {letter a r with clause := fun b => if keep b then (letter a r).clause b else none}

private def stages (keep : Keep Op) : PathTest R → TestStack R Unit Unit
  | .first a => if keep a then .push (.delimiter .shallow (cutAt a))
      (.push (.delimiter .shallow (nonempty keep)) .done) else .done
  | .answer a r q => .push (.delimiter .shallow (consume keep a r)) (stages keep q)
  | .ignoreLabel a q => stages (fun b => keep b && b != some a) q

omit [DecidableEq Op] in
private theorem nonempty_word (keep : Keep Op) (w : List (Option Op)) :
    handleWord false (nonempty (R := R) keep) w (fun _ => true) = w.any keep := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases hit : keep b
    · simpa [nonempty,handleWord,hit] using ih
    · simp [nonempty,handleWord,hit]

private theorem until_word (a : Option Op) (w : List (Option Op)) (k : List (Option Op) → Bool) :
    handleWord false (cutAt (R := R) a) w k =
      if a ∈ w then k (w.takeWhile (fun b => decide (b ≠ a))) else k (w ++ [a]) := by
  induction w generalizing k with
  | nil => simp [cutAt,handleWord,test]
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; simp [cutAt,handleWord]
    · by_cases hit : a ∈ w <;> simpa [cutAt,handleWord,hit,eq,Ne.symm eq] using ih (fun v => k (b::v))

private theorem before_first (keep : Keep Op) (a : Option Op) (yes : keep a = true) (w : List (Option Op)) :
    (if a ∈ w then (w.takeWhile (fun b => decide (b ≠ a))).any keep else (w ++ [a]).any keep) = !(starts a (w.filter keep)) := by
  induction w with
  | nil => simp [starts,yes]
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; simp [yes,starts]
    · cases kb : keep b <;> by_cases hit : a ∈ w <;> simp_all [starts,Ne.symm eq]

private theorem read_nil (q : PathTest R) : read q [] = false := by induction q <;> simp_all [read,starts]

private theorem stages_read (q : PathTest R) (keep : Keep Op) (w : List (Option Op)) :
    pull (stages keep q) (fun _ => true) w = !read q (w.filter keep) := by
  induction q generalizing keep w with
  | first a =>
    cases ka : keep a with
    | true =>
      simpa only [stages,ka,ite_true,pull,reinstalls,nonempty_word,until_word,read] using before_first keep a ka w
    | false =>
      simp only [stages,ka,Bool.false_eq_true,ite_false,pull,read]
      cases eq : w.filter keep with
      | nil => rfl
      | cons b v =>
        have kb := (List.mem_filter.mp (eq ▸ List.mem_cons_self : b ∈ w.filter keep)).2
        have ne : b ≠ a := by intro h; subst b; simp_all
        simp [starts,ne]
  | ignoreLabel a q ih =>
    simpa [stages,read,List.filter_filter,Bool.and_comm] using ih (fun b => keep b && b != some a) w
  | answer a r q ih =>
    let k := pull (stages keep q) (fun _ => true)
    have zero : k [] = true := by simp [k,ih,read_nil]
    change handleWord false (consume keep a r) w k = _
    induction w with
    | nil => simp [consume,letter,handleWord,test,zero,read]
    | cons b w tail =>
      cases kb : keep b with
      | false =>
        have pass : (fun u => k (b::u)) = k := funext (fun u => by simp [k,ih,kb])
        simpa [consume,handleWord,kb,pass] using tail
      | true =>
        cases b with
        | none => simp [consume,letter,handleWord,kb,zero,read]
        | some b =>
          by_cases eq : a = b
          · subst b; simp [consume,letter,handleWord,test,kb,k,ih,read]
          · simp [consume,letter,handleWord,kb,eq,Ne.symm eq,zero,read]

open Recursive

omit [DecidableEq Op] in
private theorem nonempty_pending (keep : Keep Op) (w : List (Option Op)) :
    handleCut false (nonempty (R := R) keep) w (fun _ _ => true) .pending = true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases kb : keep b <;> simp_all [handleCut,nonempty]

private theorem until_pending (a : Option Op) (w : List (Option Op)) (k : Observer (Option Op)) :
    handleCut false (cutAt (R := R) a) w k .pending =
      if a ∈ w then k (w.takeWhile (fun b => decide (b ≠ a))) .returned else k w .pending := by
  induction w generalizing k with
  | nil => simp [handleCut]
  | cons b w ih =>
    by_cases eq : b = a
    · subst b; simp [cutAt,handleCut]
    · by_cases hit : a ∈ w <;> simpa [cutAt,handleCut,hit,eq,Ne.symm eq] using ih (fun v e => k (b::v) e)

private theorem consume_pending (keep : Keep Op) (a : Op) (r : R a) (w : List (Option Op))
    (k : List (Option Op) → Bool) :
    handleCut false (consume keep a r) w (fun u _ => k u) .pending =
      handleWord false (consume keep a r) w k := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    cases kb : keep b with
    | false => simpa [consume,handleCut,handleWord,kb] using ih (fun v => k (b::v))
    | true =>
      cases b with
      | none => simp [consume,letter,handleCut,handleWord,kb]
      | some b => by_cases eq : a = b <;> simp [consume,letter,handleCut,handleWord,kb,eq,follow,test]

/-- Without the final binding, the matcher reads only the requests already present. -/
private theorem stages_pending (q : PathTest R) (keep : Keep Op) (w : List (Option Op)) :
    install (stages keep q) (fun _ _ => true) w .pending =
      pull (stages keep q) (fun _ => true) w := by
  induction q generalizing keep w with
  | ignoreLabel a q ih => exact ih _ _
  | first a =>
    cases ka : keep a with
    | false => simp [stages,ka,install,pull]
    | true =>
      simp only [stages,ka,ite_true,install,pull,reinstalls,until_pending,until_word]
      by_cases hit : a ∈ w
      · simp [hit,handle_return]
      · simp [hit,nonempty_pending,nonempty_word,ka]
  | answer a r q ih =>
    have rest : install (stages keep q) (fun _ _ => true) =
        fun u _ => pull (stages keep q) (fun _ => true) u := by
      funext u b
      cases b with
      | pending => exact ih _ _
      | returned => exact install_return ..
    simpa only [stages,install,pull,reinstalls,rest] using
      consume_pending keep a r w (pull (stages keep q) (fun _ => true))

/-- Install the observation on the actual saved-stack interface. The
    fresh request distinguishes a complete path from a proper prefix. -/
def stack (q : PathTest R) : TestStack R X Unit :=
  .push (.bind (.ask none (.ret fun _ => ()))) (stages (fun _ => true) q)

theorem shallow (q : PathTest R) : Shallow (q.stack (X := X)) := by
  suffices ∀ keep, Shallow (stages keep q) from this _
  induction q with
  | first a => intro keep; simp only [stages]; split <;> trivial
  | answer _ _ _ ih => exact ih
  | ignoreLabel _ _ ih => exact fun _ => ih _

theorem realizes (q : PathTest R) (w : List Op) :
    pull (q.stack (X := X)) (fun _ => true) (w.map some) = !q.detects w := by
  have eq : (w.map some).filter (fun _ => true) = w.map some := List.filter_eq_self.mpr (by simp)
  simp [stack,pull,test,stages_read,detects,eq]

/-- Inspect a finite cut. Only an actual return supplies the fresh end marker. -/
def detectsAt (q : PathTest R) (w : List Op) : Boundary → Bool
  | .pending => read q (w.map some)
  | .returned => q.detects w

theorem realizesAt (q : PathTest R) (w : List Op) (b : Boundary) :
    install (q.stack (X := X)) (fun _ _ => true) (w.map some) b = !q.detectsAt w b := by
  cases b with
  | returned => simpa only [install_return,detectsAt] using q.realizes (X := X) w
  | pending =>
    have keep : (w.map some).filter (fun _ => true) = w.map some := List.filter_eq_self.mpr (by simp)
    simp [stack,install,follow,stages_pending,stages_read,detectsAt,keep]

/-- The final observation either names a request or looks for the fresh marker. -/
def target : PathTest R → Option Op
  | .first z => z
  | .answer _ _ q | .ignoreLabel _ q => q.target

private theorem without_marker (q : PathTest R) (w : List Op) :
    read q (w.map some) = (q.target.isSome && q.detects w) := by
  induction q generalizing w with
  | first z => cases z <;> cases w <;> simp [read,starts,target,detects]
  | answer a r q ih =>
    cases w with
    | nil => simp [read,target]
    | cons b w => simp only [List.map_cons,read,next_cons,target,ih]; ac_rfl
  | ignoreLabel a q ih =>
    have mask : (fun b : Op => some b != some a) = (· != a) := by
      funext b; apply Bool.eq_iff_iff.mpr; simp [bne_iff_ne]
    simpa only [read,List.filter_map,Function.comp_def,mask,omit_word,target] using ih (w.filter (· != a))

theorem detects_pending (q : PathTest R) (w : List Op) :
    q.detectsAt w .pending = (q.target.isSome && q.detects w) := without_marker q w

@[simp] theorem at_first_label (a : Op) (w : List Op) (b : Boundary) :
    detectsAt (.first (some a) : PathTest R) w b = (w.head? == some a) := by
  cases b with
  | pending => simp only [detects_pending,target,Option.isSome_some,Bool.true_and,first_label]
  | returned => exact first_label ..

@[simp] theorem at_end (w : List Op) (b : Boundary) :
    detectsAt (.first none : PathTest R) w b = ((b == .returned) && w.isEmpty) := by
  cases b with
  | pending => rw [detects_pending]; rfl
  | returned => simpa only [detectsAt,beq_self_eq_true,Bool.true_and] using first_end (R := R) w

@[simp] theorem at_next_nil (q : PathTest R) (a : Op) (r : R a) (b : Boundary) :
    detectsAt (.answer a r q) [] b = false := by cases b <;> rfl

@[simp] theorem at_next_cons (q : PathTest R) (a c : Op) (r : R a) (w : List Op) (b : Boundary) :
    detectsAt (.answer a r q) (c::w) b = (c == a && q.detectsAt w b) := by cases b <;> rfl

@[simp] theorem at_ignore (q : PathTest R) (a : Op) (w : List Op) (b : Boundary) :
    detectsAt (.ignoreLabel a q) w b = q.detectsAt (w.filter (· != a)) b := by
  cases b with
  | pending => simp only [detects_pending,target,omit_word]
  | returned => exact omit_word ..

end PathTest
end Koto.OpenHandler.Discard
