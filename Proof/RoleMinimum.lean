import Proof.RoleSeparation

/-! The source determines a least budget. The first turn supplies the
    lower bound, even against a worker with unlimited storage. -/
namespace Koto.Role.Recursive
open Koto.Role.Execution (initial)
open Koto.Observation (Ranked Distributed)
open BranchExecution (Event)
open Sequence (Value)
open Kernel (Step Term Move)

variable {s : Spec} {g : Branch.Code} {es : Entries} {loans : Lifetime.Loans}
  {slots : Installed.Slots} {Y E : Type} {T : Observation.Action Y E}
  {M : Observation.Machine Source E}
  {R : Source → Y → Nat → Prop} {k n : Nat} {z : Y} {ks : List Key}

/-- Extra observations cannot evade a lower bound witnessed by
    internal reductions and ordinary I/O. -/
structure Includes (s : Spec) (ks : List Key) (loans : Lifetime.Loans)
    (M : Observation.Machine Source E) : Prop where
  silent : ∀ {x y}, Move (program s ks) gate loans x .silent y → M.silent x y
  io : ∀ {x e y}, Move (program s ks) gate loans x (.io e) y → ∃ a, M.act x a y

private def active (s : Spec) (t : Term Value) : Source :=
  ⟨.active t,⟨(),0,0⟩,initial s⟩

private theorem reduce {t u : Term Value}
    (has : Includes s ks loans M) (sim : Ranked M T R k) (rel : R (active s t) z n)
    (h : Step (program s ks) t u) : ∃ m, m < n ∧ R (active s u) z m :=
  sim.decrease rel (has.silent (.reduce h))

private theorem received {yes no : Plan} (has : Includes s ks loans M) (sim : Ranked M T R k)
    (rel : R (active s (term ks (.receive yes no))) z n) (b : Bool) :
    ∃ v m, m + 2 ≤ k ∧ R (active s (term ks (if b then yes else no))) v m := by
  let test := Term.branch (fun v : Value => v == .bool true) (.var 0) (term ks yes) (term ks no)
  let tail := Term.bind (.ret (.lit (.bool b))) test
  have move : (fixed s ks loans).act (active s (term ks (.receive yes no)))
      (.poll (.recv .bool) ⟨⟨0,.ok⟩,b⟩) (active s tail) :=
    Move.poll (j := initial s) (.bind .action) rfl
  obtain ⟨_,poll⟩ := has.io move
  obtain ⟨v,i,_,post⟩ := sim.forward rel poll
  have bound := sim.bound post
  have beta : Step (program s ks) tail (test.sub (Kernel.single (.bool b))) := .beta rfl
  obtain ⟨j,hj,selected⟩ := reduce has sim post beta
  have choose : Step (program s ks) (test.sub (Kernel.single (.bool b)))
      (term ks (if b then yes else no)) := by
    simp only [test,Kernel.Term.sub,Kernel.Atom.sub,Kernel.single,closed]
    have step : Step (program s ks)
        (.branch (· == .bool true) (.lit (.bool b)) (term ks yes) (term ks no))
        (if Value.bool b == .bool true then term ks yes else term ks no) := .branch rfl
    cases b <;> exact step
  obtain ⟨m,hm,last⟩ := reduce has sim selected choose
  exact ⟨v,m,by omega,last⟩

/-- Follow committed polls only. This requires neither fair service nor
    any particular order of completions in a physical deployment. -/
private theorem turn_lower (has : Includes s ks loans M) (sim : Ranked M T R k) (one : 1 ≤ k)
    (f : Follows rs w p) (rel : R (active s (term ks p)) z n) :
    restart p ≤ n ∧ peak p ≤ k := by
  induction f generalizing z n with
  | @recur key =>
    have call : Step (program s ks) (term ks (.again key))
        (((program s ks).code (ks.idxOf key)).sub (Kernel.single .unit)) := .call rfl
    obtain ⟨_,positive,_⟩ := reduce has sim rel call
    exact ⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) positive,one⟩
  | finish =>
    change 0 ≤ n ∧ max (restart (Execution.cleanup rs) + 1) (peak (Execution.cleanup rs)) ≤ k
    have stop : restart (Execution.cleanup rs) = 0 := by cases rs <;> rfl
    rw [stop,cleanup_peak]
    exact ⟨Nat.zero_le _,one⟩
  | @send _ p b _ ih =>
    let rest := Term.bind (.ret (.lit .unit)) (term ks p)
    have move : (fixed s ks loans).act (active s (term ks (.send (.send (.bool b)) p)))
        (.poll (.send (.bool b)) ⟨⟨0,.ok⟩,false⟩) (active s rest) :=
      Move.poll (j := initial s) (.bind .action) rfl
    obtain ⟨_,poll⟩ := has.io move
    obtain ⟨_,_,_,post⟩ := sim.forward rel poll
    have bound := sim.bound post
    have beta : Step (program s ks) rest ((term ks p).sub (Kernel.single .unit)) := .beta rfl
    rw [closed] at beta
    obtain ⟨_,lt,next⟩ := reduce has sim post beta
    have := ih next
    refine ⟨Nat.zero_le _,?_⟩
    rw [peak]; omega
  | recv _ _ iy ino =>
    obtain ⟨_,_,a,yes⟩ := received has sim rel true
    obtain ⟨_,_,b,no⟩ := received has sim rel false
    have := iy yes
    have := ino no
    refine ⟨Nat.zero_le _,?_⟩
    rw [peak]; omega

theorem budget_lower (ok : check s g es = true)
    (has : Includes s (keys es) loans M) (sim : Ranked M T R k)
    (rel : R (entry s (keys es)) z n) : budget s ≤ k := by
  have atKey : fits g es 0 (.again s.start) = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.2
  obtain ⟨p,found,f,_⟩ := turn_contract ok atKey
  have initialBound := sim.bound rel
  obtain ⟨_,lt,next⟩ := reduce has sim rel (invoke (address atKey))
  have body : Follows s.owned s.word (first s) := by rw [first,found]; exact f
  exact (turn_lower has sim (by omega) body next).2

/-- The two sites meet the same lower bound as an unrestricted worker.
    No traversal of later turns is needed to compute the minimum. -/
theorem budget_iff (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) (k : Nat) :
    Distributed (fixed s (keys es) loans) (entry s (keys es)) projection (Storage g) k ↔
      budget s ≤ k := by
  constructor
  · rintro ⟨_,_,_,_,_,sim,rel⟩
    exact budget_lower (loans := loans) (M := fixed s (keys es) loans) ok
      ⟨fun h => ⟨.silent,rfl,h⟩,fun {x e y} h => ⟨e,h⟩⟩ sim rel
  · intro limit
    have rel := start ok schema loans
    exact ⟨parts g slots loans,pack g ⟨0,rel.in_range ok⟩ (initial s),_,1,
      deterministic g slots loans,separated_at ok slots loans limit,rel⟩

/-- Changing the installed cursor, even mid-reduction, has the same minimum. -/
theorem live_budget_iff (ok : check s g es = true) (schema : Installed.fits slots s.owned)
    (loans : Lifetime.Loans) (k : Nat) :
    (∃ (I : Source → Worker → Nat → Prop) (n : Nat),
      Ranked (machine s (keys es) loans) (Dispatch slots loans) I k ∧
      I (entry s (keys es)) ((g,0),initial s) n) ↔ budget s ≤ k := by
  constructor
  · rintro ⟨_,_,sim,rel⟩
    exact budget_lower (loans := loans) (M := machine s (keys es) loans) ok
      ⟨fun h => ⟨.silent,rfl,h⟩,fun {x e y} h => ⟨.event e,h⟩⟩ sim rel
  · intro limit
    have sim := ranked_budget ok slots loans
    exact ⟨_,1,{ sim with bound := fun h => Nat.le_trans (sim.bound h) limit },start ok schema loans⟩

end Koto.Role.Recursive
