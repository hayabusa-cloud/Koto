import Proof.RoleBudget

/-! A silent suffix is measured up to the next offer or return. A
    committed receive may need a beta step, a test and a call. A pending
    poll needs none. Physical events may separate any of these steps. -/
namespace Koto.Role.Recursive
open Koto.Role.Execution (input)
open Sequence (Value Action)
open Kernel (Term Step Offer deliver inspect)
open EndpointTarget (actionTag)

def ready (s : Spec) : Plan → Plan
  | .again k => (enter s k).getD .done
  | p => p

inductive Pending (s : Spec) (ks : List Key) (p : Plan) : Term Value → Nat → Prop where
  | now : Pending s ks p (term ks (ready s p)) 0
  | later : Step (program s ks) t u → Pending s ks p u n → Pending s ks p t (n+1)

variable {s : Spec} {g : Branch.Code} {es : Entries} {i : Nat} {p q : Plan}
  {t u : Term Value} {ks : List Key} {n tag : Nat} {r : Branch.Reply}

theorem prepare (s : Spec) (fit : fits g es i p = true) :
    Pending s (keys es) p (term (keys es) p) (restart p) := by
  cases p with
  | again => exact .later (invoke (address fit)) .now
  | _ => exact .now

private theorem stable (ok : check s g es = true) (fit : fits g es i p = true) :
    let t := term (keys es) (ready s p)
    t = .ret (.lit .unit) ∨ ∃ a fs, Offer t a fs := by
  cases p with
  | done => exact .inl rfl
  | send | receive => exact .inr ⟨_,_,.bind .action⟩
  | again =>
    obtain ⟨body,found,guarded,_⟩ := reentry ok fit
    simp only [ready,found,Option.getD_some]
    cases body with
    | done | again => contradiction
    | send | receive => exact .inr ⟨_,_,.bind .action⟩

theorem Pending.decrease (ok : check s g es = true) (fit : fits g es i p = true)
    (d : Pending s (keys es) p t n) (h : Step (program s (keys es)) t u) :
    ∃ m, m < n ∧ Pending s (keys es) p u m := by
  cases d with
  | later first tail =>
    cases Kernel.deterministic first h
    exact ⟨_,Nat.lt_succ_self _,tail⟩
  | now =>
    rcases stable ok fit with done | ⟨_,_,seen⟩
    · rw [done] at h
      cases h
    · have eq := h.inspect
      rw [seen.inspect] at eq
      contradiction

theorem Pending.hidden (ok : check s g es = true) (fit : fits g es i p = true)
    (d : Pending s (keys es) p t n) :
    ¬ Kernel.Exposed (program s (keys es)) t o v fs := by
  intro exposed
  have eq := exposed.inspect
  cases d with
  | later first => rw [first.inspect] at eq; contradiction
  | now =>
    rcases stable ok fit with done | ⟨_,_,seen⟩
    · rw [done] at exposed
      cases exposed
    · rw [seen.inspect] at eq
      contradiction

theorem Pending.offered (d : Pending s ks p t n) (seen : Offer t a fs) :
    t = term ks (ready s p) := by
  cases d with
  | now => rfl
  | later first =>
    have eq := first.inspect
    rw [seen.inspect] at eq
    contradiction

private theorem polled (seen : source s (input r) p = some (tag,q)) :
    (ready s p).poll (input r) = some (tag,q) := by
  cases p with
  | again =>
    obtain ⟨_,found,seen⟩ := Option.bind_eq_some_iff.mp seen
    rw [ready,found,Option.getD_some]
    exact seen
  | _ => exact seen

theorem Within.after (lim : Within s (ready s p)) (ok : check s g es = true)
    (seen : source s (input r) p = some (tag,q)) (fit : fits g es i q = true) :
    Within s (ready s q) := by
  have sub : Within s q := by
    have poll := polled seen
    generalize ready s p = b at poll lim
    obtain ⟨le,loop⟩ := lim
    cases b with
    | again => contradiction
    | done =>
      cases Option.some.inj poll
      exact ⟨le,loop⟩
    | send a t =>
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj poll)
      split
      · exact ⟨Nat.le_trans (Nat.le_max_right _ _) le,loop⟩
      · exact ⟨le,loop⟩
    | receive y n =>
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj poll)
      split
      · rw [peak] at le
        split
        · exact ⟨by omega,fun h => loop (.inl h)⟩
        · exact ⟨by omega,fun h => loop (.inr h)⟩
      · exact ⟨le,loop⟩
  cases q with
  | again key =>
    have recur := sub.loop trivial
    have start : fits g es 0 (.again s.start) = true := by
      simp only [check,Bool.and_eq_true] at ok
      exact ok.1.2
    obtain ⟨_,found,init,_⟩ := turn_contract ok start
    have follows : Follows s.owned s.word (first s) := by
      rw [first,found]; exact init
    obtain ⟨_,next,body,_⟩ := turn_contract ok fit
    rw [ready,next]
    exact ⟨(dominates follows recur body).2,fun _ => recur⟩
  | _ => exact sub

/-- A single poll either faces the terminal row or exposes a concrete
    kernel action. The bound covers the next turn's entry as well. -/
theorem expose (seen : source s (input r) p = some (tag,q)) (fit : fits g es i q = true) :
    let t := term (keys es) (ready s p)
    (tag = 0 ∧ t = .ret (.lit .unit)) ∨
    ∃ a fs n, tag = actionTag a ∧ Offer t a fs ∧ n ≤ peak (ready s p) ∧
      (r.observation.control ≠ .ok → n = 0) ∧
      Pending s (keys es) q (deliver (program s (keys es)) t a fs r) n := by
  have poll := polled seen
  generalize ready s p = b at poll ⊢
  cases b with
  | again => contradiction
  | done => exact .inl ⟨(Prod.mk.inj (Option.some.inj poll)).1.symm,rfl⟩
  | send a p =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj poll)
    by_cases commit : r.observation.control = .ok
    · simp only [input,commit,beq_self_eq_true,ite_true] at fit ⊢
      have tail := prepare s fit
      refine .inr ⟨_,_,restart p + 1,rfl,.bind .action,Nat.le_max_left _ _,by simp,?_⟩
      simp only [deliver,commit,ite_true]
      refine .later (.beta rfl) ?_
      rw [closed]
      exact tail
    · have wait : (input r).commit = false := by simp [input,commit]
      simp only [wait,Bool.false_eq_true,ite_false,deliver,commit]
      exact .inr ⟨_,_,0,rfl,.bind .action,Nat.zero_le _,fun _ => rfl,.now⟩
  | receive y no =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj poll)
    by_cases commit : r.observation.control = .ok
    · simp only [input,commit,beq_self_eq_true,ite_true] at fit ⊢
      have tail := prepare s fit
      refine .inr ⟨.recv .bool,_,restart (if r.value then y else no) + 2,rfl,
        .bind .action,?_,by simp,?_⟩
      · rw [peak]
        split <;> omega
      simp only [deliver,commit,ite_true]
      refine .later (.beta rfl) ?_
      simp only [Kernel.Term.sub,Kernel.Atom.sub,Kernel.single,closed]
      refine .later (.branch rfl) ?_
      cases bit : r.value <;> simp [program,bit] at tail ⊢ <;> exact tail
    · have wait : (input r).commit = false := by simp [input,commit]
      simp only [wait,Bool.false_eq_true,ite_false,deliver,commit]
      exact .inr ⟨.recv .bool,_,0,rfl,.bind .action,Nat.zero_le _,fun _ => rfl,.now⟩

end Koto.Role.Recursive
