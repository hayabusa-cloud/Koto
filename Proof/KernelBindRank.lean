import Proof.KernelWorker

/-! The silent budget of a bind must pay for substitution and for the
    two adjacent runs of internal work. Later calls start fresh budgets. -/
namespace Koto.Kernel.Internal

open Koto.Observation Koto.Observation.Inspection
open Relational.Sequencing (attach ready keep hand transport cut)

variable {V W B : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {x u v z : Node V W} {k : Nat} {body : Term V}

local notation "M" => machine P g loans

private def Reaches (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (x u : Node V W) := ∃ es, Cut (machine P g loans) x es u

private theorem Reaches.next (p : Reaches P g loans x u)
    (h : advance P g loans u c = some v) : Reaches P g loans x v := by
  obtain ⟨_,a⟩ := p
  by_cases e : c = .silent
  · subst c
    exact ⟨_,a.silent h⟩
  · exact ⟨_,a.event (e := c) ⟨e,h⟩⟩

private theorem Reaches.trans (p : Reaches P g loans x u)
    (q : Reaches P g loans u v) : Reaches P g loans x v := by
  obtain ⟨_,b⟩ := q
  induction b with
  | start => exact p
  | silent _ h ih => exact ih.next (c := .silent) h
  | event _ h ih => exact ih.next h.2

private theorem reach_bind (body : Term V) (p : Reaches P g loans x u) :
    Reaches P g loans (attach body x) (attach body u) := by
  obtain ⟨_,a⟩ := p
  induction a with
  | start => exact ⟨_,.start⟩
  | silent _ h ih => exact ih.next (keep body (a := .silent) h)
  | event _ h ih => exact ih.next (keep body h.2)

private theorem extend {i} (path : Delay M u i v) (done : ready P v = some a)
    (tail : Delay M (Relational.Sequencing.enter body v a) j z) :
    Delay M (attach body u) (i+1+j) z := by
  induction path with
  | nil => simpa [Nat.add_comm 1] using
      (Delay.cons (S := M) (x := attach body _) (hand body done) tail)
  | cons step _ ih =>
    rw [Nat.succ_add]
    exact .cons (keep body step) (ih done tail)

private theorem delay_bind (body : Term V) (p : Delay M u i v) :
    Delay M (attach body u) i (attach body v) := by
  induction p with
  | nil => exact .nil
  | cons step _ ih => exact .cons (keep body step) ih

private theorem either_step (h : advance P g loans (attach body x) c = some u) :
    (∃ y, advance P g loans x c = some y ∧ u = attach body y) ∨
    (∃ a, ready P x = some a ∧ u = Relational.Sequencing.enter body x a) := by
  rw [transport] at h
  cases e : cut P x c with
  | none =>
    rw [e] at h
    obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨_,step,rfl⟩
  | some a =>
    rw [e] at h
    cases c <;> try contradiction
    exact .inr ⟨a,e,(Option.some.inj h).symm⟩

private theorem split_reach (run : Reaches P g loans (attach body x) u) :
    (∃ y, Reaches P g loans x y ∧ u = attach body y) ∨
    (∃ y a, Reaches P g loans x y ∧ ready P y = some a ∧
      Reaches P g loans (Relational.Sequencing.enter body y a) u) := by
  let reached := fun w =>
    (∃ y, Reaches P g loans x y ∧ w = attach body y) ∨
    (∃ y a, Reaches P g loans x y ∧ ready P y = some a ∧
      Reaches P g loans (Relational.Sequencing.enter body y a) w)
  have next {u v c} (prev : reached u) (step : advance P g loans u c = some v) : reached v := by
    rcases prev with ⟨_,path,rfl⟩ | ⟨_,_,path,value,tail⟩
    · rcases either_step step with ⟨_,h,rfl⟩ | ⟨_,ok,rfl⟩
      · exact .inl ⟨_,path.next h,rfl⟩
      · exact .inr ⟨_,_,path,ok,_,.start⟩
    · exact .inr ⟨_,_,path,value,tail.next step⟩
  obtain ⟨_,p⟩ := run
  induction p with
  | start => exact .inl ⟨_,⟨_,.start⟩,rfl⟩
  | silent _ step ih => exact next (c := .silent) ih step
  | event _ step ih => exact next ih step.2

private theorem split_delay (run : Delay M (attach body x) n u) :
    (∃ v, Delay M x n v) ∨
    (∃ i v a j, Delay M x i v ∧ ready P v = some a ∧
      Delay M (Relational.Sequencing.enter body v a) j u ∧ n = i+1+j) := by
  generalize eq : attach body x = b at run
  induction run generalizing x with
  | nil => exact .inl ⟨_,.nil⟩
  | cons step tail ih =>
    subst_vars
    rcases either_step (c := .silent) step with ⟨_,first,h⟩ | ⟨a,value,rfl⟩
    · rcases ih h.symm with ⟨_,p⟩ | ⟨i,_,_,j,p,value,last,rfl⟩
      · exact .inl ⟨_,.cons first p⟩
      · exact .inr ⟨i+1,_,_,j,.cons first p,value,last,by omega⟩
    · exact .inr ⟨0,x,a,_,.nil,value,tail,by omega⟩

/-- The continuation pays its own bound from each actual return.
    For the first run of that continuation, also charge for the run
    ending at that return and for the intervening substitution. -/
def Fits (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (x : Node V W) (body : Term V) (k : Nat) :=
  ∀ {es u i v a}, Cut (machine P g loans) x es u →
    Delay (machine P g loans) u i v → ready P v = some a →
    let next := Relational.Sequencing.enter body v a
    Bounded (machine P g loans) next k ∧
      ∀ {j z}, Delay (machine P g loans) next j z → i+1+j ≤ k

theorem bind_bound_iff :
    Bounded M (attach body x) k ↔ Bounded M x k ∧ Fits P g loans x body k := by
  constructor
  · intro bound
    constructor
    · intro es u i v p run
      obtain ⟨_,cut⟩ := reach_bind body (P := P) (g := g) (loans := loans) ⟨_,p⟩
      exact bound cut (delay_bind body run)
    · intro es u i v a p run value
      constructor
      · intro ds w j z path delay
        have q : Reaches P g loans x v := ⟨_,arrive p run⟩
        have transfer := (reach_bind body q).next (c := .silent) (hand body value)
        obtain ⟨_,reached⟩ := transfer.trans ⟨_,path⟩
        exact bound reached delay
      · intro j z tail
        obtain ⟨_,cut⟩ := reach_bind body (P := P) (g := g) (loans := loans) ⟨_,p⟩
        exact bound cut (extend run value tail)
  · rintro ⟨before,after⟩ es u i v p run
    rcases split_reach (P := P) (g := g) (loans := loans) ⟨_,p⟩ with
      ⟨y,⟨_,path⟩,rfl⟩ | ⟨_,_,⟨_,path⟩,value,⟨_,entered⟩⟩
    · rcases split_delay run with ⟨_,d⟩ | ⟨_,_,_,_,d,ok,tail,rfl⟩
      · exact before path d
      · exact (after path d ok).2 tail
    · exact (after path .nil value).1 entered run

/-- The local checks are necessary even with unlimited memory, and
    sufficient with just one ordinary node as worker state. -/
theorem bind_worker_iff (view : V → B) :
    Realizable (observe M (probe P view)) (attach body x) (Node V W) k ↔
      Bounded M x k ∧ Fits P g loans x body k := by
  rw [node_iff,bind_bound_iff]

theorem bind_lower {Y : Type} (view : V → B)
    (ok : Realizable (observe M (probe P view)) (attach body x) Y k) :
    Bounded M x k ∧ Fits P g loans x body k :=
  bind_bound_iff.mp ((worker_iff view).mp ok).1

end Koto.Kernel.Internal
