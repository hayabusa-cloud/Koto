import Proof.KernelJointStack

/-! Typed inspection produces the successor derivation or the complete
    type of the exposed hole. The evaluator has no access to either. -/
namespace Koto.Kernel.Joint
open Sequence (State)

variable {V U : Type} {I : Signature V U} {P : Program V} {Q : Program U}

theorem Atoms.closed (h : Atoms ([] : Context (V × U)) a b A) :
    ∃ x y, a.read = some x ∧ b.read = some y ∧ A (x,y) := by
  induction h with
  | var h => simp at h
  | lit h => exact ⟨_,_,rfl,rfl,h⟩
  | map _ f ih =>
    obtain ⟨x,y,r,s,h⟩ := ih
    exact ⟨_,_,by simp [Atom.read,r],by simp [Atom.read,s],f x y h⟩
  | pair _ _ f ih jh =>
    obtain ⟨x,y,r,s,h⟩ := ih
    obtain ⟨u,v,t,w,k⟩ := jh
    exact ⟨_,_,by simp [Atom.read,r,t],by simp [Atom.read,s,w],f x y u v h k⟩

theorem Args.read (h : Args ([] : Context (V × U)) xs ys Δ) : xs.read = ys.read := by
  induction h with
  | nil => rfl
  | cons a f _ ih =>
    obtain ⟨x,y,r,s,h⟩ := a.closed
    simp only [Arguments.read,r,s,Option.bind_some,(f _ _ h).1,ih]

theorem Args.closed (h : Args ([] : Context (V × U)) xs ys Δ)
    (body : RecursiveFunctions.Typed Δ e τ) :
    ∃ z, xs.close e = some z ∧ ys.close e = some z ∧ RecursiveFunctions.Typed [] z τ := by
  obtain ⟨z,read,ty⟩ := h.project.1.closed body
  refine ⟨z,read,?_,ty⟩
  have eq := h.read
  cases h with
  | nil => exact read
  | cons => simpa only [Arguments.close,eq] using read

/-- The input row of a stack belongs to the operation site. The output
    row can change when the stack crosses a forwarding delimiter. -/
inductive Decisions (word : Option Sequence.Session) (I : Signature V U)
    (d : Row) (s : State) (A : SortOf (V × U)) (t : State) : Decision V → Decision U → Prop where
  | done : s = t → A (x,y) → Decisions word I d s A t (.done x) (.done y)
  | next : Entry word s u p → Entry word s u q → Terms I [] d u p q A t →
      Decisions word I d s A t (.next p) (.next q)
  | save : I.input o (x,y) → d o s →
      Stacks I ⟨inner,I.answer o,s⟩ ks js ⟨d,A,t⟩ →
      Decisions word I d s A t (.save o x ks) (.save o y js)
  | action : a.Valid s u → Stacks I ⟨inner,I.reply a,u⟩ ks js ⟨d,A,t⟩ →
      Decisions word I d s A t (.action a ks) (.action a js)

private theorem bind_entry (e : Entry word s u p) : Entry word s u (.bind p k) := by
  cases e with
  | same => exact .same
  | turn first seen => exact .turn first (.bind seen)

private theorem handle_entry (e : Entry word s u p) : Entry word s u (.handle h p) := by
  cases e with
  | same => exact .same
  | turn first seen => exact .turn first (.handle seen)

theorem inspection (env : Definitions word I P Q) (ok : Terms I [] d s p q A t) :
    Decisions word I d s A t (inspect P p) (inspect Q q) := by
  generalize eq : ([] : Context (V × U)) = Γ at ok
  induction ok with
  | ret a =>
    subst_vars
    obtain ⟨x,y,r,s,h⟩ := a.closed
    simp only [inspect,r,s]
    exact .done rfl h
  | branch a test yes no _ _ =>
    subst_vars
    obtain ⟨x,y,r,s,h⟩ := a.closed
    simp only [inspect,r,s,test _ _ h]
    split
    · exact .next .same .same yes
    · exact .next .same .same no
  | perform a row =>
    subst_vars
    obtain ⟨x,y,r,s,h⟩ := a.closed
    simp only [inspect,r,s]
    exact .save h row .nil
  | action act => exact .action act .nil
  | call a spec =>
    subst_vars
    obtain ⟨x,y,r,s,h⟩ := a.closed
    obtain ⟨addr,arg,rfl,sub,rfl,rfl⟩ := spec x y h
    obtain ⟨_,ep,eq,body⟩ := env.code _ _ addr x y arg
    simp only [inspect,r,s]
    exact .next ep eq (body.weaken sub)
  | runPure ty args =>
    subst_vars
    obtain ⟨z,r,s,h⟩ := args.closed ty
    obtain val | ⟨_,step⟩ := RecursiveFunctions.progress h
    · simp only [inspect,r,s,Pure.value val]
      exact .next .same .same (.ret (.lit (env.pureValue _ _ val h)))
    · simp only [inspect,r,s,Pure.next step]
      exact .next .same .same (.runPure (RecursiveFunctions.preservation step h) .nil)
  | @bind _ _ _ p q _ _ k l _ _ _ tail ih _ =>
    have obs := ih eq
    subst_vars
    simp only [inspect]
    generalize inspect P p = a, inspect Q q = b at *
    cases obs with
    | done e h => cases e; exact .next .same .same (tail.beta h)
    | next ep eq h => exact .next (bind_entry ep) (bind_entry eq) (.bind h tail)
    | save arg row frames => exact .save arg row (frames.bind tail)
    | action act frames => exact .action act (frames.bind tail)
  | @handle _ h _ p q _ _ sub ih =>
    have obs := ih eq
    simp only [inspect]
    generalize inspect P p = a, inspect Q q = b at *
    cases obs with
    | done e v => cases e; exact .next .same .same (((env.returns h).beta v).weaken sub)
    | next ep eq body => exact .next (handle_entry ep) (handle_entry eq) (.handle body sub)
    | action act frames => exact .action act (frames.handle sub)
    | @save o _ _ _ _ _ arg row frames =>
      simp only
      have clauses := env.lookup h _ _ row
      generalize (P.handler h).lookup o = c, (Q.handler h).lookup o = e at *
      cases clauses with
      | forward out => exact .save arg (sub _ _ out) (frames.handle sub)
      | cut pass arm =>
        have filled := (arm.sub (assign_single arg)).fill (frames.capture (h := h) pass)
        exact .next .same .same (filled.weaken sub)

end Koto.Kernel.Joint
