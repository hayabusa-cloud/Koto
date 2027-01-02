import Proof.SourceControl

/-! Simultaneous substitution at the source. Weakening a tail before
    discarding a result commutes with substitution under the binder. -/
namespace Koto.SourceEntry
open Kernel
variable {V : Type} {I : Interface V} {Γ Ψ : Context V}
  {σ τ : Nat → Atom V} {X : Port V}

def weakenBy (n : Nat) : Nat → Atom V := fun i => .var (i+n)

theorem atom_compose (a : Atom V) (σ τ : Nat → Atom V) :
    (a.sub σ).sub τ = a.sub (fun i => (σ i).sub τ) := by
  induction a <;> simp_all only [Atom.sub]

theorem under_compose (σ τ : Nat → Atom V) :
    (fun i => ((under σ) i).sub (under τ)) = under (fun i => (σ i).sub τ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [under,atom_compose]; rfl

theorem compose (p : Term V) (σ τ : Nat → Atom V) :
    (p.sub σ).sub τ = p.sub (fun i => (σ i).sub τ) := by
  have args (a : Arguments V) (σ τ : Nat → Atom V) : (a.sub σ).sub τ = a.sub (fun i => (σ i).sub τ) := by
    induction a <;> simp_all only [Arguments.sub,atom_compose]
  induction p generalizing σ τ <;> simp_all only [Term.sub,atom_compose,under_compose]

def Body.sub (σ : Nat → Atom V) : Body V → Body V
  | .pure a A => .pure (a.sub σ) A
  | .letIn a A q => .letIn (a.sub σ) A (q.sub (under σ))
  | .bind p q => .bind (p.sub σ) (q.sub (under σ))
  | .map p f A => .map (p.sub σ) f A
  | .thenDo p q => .thenDo (p.sub σ) (q.sub σ)
  | .branch b a p q => .branch b (a.sub σ) (p.sub σ) (q.sub σ)
  | .perform o a => .perform o (a.sub σ)
  | .handle h p => .handle h (p.sub σ)
  | .call i a => .call i (a.sub σ)
  | .eval e args A => .eval e (args.sub σ) A
  | .action a => .action a

theorem Body.sub_lower (p : Body V) (σ : Nat → Atom V) :
    (p.sub σ).lower = p.lower.sub σ := by
  induction p generalizing σ <;> simp only [Body.sub,Body.lower,Term.sub, *]
  all_goals first | rfl | rw [compose,compose]; rfl

theorem Derive.sub (d : Derive I Γ s p X) (a : Assign Γ Ψ σ) :
    Derive I Ψ s (p.sub σ) X := by
  induction d generalizing Ψ σ with
  | pure v => exact .pure (v.sub a)
  | letIn v _ ih => exact .letIn (v.sub a) (ih (a.under _))
  | bind _ _ ih jh => exact .bind (ih a) (jh (a.under _))
  | map _ f ih => exact .map (ih a) f
  | thenDo _ _ ih jh => exact .thenDo (ih a) (jh a)
  | branch v _ _ ih jh => exact .branch (v.sub a) (ih a) (jh a)
  | perform v => exact .perform (v.sub a)
  | handle _ row A stop ih => exact .handle (ih a) row A stop
  | call v => exact .call (v.sub a)
  | eval e args => exact .eval e (args.sub a)
  | action ok => exact .action ok

theorem Derive.weaken (d : Derive I Γ s p X) (A : SortOf V) :
    Derive I (A :: Γ) s (p.sub (weakenBy 1)) X :=
  d.sub fun _ _ eq => .var (by simpa using eq)

theorem Derive.beta (d : Derive I (A :: Γ) s p X) (v : A x) :
    Derive I Γ s (p.sub (single x)) X :=
  d.sub (assign_single v)

def ClauseBody.sub (σ : Nat → Atom V) : ClauseBody V → ClauseBody V
  | .stop p => .stop (p.sub σ)
  | .resume a q => .resume (a.sub σ) (q.sub (under σ))
  | .bind p q => .bind (p.sub σ) (q.sub (under σ))
  | .branch b a p q => .branch b (a.sub σ) (p.sub σ) (q.sub σ)

theorem ClauseBody.sub_lower (c : ClauseBody V) (σ : Nat → Atom V) :
    (c.sub σ).lower = c.lower.sub σ := by
  induction c generalizing σ <;> simp only [sub,lower,Clause.sub,Body.sub_lower, *]

theorem AtPort.sub (d : AtPort I Γ s p X) (a : Assign Γ Ψ σ) :
    AtPort I Ψ s (p.sub σ) X := by
  obtain ⟨_,body,row⟩ := d
  exact ⟨_,body.sub a,row⟩

/-- An ordinary substitution cannot introduce a second resume site. -/
theorem ClauseType.sub (d : ClauseType I A s Z B Γ t c) (a : Assign Γ Ψ σ) :
    ClauseType I A s Z B Ψ t (c.sub σ) := by
  induction d generalizing Ψ σ with
  | stop eq p => exact .stop eq (p.sub a)
  | resume v q => exact .resume (v.sub a) (q.sub (a.under _))
  | bind p row _ ih => exact .bind (p.sub a) row (ih (a.under _))
  | branch v _ _ ih jh => exact .branch (v.sub a) (ih a) (jh a)

end Koto.SourceEntry
