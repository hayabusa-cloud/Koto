import Proof.OwnedContext
import Proof.KernelUniform

/-! Ordinary arguments are reusable. The changing session and ownership
    live in the state, never inside a reusable predicate on arguments.
    The rule for a branch checks both arms at the same final state. -/
namespace Koto.SourceEntry
open Kernel
open Sequence (State Action)
variable {V : Type}

def empty : Row := fun _ _ => False
def union (d e : Row) : Row := fun o s => d o s ∨ e o s
def one (op : Op) (start : State) : Row := fun o s => o = op ∧ s = start
def seq (X Y : Port V) := {Y with effects := union X.effects Y.effects}

/-- The operation, delimiter and function tables are named by the
    source environment. Pure maps in this fragment are total. -/
inductive Body (V : Type) where
  | pure (a : Atom V) (sort : SortOf V)
  | letIn (a : Atom V) (sort : SortOf V) (body : Body V)
  | bind (p q : Body V)
  | map (p : Body V) (f : V → V) (sort : SortOf V)
  | thenDo (p q : Body V)
  | branch (test : V → Bool) (x : Atom V) (p q : Body V)
  | perform (o : Op) (x : Atom V)
  | handle (h : Nat) (p : Body V)
  | call (i : Nat) (x : Atom V)
  | eval (p : RecursiveFunctions.Term) (args : Arguments V) (ty : RecursiveFunctions.Ty)
  | action (a : Action)

def Body.lower : Body V → Term V
  | .pure a _ => .ret a
  | .letIn a _ q => .bind (.ret a) q.lower
  | .bind p q => .bind p.lower q.lower
  | .map p f _ => .bind p.lower (.ret (.map f (.var 0)))
  | .thenDo p q => .bind p.lower (q.lower.sub fun i => .var (i+1))
  | .branch b a p q => .branch b a p.lower q.lower
  | .perform o a => .perform o a
  | .handle h p => .handle h p.lower
  | .call i a => .call (fun _ => i) a
  | .eval p args _ => .runPure p args
  | .action a => .action a

inductive Derive (I : Interface V) : Context V → State → Body V → Port V → Prop where
  | pure : Has Γ a A → Derive I Γ s (.pure a A) ⟨empty,A,s⟩
  | letIn : Has Γ a A → Derive I (A :: Γ) s q Z → Derive I Γ s (.letIn a A q) Z
  | bind : Derive I Γ s p X → Derive I (X.result :: Γ) X.finish q Y →
      Derive I Γ s (.bind p q) (seq X Y)
  | map : Derive I Γ s p X → (∀ x, X.result x → B (f x)) →
      Derive I Γ s (.map p f B) ⟨X.effects,B,X.finish⟩
  | thenDo : Derive I Γ s p X → Derive I Γ X.finish q Y →
      Derive I Γ s (.thenDo p q) (seq X Y)
  | branch : Has Γ a A → Derive I Γ s p ⟨d,B,t⟩ → Derive I Γ s q ⟨e,B,t⟩ →
      Derive I Γ s (.branch b a p q) ⟨union d e,B,t⟩
  | perform : Has Γ a (I.input o) → Derive I Γ s (.perform o a) ⟨one o s,I.answer o,s⟩
  | handle : Derive I Γ s p X → Sub X.effects (I.region h).inside.effects →
      X.result = (I.region h).inside.result → X.finish = (I.region h).inside.finish →
      Derive I Γ s (.handle h p) (I.region h).outside
  | call : Has Γ a (I.fn i).input → Derive I Γ (I.fn i).start (.call i a)
      ⟨(I.fn i).effects,(I.fn i).result,(I.fn i).finish⟩
  | eval : RecursiveFunctions.Typed Δ e τ → Arguments.Fits Γ xs Δ →
      Derive I Γ s (.eval e xs τ) ⟨empty,I.eval τ,s⟩
  | action : a.Valid s t → Derive I Γ s (.action a) ⟨empty,I.reply a,t⟩

variable {I : Interface V} {Γ : Context V} {X Y : Port V}

/-- Synthesize the output for annotated terms, separately from checking
    value and row premises. Both arms must type at the same state. -/
def Body.summary (I : Interface V) : Body V → State → Option (Port V)
  | .pure _ A, s => some ⟨empty,A,s⟩
  | .letIn _ _ q, s => q.summary I s
  | .bind p q, s | .thenDo p q, s => do
    let x ← p.summary I s
    return seq x (← q.summary I x.finish)
  | .map p _ B, s => do
    let x ← p.summary I s
    return ⟨x.effects,B,x.finish⟩
  | .branch _ _ p q, s => do
    let x ← p.summary I s
    let y ← q.summary I s
    return ⟨union x.effects y.effects,x.result,x.finish⟩
  | .perform o _, s => some ⟨one o s,I.answer o,s⟩
  | .handle h _, _ => some (I.region h).outside
  | .call i _, _ => some ⟨(I.fn i).effects,(I.fn i).result,(I.fn i).finish⟩
  | .eval _ _ τ, s => some ⟨empty,I.eval τ,s⟩
  | .action a, s => (a.advance s).map fun t => ⟨empty,I.reply a,t⟩

theorem Derive.summary (d : Derive I Γ s p X) : p.summary I s = some X := by
  induction d with
  | pure | perform | handle | call | eval => rfl
  | letIn _ _ ih => exact ih
  | bind _ _ ih jh | thenDo _ _ ih jh | branch _ _ _ ih jh =>
    simp [Body.summary,ih,jh,seq]
  | map _ _ ih => simp [Body.summary,ih]
  | action ok => simp [Body.summary,Action.advance_iff.mpr ok]

theorem Derive.unique (d : Derive I Γ s p X) (other : Derive I Ψ s p Y) : X = Y :=
  Option.some.inj (d.summary.symm.trans other.summary)

theorem Derive.lower (d : Derive I Γ s p X) :
    Typed I Γ X.effects s p.lower X.result X.finish := by
  induction d with
  | pure a => exact .ret a
  | letIn a _ ih => exact .bind (.ret a) ih
  | bind _ _ ih jh => exact .bind (ih.weaken fun _ _ => Or.inl) (jh.weaken fun _ _ => Or.inr)
  | map _ f ih => exact .bind ih (.ret (.map (.var rfl) f))
  | thenDo _ _ ih jh =>
    exact .bind (ih.weaken fun _ _ => Or.inl)
      ((jh.sub (fun _ _ h => .var (by simpa using h))).weaken fun _ _ => Or.inr)
  | branch a _ _ ih jh =>
    exact .branch a (ih.weaken fun _ _ => Or.inl) (jh.weaken fun _ _ => Or.inr)
  | perform a => exact .perform a ⟨rfl,rfl⟩
  | handle _ row result stop ih =>
    exact .handle (result ▸ stop ▸ ih.weaken row) (.refl _)
  | call a => exact .call a fun _ h => ⟨h,rfl,.refl _,rfl,rfl⟩
  | eval e args => exact .runPure e args
  | action ok => exact .action ok

/-- Generate the remaining obligations from raw syntax. Sorts, equality
    between predicates and contracts for opaque functions are logical
    constraints, so this is not a decision procedure for arbitrary hosts. -/
def Body.check (I : Interface V) : Body V → Context V → State → Prop
  | .pure a A, Γ, _ => Has Γ a A
  | .letIn a A q, Γ, s => Has Γ a A ∧ q.check I (A :: Γ) s
  | .bind p q, Γ, s => p.check I Γ s ∧
      ∃ X, p.summary I s = some X ∧ q.check I (X.result :: Γ) X.finish
  | .thenDo p q, Γ, s => p.check I Γ s ∧
      ∃ X, p.summary I s = some X ∧ q.check I Γ X.finish
  | .map p f B, Γ, s => p.check I Γ s ∧
      ∃ X, p.summary I s = some X ∧ ∀ v, X.result v → B (f v)
  | .branch _ a p q, Γ, s => (∃ A, Has Γ a A) ∧ p.check I Γ s ∧ q.check I Γ s ∧
      ∃ X Y, p.summary I s = some X ∧ q.summary I s = some Y ∧
        X.result = Y.result ∧ X.finish = Y.finish
  | .perform o a, Γ, _ => Has Γ a (I.input o)
  | .handle h p, Γ, s => p.check I Γ s ∧ ∃ X, p.summary I s = some X ∧
      Sub X.effects (I.region h).inside.effects ∧
      X.result = (I.region h).inside.result ∧ X.finish = (I.region h).inside.finish
  | .call i a, Γ, s => Has Γ a (I.fn i).input ∧ s = (I.fn i).start
  | .eval p xs τ, Γ, _ => ∃ Δ, RecursiveFunctions.Typed Δ p τ ∧ Arguments.Fits Γ xs Δ
  | .action a, _, s => ∃ t, a.advance s = some t

theorem Derive.check (d : Derive I Γ s p X) : p.check I Γ s := by
  induction d with
  | pure h | perform h => exact h
  | letIn a _ ih => exact ⟨a,ih⟩
  | bind p _ ih jh | thenDo p _ ih jh => exact ⟨ih,_,p.summary,jh⟩
  | map p f ih => exact ⟨ih,_,p.summary,f⟩
  | branch a p q ih jh => exact ⟨⟨_,a⟩,ih,jh,_,_,p.summary,q.summary,rfl,rfl⟩
  | handle p row A stop ih => exact ⟨ih,_,p.summary,row,A,stop⟩
  | call arg => exact ⟨arg,rfl⟩
  | eval ty args => exact ⟨_,ty,args⟩
  | action ok => exact ⟨_,Action.advance_iff.mpr ok⟩

theorem Body.derive (p : Body V) (h : p.check I Γ s) : ∃ X, Derive I Γ s p X := by
  induction p generalizing Γ s with
  | pure => exact ⟨_,.pure h⟩
  | letIn _ _ _ ih =>
    obtain ⟨_,d⟩ := ih h.2
    exact ⟨_,.letIn h.1 d⟩
  | bind _ _ ih jh | thenDo _ _ ih jh =>
    obtain ⟨_,d⟩ := ih h.1
    obtain ⟨_,eq,next⟩ := h.2
    cases Option.some.inj (d.summary.symm.trans eq)
    obtain ⟨_,q⟩ := jh next
    first | exact ⟨_,.bind d q⟩ | exact ⟨_,.thenDo d q⟩
  | map _ _ _ ih =>
    obtain ⟨_,d⟩ := ih h.1
    obtain ⟨_,eq,f⟩ := h.2
    cases Option.some.inj (d.summary.symm.trans eq)
    exact ⟨_,.map d f⟩
  | branch _ _ _ _ ih jh =>
    obtain ⟨⟨_,a⟩,l,r,⟨_,_,_⟩,⟨_,_,_⟩,ex,ey,eq,stop⟩ := h
    obtain ⟨_,p⟩ := ih l
    obtain ⟨_,q⟩ := jh r
    cases Option.some.inj (p.summary.symm.trans ex)
    cases Option.some.inj (q.summary.symm.trans ey)
    simp only at eq stop
    subst_vars
    exact ⟨_,.branch a p q⟩
  | perform => exact ⟨_,.perform h⟩
  | handle _ _ ih =>
    obtain ⟨_,p⟩ := ih h.1
    obtain ⟨_,eq,row,result,stop⟩ := h.2
    cases Option.some.inj (p.summary.symm.trans eq)
    exact ⟨_,.handle p row result stop⟩
  | call =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨_,.call a⟩
  | eval =>
    obtain ⟨_,ty,args⟩ := h
    exact ⟨_,.eval ty args⟩
  | action =>
    obtain ⟨_,ok⟩ := h
    exact ⟨_,.action (Action.advance_iff.mp ok)⟩

theorem body_iff {p : Body V} : Derive I Γ s p X ↔
    p.check I Γ s ∧ p.summary I s = some X := by
  refine ⟨fun d => ⟨d.check,d.summary⟩,?_⟩
  rintro ⟨ok,eq⟩
  obtain ⟨_,d⟩ := p.derive ok
  cases Option.some.inj (d.summary.symm.trans eq)
  exact d

end Koto.SourceEntry
