import Proof.KernelProjection

/-! Context typing is independent of the code placed in the hole.
    In particular a clause can resume with a variable of an empty sort. -/
namespace Koto.Kernel.Joint
open Sequence (State)
variable {V U : Type} {I : Signature V U}

/-- The stack consumes one port and produces another. The innermost
    computation can still be open when a clause is filled. -/
inductive Stacks (I : Signature V U) (X : Port (V × U)) :
    Stack V → Stack U → Port (V × U) → Prop where
  | nil : Stacks I X [] [] X
  | bind : Stacks I X ks js Y →
      Terms I [Y.result] Y.effects Y.finish p q A t →
      Stacks I X (.bind p :: ks) (.bind q :: js) ⟨Y.effects,A,t⟩
  | handle : Stacks I X ks js (I.region h).inside → Sub (I.region h).outside.effects d →
      Stacks I X (.handler h :: ks) (.handler h :: js)
        ⟨d,(I.region h).outside.result,(I.region h).outside.finish⟩
  | weaken : Stacks I X ks js Y → Sub Y.effects d →
      Stacks I X ks js { Y with effects := d }

variable {X Y Z : Port (V × U)}

theorem Stacks.plug (k : Stacks I X ks js Z) (h : Terms I Γ X.effects s p q X.result X.finish) :
    Terms I Γ Z.effects s (Kernel.plug ks p) (Kernel.plug js q) Z.result Z.finish := by
  induction k with
  | nil => exact h
  | bind _ tail ih => exact .bind ih (tail.append Γ)
  | handle _ row ih => exact .handle ih row
  | weaken _ row ih => exact ih.weaken row

theorem Stacks.holes (k : Stacks I X ks js Z) :
    Hole I.first ks (fst.sort X.result) X.finish (fst.port Z) ∧
    Hole I.second js (snd.sort X.result) X.finish (snd.port Z) := by
  induction k with
  | nil => exact ⟨fun _ _ a => .ret a,fun _ _ a => .ret a⟩
  | bind _ tail ih =>
    exact ⟨fun Γ _ a => .bind (ih.1 Γ _ a) (tail.project.1.append Γ),
      fun Γ _ a => .bind (ih.2 Γ _ a) (tail.project.2.append Γ)⟩
  | handle _ row ih =>
    exact ⟨fun Γ _ a => .handle (ih.1 Γ _ a) row,fun Γ _ a => .handle (ih.2 Γ _ a) row⟩
  | weaken _ row ih => exact ⟨ih.1.weaken row,ih.2.weaken row⟩

theorem Stacks.capture {h : Nat} {m : Depth}
    (k : Stacks I X ks js (I.region h).inside)
    (pass : m = .shallow → Sub (I.region h).inside.effects (I.region h).outside.effects) :
    Stacks I X (Kernel.capture m h ks) (Kernel.capture m h js)
      {m.select (I.region h).inside (I.region h).outside with effects := (I.region h).outside.effects} := by
  cases m with
  | shallow => exact k.weaken (pass rfl)
  | deep => exact k.handle (.refl _)

theorem Arms.fill (h : Arms I X.result X.finish Z Y Γ s a b)
    (k : Stacks I X ks js {Z with effects := Y.effects}) :
    Terms I Γ Y.effects s (a.fill ks) (b.fill js) Y.result Y.finish := by
  induction h with
  | stop _ p => exact p
  | resume a p => exact .bind (k.plug (.ret a)) p
  | bind p _ ih => exact .bind p ih
  | branch a f _ _ ih jh => exact .branch a f ih jh

/-- Only requests admitted at the delimiter have a lookup obligation. -/
inductive Lookup (I : Signature V U) (o : Op) (s : State) (X Y : Port (V × U)) :
    Option (Depth × Clause V) → Option (Depth × Clause U) → Prop where
  | forward : Y.effects o s → Lookup I o s X Y none none
  | cut : (m = .shallow → Sub X.effects Y.effects) →
      Arms I (I.answer o) s (m.select X Y) Y [I.input o] s c e →
      Lookup I o s X Y (some (m,c)) (some (m,e))

structure Definitions (word : Option Sequence.Session) (I : Signature V U)
    (P : Program V) (Q : Program U) : Prop where
  code : ∀ i j, I.left i = I.right j → ∀ x y, (I.fn (I.left i)).input (x,y) → ∃ u,
    Entry word (I.fn (I.left i)).start u ((P.code i).sub (single x)) ∧
    Entry word (I.fn (I.left i)).start u ((Q.code j).sub (single y)) ∧
    Terms I [] (I.fn (I.left i)).effects u ((P.code i).sub (single x))
      ((Q.code j).sub (single y)) (I.fn (I.left i)).result (I.fn (I.left i)).finish
  returns : ∀ h, Terms I [(I.region h).inside.result] (I.region h).outside.effects
    (I.region h).inside.finish (P.handler h).onReturn (Q.handler h).onReturn
    (I.region h).outside.result (I.region h).outside.finish
  lookup : ∀ h o s, (I.region h).inside.effects o s →
    Lookup I o s (I.region h).inside (I.region h).outside
      ((P.handler h).lookup o) ((Q.handler h).lookup o)
  pureValue : ∀ z τ, RecursiveFunctions.Value z → RecursiveFunctions.Typed [] z τ →
    I.eval τ (P.pureValue z,Q.pureValue z)
  reply : ∀ a b, I.reply a (P.reply a b,Q.reply a b)

end Koto.Kernel.Joint
