import Proof.KernelAdequacy

/-! A sort on pairs interprets a type at two implementations. Each
    observer has to agree only on the sort of its own operands. -/
namespace Koto.Kernel.Joint
open Sequence (State)

/-- Each implementation maps a physical code address to a method of the
    shared interface. The two address spaces need not coincide. -/
structure Signature (V U : Type) extends Interface (V × U) where
  left : Nat → Nat
  right : Nat → Nat

variable {V U : Type}

inductive Atoms (Γ : Context (V × U)) : Atom V → Atom U → SortOf (V × U) → Prop where
  | var : Γ[i]? = some A → Atoms Γ (.var i) (.var i) A
  | lit : A (x,y) → Atoms Γ (.lit x) (.lit y) A
  | map : Atoms Γ a b A → (∀ x y, A (x,y) → B (f x,g y)) →
      Atoms Γ (.map f a) (.map g b) B
  | pair : Atoms Γ a b A → Atoms Γ c e B →
      (∀ x y u v, A (x,y) → B (u,v) → C (f x u,g y v)) →
      Atoms Γ (.pair f a c) (.pair g b e) C

inductive Args (Γ : Context (V × U)) :
    Arguments V → Arguments U → RecursiveFunctions.Context → Prop where
  | nil : Args Γ .nil .nil []
  | cons : Atoms Γ a b A → (∀ x y, A (x,y) → f x = g y ∧
      RecursiveFunctions.Value (f x) ∧ RecursiveFunctions.Typed [] (f x) τ) →
      Args Γ xs ys Δ → Args Γ (.cons a f xs) (.cons b g ys) (τ :: Δ)

inductive Terms (I : Signature V U) : Context (V × U) → Row → State →
    Term V → Term U → SortOf (V × U) → State → Prop where
  | ret : Atoms Γ a b A → Terms I Γ d s (.ret a) (.ret b) A s
  | bind : Terms I Γ d s p q A u → Terms I (A :: Γ) d u k l B t →
      Terms I Γ d s (.bind p k) (.bind q l) B t
  | branch : Atoms Γ a b A → (∀ x y, A (x,y) → f x = g y) →
      Terms I Γ d s p q B t → Terms I Γ d s k l B t →
      Terms I Γ d s (.branch f a p k) (.branch g b q l) B t
  | perform : Atoms Γ a b (I.input o) → d o s →
      Terms I Γ d s (.perform o a) (.perform o b) (I.answer o) s
  | handle : Terms I Γ (I.region h).inside.effects s p q (I.region h).inside.result
        (I.region h).inside.finish → Sub (I.region h).outside.effects d →
      Terms I Γ d s (.handle h p) (.handle h q) (I.region h).outside.result
        (I.region h).outside.finish
  | call : Atoms Γ a b A → (∀ x y, A (x,y) → I.left (f x) = I.right (g y) ∧
      (I.fn (I.left (f x))).input (x,y) ∧ (I.fn (I.left (f x))).start = s ∧
      Sub (I.fn (I.left (f x))).effects d ∧ (I.fn (I.left (f x))).result = B ∧
      (I.fn (I.left (f x))).finish = t) →
      Terms I Γ d s (.call f a) (.call g b) B t
  | runPure : RecursiveFunctions.Typed Δ e τ → Args Γ xs ys Δ →
      Terms I Γ d s (.runPure e xs) (.runPure e ys) (I.eval τ) s
  | action : a.Valid s t → Terms I Γ d s (.action a) (.action a) (I.reply a) t

inductive Arms (I : Signature V U) (answer : SortOf (V × U)) (cut : State)
    (Z B : Port (V × U)) : Context (V × U) → State → Clause V → Clause U → Prop where
  | stop : cut = Z.finish → Terms I Γ B.effects s p q B.result B.finish →
      Arms I answer cut Z B Γ s (.stop p) (.stop q)
  | resume : Atoms Γ a b answer →
      Terms I (Z.result :: Γ) B.effects Z.finish p q B.result B.finish →
      Arms I answer cut Z B Γ cut (.resume a p) (.resume b q)
  | bind : Terms I Γ B.effects s p q A u → Arms I answer cut Z B (A :: Γ) u k l →
      Arms I answer cut Z B Γ s (.bind p k) (.bind q l)
  | branch : Atoms Γ a b A → (∀ x y, A (x,y) → f x = g y) →
      Arms I answer cut Z B Γ s p q → Arms I answer cut Z B Γ s k l →
      Arms I answer cut Z B Γ s (.branch f a p k) (.branch g b q l)

variable {I : Signature V U} {Γ Ψ : Context (V × U)} {σ : Nat → Atom V} {τ : Nat → Atom U}

def Assign (Γ Ψ : Context (V × U)) (σ : Nat → Atom V) (τ : Nat → Atom U) :=
  ∀ i A, Γ[i]? = some A → Atoms Ψ (σ i) (τ i) A

theorem Atoms.sub (ok : Atoms Γ a b A) (ρ : Assign Γ Ψ σ τ) :
    Atoms Ψ (a.sub σ) (b.sub τ) A := by
  induction ok with
  | var h => exact ρ _ _ h
  | lit h => exact .lit h
  | map _ f ih => exact .map ih f
  | pair _ _ f ih jh => exact .pair ih jh f

theorem Args.sub (ok : Args Γ xs ys Δ) (ρ : Assign Γ Ψ σ τ) :
    Args Ψ (xs.sub σ) (ys.sub τ) Δ := by
  induction ok with
  | nil => exact .nil
  | cons h f _ ih => exact .cons (h.sub ρ) f ih

theorem Assign.under (ρ : Assign Γ Ψ σ τ) (B) :
    Assign (B :: Γ) (B :: Ψ) (Kernel.under σ) (Kernel.under τ) := by
  intro i A h
  cases i with
  | zero => cases Option.some.inj (show some B = some A from h); exact .var rfl
  | succ i =>
    exact (ρ i A h).sub (σ := fun j => .var (j+1)) (τ := fun j => .var (j+1))
      (fun j _ eq => .var (by simpa using eq))

theorem assign_single {A : SortOf (V × U)} (h : A (x,y)) :
    Assign (A :: Γ) Γ (single x) (single y) := by
  intro i B eq
  cases i with
  | zero => cases Option.some.inj (show some A = some B from eq); exact .lit h
  | succ i => exact .var eq

theorem Terms.sub (ok : Terms I Γ d s p q A t) (ρ : Assign Γ Ψ σ τ) :
    Terms I Ψ d s (p.sub σ) (q.sub τ) A t := by
  induction ok generalizing Ψ σ τ with
  | ret h => exact .ret (h.sub ρ)
  | bind _ _ ih jh => exact .bind (ih ρ) (jh (ρ.under _))
  | branch h f _ _ ih jh => exact .branch (h.sub ρ) f (ih ρ) (jh ρ)
  | perform h row => exact .perform (h.sub ρ) row
  | handle _ row ih => exact .handle (ih ρ) row
  | call h f => exact .call (h.sub ρ) f
  | runPure h args => exact .runPure h (args.sub ρ)
  | action h => exact .action h

theorem Terms.beta (ok : Terms I (A :: Γ) d s p q B t) (v : A (x,y)) :
    Terms I Γ d s (p.sub (single x)) (q.sub (single y)) B t := ok.sub (assign_single v)

theorem Arms.sub (ok : Arms I A s Z B Γ u c e) (ρ : Assign Γ Ψ σ τ) :
    Arms I A s Z B Ψ u (c.sub σ) (e.sub τ) := by
  induction ok generalizing Ψ σ τ with
  | stop same h => exact .stop same (h.sub ρ)
  | resume a f => exact .resume (a.sub ρ) (f.sub (ρ.under _))
  | bind h _ ih => exact .bind (h.sub ρ) (ih (ρ.under _))
  | branch a f _ _ ih jh => exact .branch (a.sub ρ) f (ih ρ) (jh ρ)

theorem Atoms.append (ok : Atoms Γ a b A) (extra : Context (V × U)) :
    Atoms (Γ ++ extra) a b A := by
  induction ok with
  | var h =>
    apply Atoms.var
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]
  | lit h => exact .lit h
  | map _ f ih => exact .map ih f
  | pair _ _ f ih jh => exact .pair ih jh f

theorem Args.append (ok : Args Γ xs ys Δ) (extra : Context (V × U)) :
    Args (Γ ++ extra) xs ys Δ := by
  induction ok with
  | nil => exact .nil
  | cons a f _ ih => exact .cons (a.append _) f ih

theorem Terms.append (ok : Terms I Γ d s p q A t) (extra : Context (V × U)) :
    Terms I (Γ ++ extra) d s p q A t := by
  induction ok with
  | ret h => exact .ret (h.append _)
  | bind _ _ ih jh => exact .bind ih jh
  | branch h f _ _ ih jh => exact .branch (h.append _) f ih jh
  | perform h row => exact .perform (h.append _) row
  | handle _ row ih => exact .handle ih row
  | call h f => exact .call (h.append _) f
  | runPure h args => exact .runPure h (args.append _)
  | action h => exact .action h

theorem Terms.weaken (ok : Terms I Γ d s p q A t) (ext : Sub d e) :
    Terms I Γ e s p q A t := by
  induction ok generalizing e with
  | ret h => exact .ret h
  | bind _ _ ih jh => exact .bind (ih ext) (jh ext)
  | branch h f _ _ ih jh => exact .branch h f (ih ext) (jh ext)
  | perform h row => exact .perform h (ext _ _ row)
  | handle h row _ => exact .handle h (row.trans ext)
  | call h f =>
    refine .call h fun x y hx => ?_
    obtain ⟨addr,arg,start,row,finish⟩ := f x y hx
    exact ⟨addr,arg,start,row.trans ext,finish⟩
  | runPure h args => exact .runPure h args
  | action h => exact .action h

end Koto.Kernel.Joint
