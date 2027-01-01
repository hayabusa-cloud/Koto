import Proof.KernelSites

/-! Change the representation of private values in an open program.
    The relation can be many-to-many. A primitive must respect it only
    where the primitive observes values. No future runs are premises. -/
namespace Koto.Kernel.Relational

variable {V U W : Type}

inductive Match (R : V → U → Prop) : Option V → Option U → Prop where
  | none : Match R none none
  | both : R a b → Match R (some a) (some b)

inductive Atoms (R : V → U → Prop) : Atom V → Atom U → Prop where
  | var : Atoms R (.var i) (.var i)
  | lit : R x y → Atoms R (.lit x) (.lit y)
  | map : (∀ x y, R x y → R (f x) (g y)) → Atoms R a b →
      Atoms R (.map f a) (.map g b)
  | pair : (∀ x y u v, R x y → R u v → R (f x u) (g y v)) →
      Atoms R a b → Atoms R c d → Atoms R (.pair f a c) (.pair g b d)

inductive Operands (R : V → U → Prop) : Arguments V → Arguments U → Prop where
  | nil : Operands R .nil .nil
  | cons : Atoms R a b → (∀ x y, R x y → f x = g y) → Operands R xs ys →
      Operands R (.cons a f xs) (.cons b g ys)

inductive Terms (R : V → U → Prop) : Term V → Term U → Prop where
  | ret : Atoms R a b → Terms R (.ret a) (.ret b)
  | bind : Terms R p q → Terms R u v → Terms R (.bind p u) (.bind q v)
  | branch : (∀ x y, R x y → f x = g y) → Atoms R a b → Terms R p q → Terms R u v →
      Terms R (.branch f a p u) (.branch g b q v)
  | perform : Atoms R a b → Terms R (.perform o a) (.perform o b)
  | handle : Terms R p q → Terms R (.handle h p) (.handle h q)
  | call : (∀ x y, R x y → f x = g y) → Atoms R a b → Terms R (.call f a) (.call g b)
  | runPure : Operands R xs ys → Terms R (.runPure e xs) (.runPure e ys)
  | action : Terms R (.action a) (.action a)

inductive Arms (R : V → U → Prop) : Clause V → Clause U → Prop where
  | stop : Terms R p q → Arms R (.stop p) (.stop q)
  | resume : Atoms R a b → Terms R p q → Arms R (.resume a p) (.resume b q)
  | bind : Terms R p q → Arms R u v → Arms R (.bind p u) (.bind q v)
  | branch : (∀ x y, R x y → f x = g y) → Atoms R a b → Arms R p q → Arms R u v →
      Arms R (.branch f a p u) (.branch g b q v)

inductive Frames (R : V → U → Prop) : Stack V → Stack U → Prop where
  | nil : Frames R [] []
  | bind : Terms R p q → Frames R ks js → Frames R (.bind p :: ks) (.bind q :: js)
  | handler : Frames R ks js → Frames R (.handler h :: ks) (.handler h :: js)

inductive Clauses (R : V → U → Prop) :
    Option (Depth × Clause V) → Option (Depth × Clause U) → Prop where
  | none : Clauses R none none
  | some : Arms R p q → Clauses R (some (m,p)) (some (m,q))

structure Programs (R : V → U → Prop) (P : Program V) (Q : Program U) : Prop where
  code : ∀ i, Terms R (P.code i) (Q.code i)
  returns : ∀ h, Terms R (P.handler h).onReturn (Q.handler h).onReturn
  cuts : ∀ h o, Clauses R ((P.handler h).lookup o) ((Q.handler h).lookup o)
  pureValue : ∀ e, R (P.pureValue e) (Q.pureValue e)
  reply : ∀ a b, R (P.reply a b) (Q.reply a b)

variable {R : V → U → Prop} {P : Program V} {Q : Program U}

def Env (R : V → U → Prop) (σ : Nat → Atom V) (τ : Nat → Atom U) :=
  ∀ i, Atoms R (σ i) (τ i)

theorem Atoms.read (ok : Atoms R a b) : Match R a.read b.read := by
  induction ok with
  | var => exact .none
  | lit r => exact .both r
  | @map _ _ a b f _ ih =>
    simp only [Atom.read]
    generalize a.read = x, b.read = y at *
    cases ih with
    | none => exact .none
    | both r => exact .both (f _ _ r)
  | @pair _ _ a b c d f _ _ ih jh =>
    simp only [Atom.read]
    generalize a.read = x, b.read = y, c.read = z, d.read = w at *
    cases ih with
    | none => exact .none
    | both r =>
      cases jh with
      | none => exact .none
      | both s => exact .both (f _ _ _ _ r s)

theorem Atoms.sub (ok : Atoms R a b) (ρ : Env R σ τ) : Atoms R (a.sub σ) (b.sub τ) := by
  induction ok with
  | var => exact ρ _
  | lit h => exact .lit h
  | map f _ ih => exact .map f ih
  | pair f _ _ ih jh => exact .pair f ih jh

theorem Operands.read (h : Operands R xs ys) : xs.read = ys.read := by
  induction h with
  | nil => rfl
  | @cons a b _ _ _ _ atoms projects _ ih =>
    simp only [Arguments.read,ih]
    have r := atoms.read
    generalize a.read = x, b.read = y at *
    cases r with
    | none => rfl
    | both rel => simp only [Option.bind_some,projects _ _ rel]

theorem Operands.close (h : Operands R xs ys) (e) : xs.close e = ys.close e := by
  have r := h.read
  cases h with
  | nil => rfl
  | cons => simp only [Arguments.close,r]

theorem Operands.sub (h : Operands R xs ys) (ρ : Env R σ τ) :
    Operands R (xs.sub σ) (ys.sub τ) := by
  induction h with
  | nil => exact .nil
  | cons a f _ ih => exact .cons (a.sub ρ) f ih

theorem Env.under (ρ : Env R σ τ) : Env R (Kernel.under σ) (Kernel.under τ) := by
  intro i
  cases i with
  | zero => exact .var
  | succ i => exact (ρ i).sub fun _ => .var

theorem single_env (r : R x y) : Env R (single x) (single y) := by
  intro i
  cases i with
  | zero => exact .lit r
  | succ => exact .var

theorem Terms.sub (ok : Terms R p q) (ρ : Env R σ τ) : Terms R (p.sub σ) (q.sub τ) := by
  induction ok generalizing σ τ with
  | ret a => exact .ret (a.sub ρ)
  | bind _ _ ih jh => exact .bind (ih ρ) (jh ρ.under)
  | branch f a _ _ ih jh => exact .branch f (a.sub ρ) (ih ρ) (jh ρ)
  | perform a => exact .perform (a.sub ρ)
  | handle _ ih => exact .handle (ih ρ)
  | call f a => exact .call f (a.sub ρ)
  | runPure args => exact .runPure (args.sub ρ)
  | action => exact .action

theorem Arms.sub (ok : Arms R p q) (ρ : Env R σ τ) : Arms R (p.sub σ) (q.sub τ) := by
  induction ok generalizing σ τ with
  | stop b => exact .stop (b.sub ρ)
  | resume a b => exact .resume (a.sub ρ) (b.sub ρ.under)
  | bind b _ ih => exact .bind (b.sub ρ) (ih ρ.under)
  | branch f a _ _ ih jh => exact .branch f (a.sub ρ) (ih ρ) (jh ρ)

theorem Frames.plug (ok : Frames R ks js) (term : Terms R p q) :
    Terms R (Kernel.plug ks p) (Kernel.plug js q) := by
  induction ok with
  | nil => exact term
  | bind h _ ih => exact .bind ih h
  | handler _ ih => exact .handle ih

theorem Frames.capture (ok : Frames R ks js) (m : Depth) (h : Nat) :
    Frames R (Kernel.capture m h ks) (Kernel.capture m h js) := by
  cases m
  · exact ok
  · exact .handler ok

theorem Arms.fill (ok : Arms R p q) (frames : Frames R ks js) :
    Terms R (p.fill ks) (q.fill js) := by
  induction ok with
  | stop b => exact b
  | resume a b => exact .bind (frames.plug (.ret a)) b
  | bind b _ ih => exact .bind b ih
  | branch f a _ _ ih jh => exact .branch f a ih jh

inductive Decisions (R : V → U → Prop) : Decision V → Decision U → Prop where
  | done : R x y → Decisions R (.done x) (.done y)
  | next : Terms R p q → Decisions R (.next p) (.next q)
  | save : R x y → Frames R ks js → Decisions R (.save o x ks) (.save o y js)
  | action : Frames R ks js → Decisions R (.action a ks) (.action a js)
  | invalid : Decisions R .invalid .invalid

theorem inspection (env : Programs R P Q) (h : Terms R p q) :
    Decisions R (inspect P p) (inspect Q q) := by
  induction h with
  | @ret x y a =>
    simp only [inspect]
    have h := a.read
    generalize x.read = first, y.read = second at *
    cases h with
    | none => exact .invalid
    | both r => exact .done r
  | @call _ _ x y f a =>
    simp only [inspect]
    have h := a.read
    generalize x.read = first, y.read = second at *
    cases h with
    | none => exact .invalid
    | both r => simp only [f _ _ r]; exact .next ((env.code _).sub (single_env r))
  | @branch _ _ x y _ _ _ _ f a yes no _ _ =>
    simp only [inspect]
    have h := a.read
    generalize x.read = first, y.read = second at *
    cases h with
    | none => exact .invalid
    | both r =>
      simp only [f _ _ r]
      split
      · exact .next yes
      · exact .next no
  | @perform x y _ a =>
    simp only [inspect]
    have h := a.read
    generalize x.read = first, y.read = second at *
    cases h with
    | none => exact .invalid
    | both r => exact .save r .nil
  | action => exact .action .nil
  | @runPure _ ys e args =>
    simp only [inspect,args.close e]
    cases ys.close e with
    | none => exact .invalid
    | some z =>
      dsimp only
      cases Pure.tick z with
      | invalid => exact .invalid
      | value => exact .next (.ret (.lit (env.pureValue z)))
      | next => exact .next (.runPure .nil)
  | @bind p q _ _ _ k ih _ =>
    simp only [inspect]
    generalize inspect P p = left, inspect Q q = right at *
    cases ih with
    | done r => exact .next (k.sub (single_env r))
    | next t => exact .next (.bind t k)
    | save r frames => exact .save r (.bind k frames)
    | action frames => exact .action (.bind k frames)
    | invalid => exact .invalid
  | @handle p q h _ ih =>
    simp only [inspect]
    generalize inspect P p = left, inspect Q q = right at *
    cases ih with
    | done r => exact .next ((env.returns h).sub (single_env r))
    | next t => exact .next (.handle t)
    | @save _ _ _ _ o r frames =>
      have lookup := env.cuts h o
      simp only
      generalize (P.handler h).lookup o = a, (Q.handler h).lookup o = b at *
      cases lookup with
      | none => exact .save r (.handler frames)
      | some arm =>
        exact .next ((arm.sub (single_env r)).fill (frames.capture _ _))
    | action frames => exact .action (.handler frames)
    | invalid => exact .invalid

end Koto.Kernel.Relational
