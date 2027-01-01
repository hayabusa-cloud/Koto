import Proof.KernelSource

namespace Koto.Kernel
variable {V : Type} {I : Interface V} {Γ Ψ : Context V} {σ : Nat → Atom V}

def Atom.sub (σ : Nat → Atom V) : Atom V → Atom V
  | .var i => σ i
  | .lit v => .lit v
  | .map f x => .map f (x.sub σ)
  | .pair f x y => .pair f (x.sub σ) (y.sub σ)

def under (σ : Nat → Atom V) : Nat → Atom V
  | 0 => .var 0
  | i+1 => (σ i).sub (fun j => .var (j+1))

def single (v : V) : Nat → Atom V
  | 0 => .lit v
  | i+1 => .var i

def Arguments.sub (σ : Nat → Atom V) : Arguments V → Arguments V
  | .nil => .nil
  | .cons a f xs => .cons (a.sub σ) f (xs.sub σ)

def Term.sub (σ : Nat → Atom V) : Term V → Term V
  | .ret a => .ret (a.sub σ)
  | .bind p q => .bind (p.sub σ) (q.sub (under σ))
  | .branch test a p q => .branch test (a.sub σ) (p.sub σ) (q.sub σ)
  | .perform o a => .perform o (a.sub σ)
  | .handle h p => .handle h (p.sub σ)
  | .call f a => .call f (a.sub σ)
  | .runPure e xs => .runPure e (xs.sub σ)
  | .action a => .action a

def Clause.sub (σ : Nat → Atom V) : Clause V → Clause V
  | .stop p => .stop (p.sub σ)
  | .resume a q => .resume (a.sub σ) (q.sub (under σ))
  | .bind p q => .bind (p.sub σ) (q.sub (under σ))
  | .branch test a p q => .branch test (a.sub σ) (p.sub σ) (q.sub σ)

def Assign (Γ Ψ : Context V) (σ : Nat → Atom V) :=
  ∀ i A, Γ[i]? = some A → Has Ψ (σ i) A

theorem Has.sub (ok : Has Γ a A) (ρ : Assign Γ Ψ σ) : Has Ψ (a.sub σ) A := by
  induction ok with
  | var h => exact ρ _ _ h
  | lit h => exact .lit h
  | map _ f ih => exact .map ih f
  | pair _ _ f ih jh => exact .pair ih jh f

theorem Arguments.Fits.sub (ok : Arguments.Fits Γ xs Δ) (ρ : Assign Γ Ψ σ) :
    Arguments.Fits Ψ (xs.sub σ) Δ := by
  induction ok with
  | nil => exact .nil
  | cons h f _ ih => exact .cons (h.sub ρ) f ih

theorem Assign.under (ρ : Assign Γ Ψ σ) (B) : Assign (B :: Γ) (B :: Ψ) (Kernel.under σ) := by
  intro i A h
  cases i with
  | zero =>
    cases Option.some.inj (show some B = some A from h)
    exact .var rfl
  | succ i =>
    exact (ρ i A h).sub (σ := fun j => .var (j+1)) (fun j _ eq => .var (by simpa using eq))

theorem assign_single {A : SortOf V} (h : A v) : Assign (A :: Γ) Γ (single v) := by
  intro i B eq
  cases i with
  | zero =>
    cases Option.some.inj (show some A = some B from eq)
    exact .lit h
  | succ i => exact .var eq

theorem Typed.sub (t : Typed I Γ d s p A u) (ρ : Assign Γ Ψ σ) :
    Typed I Ψ d s (p.sub σ) A u := by
  induction t generalizing Ψ σ with
  | ret h => exact .ret (h.sub ρ)
  | bind _ _ ih jh => exact .bind (ih ρ) (jh (ρ.under _))
  | branch h _ _ ih jh => exact .branch (h.sub ρ) (ih ρ) (jh ρ)
  | perform h row => exact .perform (h.sub ρ) row
  | handle _ row ih => exact .handle (ih ρ) row
  | call h f => exact .call (h.sub ρ) f
  | runPure h args => exact .runPure h (args.sub ρ)
  | action h => exact .action h

theorem Typed.beta (t : Typed I (A :: Γ) d s p B u) (v : A x) :
    Typed I Γ d s (p.sub (single x)) B u := t.sub (assign_single v)

theorem Arm.sub (t : Arm I A s Z B Γ u p) (ρ : Assign Γ Ψ σ) :
    Arm I A s Z B Ψ u (p.sub σ) := by
  induction t generalizing Ψ σ with
  | stop same h => exact .stop same (h.sub ρ)
  | resume a f => exact .resume (a.sub ρ) (f.sub (ρ.under _))
  | bind h _ ih => exact .bind (h.sub ρ) (ih (ρ.under _))
  | branch a _ _ ih jh => exact .branch (a.sub ρ) (ih ρ) (jh ρ)

/-- Old binders keep their original indices when fresh variables are
    appended. This is used on a closed saved context below a clause. -/
theorem Has.append (t : Has Γ a A) (extra : Context V) : Has (Γ ++ extra) a A := by
  induction t with
  | var h =>
    apply Has.var
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]
  | lit h => exact .lit h
  | map _ f ih => exact .map ih f
  | pair _ _ f ih jh => exact .pair ih jh f

theorem Arguments.Fits.append (t : Arguments.Fits Γ xs Δ) (extra : Context V) :
    Arguments.Fits (Γ ++ extra) xs Δ := by
  induction t with
  | nil => exact .nil
  | cons a f _ ih => exact .cons (a.append _) f ih

theorem Typed.append (t : Typed I Γ d s p A u) (extra : Context V) :
    Typed I (Γ ++ extra) d s p A u := by
  induction t with
  | ret h => exact .ret (h.append _)
  | bind _ _ ih jh => exact .bind ih jh
  | branch h _ _ ih jh => exact .branch (h.append _) ih jh
  | perform h row => exact .perform (h.append _) row
  | handle _ row ih => exact .handle ih row
  | call h f => exact .call (h.append _) f
  | runPure h args => exact .runPure h (args.append _)
  | action h => exact .action h

theorem Typed.weaken (t : Typed I Γ d s p A u) (ext : Sub d e) :
    Typed I Γ e s p A u := by
  induction t generalizing e with
  | ret h => exact .ret h
  | bind _ _ ih jh => exact .bind (ih ext) (jh ext)
  | branch h _ _ ih jh => exact .branch h (ih ext) (jh ext)
  | perform h row => exact .perform h (ext _ _ row)
  | handle h row _ => exact .handle h (row.trans ext)
  | call h f =>
    refine .call h fun v hv => ?_
    obtain ⟨arg,start,row,finish⟩ := f v hv
    exact ⟨arg,start,row.trans ext,finish⟩
  | runPure h args => exact .runPure h args
  | action h => exact .action h

end Koto.Kernel
