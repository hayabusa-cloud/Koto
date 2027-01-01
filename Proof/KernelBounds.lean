import Proof.KernelTrace
import Proof.UsagePreservation

/-! A bounded abstraction in the pure arrow language has one annotated
    body. Only usages admitted by the named family are quantified here.
    Instantiation commutes with erasure and gives a typed computation
    that can occur under effectful binds and delimiters. -/
namespace Koto.Kernel
open RecursiveFunctions (Ty Value)
open RecursiveFunctions.Usage (Code Mode Scope Valid kind extend)

structure Bound where
  admits : Mode → Prop
  satisfies : Ty → Prop

def Bound.accepts (F : Bound) (κ : Scope) (a : Ty) :=
  F.satisfies a ∧ ∃ u, kind a κ = some u ∧ F.admits u

structure Scheme (F : Bound) (κ : Scope) (body : Code Δ b) (usage : Mode) : Prop where
  value : Value body.term
  uniform : ∀ u, F.admits u → kind b (extend (some u) κ) = some usage ∧
    Valid (extend (some u) κ) body

variable {V : Type} {I : Interface V} {P : Program V}
  {b a : Ty} {body : Code [] b} {F : Bound} {κ : Scope}

theorem Scheme.specialize {body : Code (RecursiveFunctions.shift Δ) b}
    (all : Scheme F κ body usage) (accept : F.accepts κ a) :
    kind (b.inst a) κ = some usage ∧
    ∃ result : Code Δ (b.inst a), result.term = body.term ∧ Valid κ result := by
  obtain ⟨_,u,formed,admit⟩ := accept
  obtain ⟨same,ok⟩ := all.uniform u admit
  let specialized := body.instantiate a
  exact ⟨by rw [RecursiveFunctions.Usage.kind_inst,formed,same],
    specialized.code,specialized.term,specialized.valid κ (by rw [formed]; exact ok)⟩

/-- The same runtime redex is used for every admissible type argument. -/
theorem Scheme.instantiate (all : Scheme F κ body usage) (accept : F.accepts κ a) :
    let redex : Term V := .eval (.inst (.tabs body.term))
    let result : Term V := .eval body.term
    Typed I Γ d s redex (I.eval (b.inst a)) s ∧ Step P redex result ∧
    Typed I Γ d s result (I.eval (b.inst a)) s := by
  obtain ⟨_,u,_,admit⟩ := accept
  have arg := (all.uniform u admit).2.typed
  have erased : RecursiveFunctions.Typed [] (.inst (.tabs body.term)) (b.inst a) :=
    .inst (ctx := []) (b := b) (.tabs all.value arg) a
  have step := RecursiveFunctions.Step.typeBeta all.value
  exact ⟨.eval erased,.eval step,.eval (RecursiveFunctions.preservation step erased)⟩

/-- Specializing a bounded function does not change the number of
    computational steps of an application. The type argument disappears
    while the usage derivation is retained through every finite prefix. -/
theorem Scheme.application {r : Ty} {fn : Code [] (.arr b r)}
    (all : Scheme F κ fn usage) (accept : F.accepts κ a)
    (x : Code [] (b.inst a)) (arg : Valid κ x)
    (run : RecursiveFunctions.SourceRun n (.app fn.term x.term) z) :
    RecursiveFunctions.TargetRun n (RecursiveFunctions.erase (.app fn.term x.term))
      (RecursiveFunctions.erase z) ∧
    ∃ result : Code [] (r.inst a), result.term = z ∧ Valid κ result ∧
      Typed I Γ d s (.eval z) (I.eval (r.inst a)) s := by
  refine ⟨run.erase_exact,?_⟩
  obtain ⟨_,code,eq,valid⟩ := all.specialize (Δ := []) accept
  have formed : (kind (.arr (b.inst a) (r.inst a)) κ).isSome = true := valid.formed
  simp [kind] at formed
  let app := Code.app code x
  have ok : Valid κ app := ⟨formed.2,by
    intro i owns
    simp [RecursiveFunctions.Usage.owner] at owns,valid,arg⟩
  have same : app.term = .app fn.term x.term := congrArg (fun f => RecursiveFunctions.Term.app f x.term) eq
  rw [← same] at run
  obtain ⟨⟨result,rfl,post⟩,_⟩ := RecursiveFunctions.Usage.preservation_run app ok run
  exact ⟨result,rfl,post,.eval post.typed⟩

end Koto.Kernel
