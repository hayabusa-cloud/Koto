import Proof.CallbackBudget
import Proof.PureImage

/-! Certify a worker allowance for the body of an annotated utility.
    All leading lambda binders receive already evaluated inputs. -/
namespace Koto.RecursiveFunctions.CallbackBudget
open Usage (Source)

def valid (s : Source) : Bool :=
  match s.elaborate [] with
  | none => false
  | some d => Usage.check Usage.Identity.emptyScope d.code

structure Invocation where
  inputs : Context
  body : Term

def expose : Source → Context → Invocation
  | .lam a b, Δ => expose b (a :: Δ)
  | s, Δ => ⟨Δ,s.raw⟩

open Usage (Code Scope kind Valid Available)
open Usage.Identity (emptyScope)

/-- If only type abstractions separate a type variable from the root,
    its usage is either free or varies with a bound usage. -/
private theorem missing (no : possible τ = false) :
    (∀ κ, kind τ κ = none) ∨ ∃ i, ∀ κ, kind τ κ = κ i := by
  induction τ with
  | unit | arr => contradiction
  | var i => exact .inr ⟨i,fun _ => rfl⟩
  | all b ih =>
    rcases ih no with bad | ⟨_ | i,free⟩
    · left; intro κ; simp only [kind,bad]; rfl
    · left; intro κ; simp only [kind,free]; rfl
    · right
      refine ⟨i,fun κ => ?_⟩
      simp only [kind,free,Usage.extend]
      cases κ i with
      | none => rfl
      | some u => cases u <;> rfl

private theorem present (formed : (kind τ emptyScope).isSome = true) : possible τ = true := by
  cases eq : possible τ with
  | true => rfl
  | false =>
    rcases missing eq with bad | ⟨i,free⟩
    · rw [bad] at formed; contradiction
    · rw [free] at formed; contradiction

private theorem closed (κ : Scope) (e : Term) : Available κ [] e := by
  intro i h
  simp [Usage.owner] at h

private theorem canonical (ok : possible τ = true) :
    ∃ d : Code [] τ, d.term = least τ ∧ Value d.term ∧ ∀ κ, (kind τ κ).isSome = true → Valid κ d := by
  induction τ with
  | var => contradiction
  | unit => exact ⟨.unit,rfl,.unit,fun κ h => ⟨h,closed _ _,trivial⟩⟩
  | all b ih =>
    obtain ⟨d,eq,v,body⟩ := ih ok
    exact ⟨.tabs d,congrArg Term.tabs eq,.tabs v,fun κ h => ⟨h,closed _ _,v,fun _ => body _⟩⟩
  | arr a b =>
    refine ⟨.recFun (.app (.var 1 rfl) (.var 0 rfl)),rfl,.recFun,fun κ h => ?_⟩
    have both : (kind a κ).isSome = true ∧ (kind b κ).isSome = true := by
      simpa [kind] using h
    obtain ⟨u,eq⟩ := Option.isSome_iff_exists.mp both.1
    refine ⟨h,closed _ _,⟨u,eq,fun _ => rfl⟩,both.2,?_,⟨h,?_,trivial⟩,both.1,?_,trivial⟩
    all_goals
      intro i _
      match i with
      | 0 | 1 | _+2 => exact fun h => nomatch h

/-- Each term actually supplied to an exposed binder passes the same
    usage checker as the source. -/
def Checked (Δ : Context) (σ : Nat → Term) :=
  Supplies Δ σ ∧ ∀ {i τ}, Δ[i]? = some τ →
    ∃ d : Code [] τ, d.term = σ i ∧ Usage.check emptyScope d = true

private def Formed (Δ : Context) :=
  ∀ τ ∈ Δ, (kind τ emptyScope).isSome = true

private theorem peel (s : Source) {Δ : Context} {d : Usage.Elaboration Δ s.raw}
    (src : s.elaborate Δ = some d)
    (ok : Valid emptyScope d.code) (inputs : Formed Δ) :
    Formed (expose s Δ).inputs ∧ ∃ a, Typed (expose s Δ).inputs (expose s Δ).body a := by
  induction s generalizing Δ with
  | lam a b ih =>
    cases child : b.elaborate (a :: Δ) with
    | none => simp [Source.elaborate,child] at src
    | some f =>
      simp [Source.elaborate,child] at src
      subst d
      apply ih child ok.2.2.2
      obtain ⟨u,eq,_⟩ := ok.2.2.1
      intro τ mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Option.isSome_iff_exists.mpr ⟨u,eq⟩
      · exact inputs τ tail
  | _ => exact ⟨inputs,d.type,by simpa only [expose,← d.source] using ok.typed⟩

/-- The general model distinguishes an empty input domain. A utility
    admitted by the usage checker always has a legal trial. -/
theorem invocation (ok : valid s = true) :
    Checked (expose s []).inputs (trial (expose s []).inputs) ∧
    ∃ τ, Typed (expose s []).inputs (expose s []).body τ := by
  unfold valid at ok
  split at ok
  · contradiction
  next d src =>
    obtain ⟨formed,ty⟩ := peel s src ((Usage.check_exact ..).mp ok) (by simp [Formed])
    refine ⟨⟨available.mp (List.all_eq_true.mpr fun τ mem => present (formed τ mem)),?_⟩,ty⟩
    intro i τ idx
    have h := formed τ (List.mem_of_getElem? idx)
    obtain ⟨c,eq,_,legal⟩ := canonical (present h)
    exact ⟨c,by simp [trial,idx,eq],(Usage.check_exact ..).mpr (legal _ h)⟩

inductive Verdict where
  | exceeded
  | fits (used : Nat)
  deriving DecidableEq, Repr

def result (p : Invocation) (k : Nat) : Verdict :=
  match ticks k (p.body.sub (trial p.inputs)) with
  | none => .exceeded
  | some n => .fits n

/-- A negative answer identifies a legal counterexample. A positive
    answer gives the exact length for every typed input. -/
def Meaning (p : Invocation) (k : Nat) : Verdict → Prop
  | .exceeded => Checked p.inputs (trial p.inputs) ∧
      ∀ n v, TargetRun n (p.body.sub (trial p.inputs)) v → Value v → k < n+1
  | .fits m => (∃ σ, Checked p.inputs σ) ∧ m ≤ k ∧
      ∀ σ, Supplies p.inputs σ → ∃ n v, TargetRun n (p.body.sub σ) v ∧ Value v ∧ n+1 = m

theorem certified (s : Source) (k : Nat) (ok : valid s = true) :
    Meaning (expose s []) k (result (expose s []) k) := by
  obtain ⟨good,_,ty⟩ := invocation ok
  have typed := ty.values good.1.1 good.1.2
  unfold result
  split
  next miss =>
    refine ⟨good,fun n v path value => Nat.lt_of_not_le fun le => ?_⟩
    have seen := (finishes_iff (k := k) typed).mpr ⟨_,_,path,value,le⟩
    simp [miss] at seen
  next m hit =>
    obtain ⟨n,v,path,value,rfl,le⟩ := (ticks_iff typed).mp hit
    refine ⟨⟨_,good⟩,le,fun σ input => ?_⟩
    obtain ⟨_,run,done⟩ := exact_steps (e := (expose s []).body) input path value
    exact ⟨_,_,run,done,rfl⟩

def WorkerClaim (p : Invocation) (k : Nat) :=
  ∀ {V W B : Type} (P : Kernel.Program V) (g : Kernel.Gate V W) loans
    (view : V → B) (t : Kernel.Clock W) h,
    (∃ m, result p k = .fits m) ↔
      ∀ σ, Checked p.inputs σ → Fits P g loans view t h k (.eval (p.body.sub σ))

theorem worker (s : Source) (k : Nat) (ok : valid s = true) : WorkerClaim (expose s []) k := by
  obtain ⟨good,_,ty⟩ := invocation ok
  intro V W B P g loans view t h
  have meaning := certified s k ok
  constructor
  · rintro ⟨m,eq⟩ σ arg
    rw [eq] at meaning
    obtain ⟨_,le,all⟩ := meaning
    obtain ⟨n,v,path,value,rfl⟩ := all σ arg.1
    exact (Kernel.OpenEvaluation.worker_iff (xs := .nil) (e := (expose s []).body.sub σ)
      view rfl (ty.values arg.1.1 arg.1.2)).mpr ⟨n,v,path,value,le⟩
  · intro all
    cases eq : result (expose s []) k with
    | fits n => exact ⟨n,rfl⟩
    | exceeded =>
      rw [eq] at meaning
      obtain ⟨_,miss⟩ := meaning
      obtain ⟨n,v,path,value,le⟩ := (Kernel.OpenEvaluation.worker_iff (xs := .nil)
        (e := (expose s []).body.sub (trial (expose s []).inputs)) view rfl
        (ty.values good.1.1 good.1.2)).mp (all _ good)
      exact False.elim (Nat.not_le_of_lt (miss n v path value) le)

open Lean (Json toJson)

def render (original : ByteArray) (s : Source) (k : Nat) (_ : valid s = true)
    (args : List String) : IO UInt32 :=
  let p := expose s []
  let facts := match result p k with
    | .exceeded => [("status",Json.str "exceeded")]
    | .fits n => [("status",Json.str "fits"),("ticks",toJson n)]
  Usage.Identity.renderChecked original s
    (Json.mkObj (("budget",toJson k) :: ("inputs",toJson p.inputs.length) :: facts)) args

end Koto.RecursiveFunctions.CallbackBudget
