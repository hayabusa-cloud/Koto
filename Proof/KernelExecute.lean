import Proof.KernelInspect
import Proof.KernelTrace

/-! Executing a finite schedule is decidable for given code, gate
    and loan map. None means the next label is unavailable. -/
namespace Koto.Kernel
open Installed (Slots observe)
open Sequence (Resource)

variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop}
  {initial : List Resource} {Z : Port V}

def advance (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → Label V W → Option (Node V W)
  | ⟨f,t,h⟩, .io (.host e) => (observe loans h (.host e)).map fun j => ⟨f,t,j⟩
  | ⟨.active p,t,h⟩, .io (.poll a r) => do
    let .action b ks := inspect P p | none
    guard (a = b)
    let j ← observe loans h (.poll a r)
    return ⟨.active (deliver P p a ks r),t,j⟩
  | ⟨.active p,t,h⟩, .silent => do
    let .next q := inspect P p | none
    return ⟨.active q,t,h⟩
  | ⟨.active p,t,h⟩, .save => do
    let .save o a ks := inspect P p | none
    return ⟨.parked o a ks,t,h⟩
  | ⟨.parked o a ks,⟨w,n,k+1⟩,h⟩, .resume token u v => do
    guard (n = token ∧ g.extendsTo w u ∧ g.permits u o a v)
    return ⟨.active (plug ks (.ret (.lit v))),⟨u,n+1,k⟩,h⟩
  | _, _ => none

theorem Move.advance (move : Move P g loans m l n) : Kernel.advance P g loans m l = some n := by
  cases move with
  | host obs => simp [Kernel.advance,obs]
  | resume ext pass => simp [Kernel.advance,guard,ext,pass]
  | reduce h | save h => simp [Kernel.advance,h.inspect]
  | poll h obs => simp [Kernel.advance,h.inspect,guard,obs]

theorem advance_iff (ok : Safe I ambient slots loans initial Z m) :
    advance P g loans m l = some n ↔ Move P g loans m l n := by
  refine ⟨?_,Move.advance⟩
  obtain ⟨_,s,_,active⟩ := ok
  rcases m with ⟨f,t,h⟩
  cases l with
  | io e =>
    cases e with
    | host e =>
      simp only [advance,Option.map_eq_some_iff]
      rintro ⟨_,obs,rfl⟩
      exact .host obs
    | poll a r =>
      cases f with
      | parked => simp [advance]
      | active p =>
        change Typed I [] _ _ _ _ _ at active
        cases read : inspect P p <;> try simp [advance,read,guard]
        have desc := (inspect_exact active).mp read
        cases desc with
        | action seen =>
          split
          · rename_i eq
            subst eq
            cases obs : observe loans h (.poll a r) <;> simp [Option.bind]
            rintro rfl
            exact .poll seen obs
          · simp [Option.bind]
  | resume token u v =>
    cases f with
    | active => simp [advance]
    | parked o a ks =>
      rcases t with ⟨w,n,_|k⟩
      · simp [advance]
      simp [advance,guard]
      split
      · rename_i guard
        obtain ⟨rfl,ext,pass⟩ := guard
        simp [Option.bind]
        rintro rfl
        exact .resume ext pass
      · simp [Option.bind]
  | silent | save =>
    cases f with
    | parked => simp [advance]
    | active p =>
      change Typed I [] _ _ _ _ _ at active
      cases read : inspect P p <;> simp [advance,read]
      have desc := (inspect_exact active).mp read
      cases desc <;> rintro rfl <;> first | exact .reduce (by assumption) | exact .save (by assumption)

def execute (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) :
    Node V W → List (Label V W) → Option (Node V W)
  | m, [] => some m
  | m, l :: ls => (advance P g loans m l).bind fun n => execute P g loans n ls

theorem Guarded.execute_iff (checked : Guarded word I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) :
    execute P g loans m ls = some n ↔ Run P g loans m ls n := by
  induction ls generalizing m with
  | nil =>
    constructor
    · intro e; cases Option.some.inj e; exact .nil
    · intro run; cases run; rfl
  | cons l ls ih =>
    rw [execute,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨_,one,tail⟩
      have step := (advance_iff ok).mp one
      exact .cons step ((ih (step.preserves_guarded checked gate ok)).mp tail)
    · intro run
      cases run with
      | cons step tail => exact ⟨_,step.advance,(ih (step.preserves_guarded checked gate ok)).mpr tail⟩

theorem execute_iff (checked : Checked I P) (gate : g.Valid I ambient)
    (ok : Safe I ambient slots loans initial Z m) :
    execute P g loans m ls = some n ↔ Run P g loans m ls n :=
  checked.guarded.execute_iff gate ok

end Koto.Kernel
