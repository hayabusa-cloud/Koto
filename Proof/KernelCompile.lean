import Proof.KernelTrace

/-! The installation boundary is a syntactic fragment of the same open
    language. It can be reached after arbitrary evaluation and I/O. Code
    matching is independent of the source derivation. -/
namespace Koto.Kernel
open Sequence (State Value)
open Installed (Slots Host view)
open BranchExecution (Event)
open StagedExecution (Contract Live)

structure Codec (V : Type) where
  encode : Value → V
  injective : ∀ x y, encode x = encode y → x = y
  test : V → Bool

variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {slots : Slots} {loans : Lifetime.Loans} {ambient : W → Prop} {c : Contract}
  {κ : Codec V} {out : Sequence.Result} {b : Branch.Program} {t : Clock W} {h : Host}

def Codec.agrees (κ : Codec V) (P : Program V) :=
  ∀ bit, κ.test (P.reply (.recv .bool) bit) = bit

def Codec.port (κ : Codec V) (d : Row) (out : Sequence.Result) : Port V :=
  ⟨d,fun x => ∃ v, κ.encode v = x ∧ v.type = out.type,out.state⟩

def expand (κ : Codec V) : Branch.Program → Term V
  | .pure v => .ret (.lit (κ.encode v))
  | .seq a p => .bind (.action a) (expand κ p)
  | .receive y n => .bind (.action (.recv .bool))
      (.branch κ.test (.var 0) (expand κ y) (expand κ n))

theorem expand_closed (κ : Codec V) (b : Branch.Program) (σ : Nat → Atom V) :
    (expand κ b).sub σ = expand κ b := by
  induction b generalizing σ with
  | pure => rfl
  | seq _ _ ih => simp only [expand,Term.sub,ih]
  | receive _ _ yes no => simp only [expand,Term.sub,Atom.sub,under,yes,no]

theorem expand_iff :
    Typed I Γ d s (expand κ b) (κ.port d out).result out.state ↔ Branch.Typed b s out := by
  constructor
  · intro body
    induction b generalizing Γ s with
    | pure v =>
      cases body with
      | ret val =>
        cases val with
        | lit mem =>
          obtain ⟨x,eq,ty⟩ := mem
          cases κ.injective x v eq
          cases out; simp only at ty; cases ty; exact .pure
    | seq _ _ ih =>
      cases body with
      | bind a rest => cases a with | action act => exact .seq act (ih rest)
    | receive _ _ yes no =>
      cases body with
      | bind a k =>
        cases a with
        | action act =>
          cases k with | branch _ y n => exact .receive act (yes y) (no n)
  · intro body
    induction body generalizing Γ with
    | pure => exact .ret (.lit ⟨_,rfl,rfl⟩)
    | seq a _ ih => exact .bind (.action a) ih
    | receive a _ _ yes no => exact .bind (.action a) (.branch (.var rfl) yes no)

theorem install (ok : Safe I ambient slots loans c.input.owned (κ.port d c.output)
    ⟨.active (expand κ b),t,h⟩) (code : Branch.matchCode graph pc b = true) :
    ∃ s, Live slots loans c graph pc h ⟨⟨b,s⟩,h.ledger⟩ := by
  obtain ⟨_,s,physical,typed⟩ := ok
  have eq : h.held = s.owned := physical.held
  have same : view ⟨⟨b,s⟩,h.ledger⟩ = h := by cases h; simp_all only [view]
  exact ⟨s,⟨Branch.check_iff.mpr ⟨physical.wf,expand_iff.mp typed⟩,physical.schema,
    Branch.matchCode_sound code⟩,same,physical.owned,physical.partition,physical.safe,physical.valid⟩

/-- A cut can precede the reductions that expose the next action.
    Its index counts only the remaining source reductions. -/
inductive Align (P : Program V) (κ : Codec V) (b : Branch.Program) : Term V → Nat → Prop where
  | ready : Align P κ b (expand κ b) 0
  | step : Step P p q → Align P κ b q n → Align P κ b p (n + 1)

theorem Align.finish (a : Align P κ b p n) :
    Run P g loans ⟨.active p,t,h⟩ (List.replicate n .silent)
      ⟨.active (expand κ b),t,h⟩ := by
  induction a with
  | ready => exact .nil
  | step r _ ih => rw [List.replicate_succ]; exact .cons (.reduce r) ih

/-- Split a poll at its commit point. The owner has already taken the
    step even if evaluation pauses before beta or the Boolean test. -/
theorem event_cut (agree : κ.agrees P) (step : BranchExecution.Step loans s e u) :
    ∃ p n, Move P g loans ⟨.active (expand κ s.source.program),t,view s⟩ (.io e)
        ⟨.active p,t,view u⟩ ∧
      Align P κ u.source.program p n ∧ n ≤ 2 := by
  have obs := Installed.projects step
  cases step with
  | host => exact ⟨_,0,.host obs,.ready,by decide⟩
  | wait ne | waitReceive ne =>
    refine ⟨_,0,.poll (.bind .action) obs,?_,by decide⟩
    simp only [deliver,ne,ite_false]; exact .ready
  | commit _ _ =>
    refine ⟨_,1,.poll (.bind .action) obs,.step (.beta rfl) ?_,by decide⟩
    rw [expand_closed]
    exact .ready
  | receive _ =>
    refine ⟨_,2,.poll (.bind .action) obs,.step (.beta rfl) ?_,by decide⟩
    simp only [Term.sub,Atom.sub,single,expand_closed]
    refine .step (.branch rfl) ?_
    rw [agree]
    split <;> exact .ready

theorem reflect_event (agree : κ.agrees P) (step : BranchExecution.Step loans s e u) :
    ∃ ls, Run P g loans ⟨.active (expand κ s.source.program),t,view s⟩ ls
        ⟨.active (expand κ u.source.program),t,view u⟩ ∧
      ls.flatMap Label.events = [e] ∧ (ls.map Label.spent).sum = 0 := by
  obtain ⟨_,n,move,align,_⟩ := event_cut (g := g) (t := t) agree step
  refine ⟨_,.cons move align.finish,?_,?_⟩
  · simp [List.flatMap_replicate,Label.events]
  · simp [Label.spent]

end Koto.Kernel
