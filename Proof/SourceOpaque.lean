import Proof.SourceFunctionSoundness

/-! Leave supplied opaque inputs as names. Unlike a closed unit
    substitute, two names of identical type still distinguish owners.
    A free name cannot be used as a function or as a type abstraction. -/
namespace Koto.SourceType
open RecursiveFunctions (Term Value Typed Step SourceRun TargetRun Move erase erase_value deterministic)

def Opaque (Γ : List Ty) := ∀ (i : Nat) (a : Ty), Γ[i]? = some a → a.shape = .unit

variable {Γ : List Ty} {rows : Rows} {Ξ : Context} {δ : Facts} {t : Ty} {e z : Expr}

private theorem progress_at {e : Term} (d : Typed Δ e b) (plain : ∀ (i : Nat) (a : Ty.Shape), Δ[i]? = some a → a = .unit) :
    Value e ∨ ∃ z, Step e z := by
  induction d with
  | var => exact .inl .var
  | unit => exact .inl .unit
  | lam => exact .inl .lam
  | recFun => exact .inl .recFun
  | tabs v => exact .inl (.tabs v)
  | app fn _ l r =>
    rcases l plain with v | ⟨_,s⟩
    · rcases r plain with w | ⟨_,s⟩
      · cases v <;> cases fn
        case var.var lookup => cases plain _ _ lookup
        case lam.lam => exact .inr ⟨_,.beta w⟩
        case recFun.recFun => exact .inr ⟨_,.call w⟩
      · exact .inr ⟨_,.arg v s⟩
    · exact .inr ⟨_,.fn s⟩
  | inst fn _ ih =>
    rcases ih plain with v | ⟨_,s⟩
    · cases v <;> cases fn
      case var.var lookup => cases plain _ _ lookup
      case tabs.tabs v _ => exact .inr ⟨_,.typeBeta v⟩
    · exact .inr ⟨_,.typeFn s⟩

theorem Has.progress_at (h : Has rows Ξ δ Γ e t) (plain : Opaque Γ) :
    Val e ∨ ∃ z, Step e.raw z := by
  apply SourceType.progress_at h.typed
  intro i a look
  rw [List.getElem?_map,Option.map_eq_some_iff] at look
  obtain ⟨x,hit,rfl⟩ := look
  exact plain _ _ hit

/-- The leading erased reductions always finish, even for recursive
    functions. A stable point either returns or incurs one call. -/
theorem stable (e : Expr) (h : Has rows Ξ δ Γ e t) (plain : Opaque Γ) :
    ∃ z, PathOf 0 e z ∧ erase e.raw = erase z.raw ∧
      (Val z ∨ ∃ y, Reduces z y ∧ Move 1 z.raw y.raw ∧ Step (erase z.raw) (erase y.raw)) := by
  rcases h.progress_at plain with v | ⟨m,step⟩
  · exact ⟨e,.nil,rfl,.inl v⟩
  · obtain ⟨b,s,rfl⟩ := e.reflect step
    obtain ⟨c,move⟩ := step.label
    rcases move.simulates with ⟨rfl,eq,smaller⟩ | ⟨rfl,next⟩
    · obtain ⟨z,steps,same,result⟩ := stable b (h.step s).1 plain
      exact ⟨z,.cons s move steps,eq.trans same,result⟩
    · exact ⟨e,.nil,rfl,.inr ⟨b,s,move,next⟩⟩
termination_by sizeOf e.raw

theorem PathOf.append (h : PathOf n e z) (r : PathOf k z w) : PathOf (n+k) e w := by
  induction h with
  | nil => simpa using r
  | cons s m _ ih => simpa only [Nat.add_assoc] using PathOf.cons s m (ih r)

theorem Checked.reflect (h : Checked rows Ξ δ Γ e t) (plain : Opaque Γ)
    (run : TargetRun n (erase e.raw) y) :
    ∃ z, PathOf n e z ∧ erase z.raw = y ∧
      (Val z ∨ ∃ w, Reduces z w ∧ Move 1 z.raw w.raw ∧ Step y (erase w.raw)) := by
  generalize eq : erase e.raw = p at run
  induction run generalizing e with
  | nil =>
    obtain ⟨z,steps,same,result⟩ := stable _ h.derivation plain
    cases eq
    rw [same]
    exact ⟨z,steps,rfl,result⟩
  | cons step _ ih =>
    obtain ⟨z,steps,same,result⟩ := stable _ h.derivation plain
    rw [← eq,same] at step
    rcases result with val | ⟨w,s,move,next⟩
    · exact ((erase_value val).no_step step).elim
    · have one : PathOf 1 e w := steps.append (.cons s move .nil)
      obtain ⟨v,tail,out,stop⟩ := ih (h.run one).1 (deterministic next step)
      exact ⟨v,by simpa only [Nat.add_comm 1] using one.append tail,out,stop⟩

theorem Checked.returns (h : Checked rows Ξ δ Γ e t) (plain : Opaque Γ) :
    TargetRun n (erase e.raw) y ∧ Value y ↔
      ∃ z, PathOf n e z ∧ Val z ∧ erase z.raw = y := by
  constructor
  · rintro ⟨run,v⟩
    obtain ⟨z,steps,out,stop⟩ := h.reflect plain run
    rcases stop with val | ⟨_,_,_,step⟩
    · exact ⟨z,steps,val,out⟩
    · exact (v.no_step step).elim
  · rintro ⟨z,steps,val,rfl⟩
    exact ⟨(path_iff.mpr ⟨_,steps,rfl⟩).erase_exact,erase_value val⟩

end Koto.SourceType
