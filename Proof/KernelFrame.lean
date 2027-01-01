import Proof.KernelRefinement

/-! Local source reasoning. A disjoint resource frame extends the states
    at every operation cut, including cuts described only by the interface
    of a recursive call. Neither the code nor the runner gains a frame
    instruction. -/
namespace Koto.Kernel
open Sequence (Resource State)
open Installed (Separate observe_frame)
variable {V W : Type} {I : Interface V} {P : Program V} {g : Gate V W}
  {loans : Lifetime.Loans} {extra : List Resource}

def frameRow (d : Row) (rs : List Resource) : Row :=
  fun o t => ∃ s, d o s ∧ t = s.frame rs

def Port.frame (Z : Port V) (rs : List Resource) : Port V :=
  ⟨frameRow Z.effects rs,Z.result,Z.finish.frame rs⟩

def Interface.frame (I : Interface V) (rs : List Resource) : Interface V :=
  { I with
    fn := fun i => { I.fn i with start := (I.fn i).start.frame rs
                                 finish := (I.fn i).finish.frame rs
                                 effects := frameRow (I.fn i).effects rs }
    region := fun h => ⟨(I.region h).inside.frame rs,(I.region h).outside.frame rs⟩ }

theorem Sub.frame (ext : Sub d e) (rs : List Resource) :
    Sub (frameRow d rs) (frameRow e rs) := by
  rintro o _ ⟨s,row,rfl⟩
  exact ⟨s,ext o s row,rfl⟩

theorem Typed.frame (body : Typed I Γ d s p A t) (rs : List Resource) :
    Typed (I.frame rs) Γ (frameRow d rs) (s.frame rs) p A (t.frame rs) := by
  induction body with
  | ret h => exact .ret h
  | bind _ _ ih jh => exact .bind ih jh
  | branch h _ _ ih jh => exact .branch h ih jh
  | perform h row => exact .perform h ⟨_,row,rfl⟩
  | handle _ sub ih => exact .handle ih (sub.frame rs)
  | call h spec =>
    refine .call h fun v hv => ?_
    obtain ⟨input,rfl,ext,rfl,rfl⟩ := spec v hv
    exact ⟨input,rfl,ext.frame rs,rfl,rfl⟩
  | runPure h args => exact .runPure h args
  | action h => exact .action (h.frame rs)

theorem Arm.frame (arm : Arm I A s Z B Γ t c) (rs : List Resource) :
    Arm (I.frame rs) A (s.frame rs) (Z.frame rs) (B.frame rs) Γ (t.frame rs) c := by
  induction arm with
  | stop eq h => exact .stop (congrArg (fun x : State => x.frame rs) eq) (h.frame rs)
  | resume a q => exact .resume a (q.frame rs)
  | bind p _ ih => exact .bind (p.frame rs) ih
  | branch a _ _ ih jh => exact .branch a ih jh

theorem Handles.frame (handler : Handles I h A B) (rs : List Resource) :
    Handles (I.frame rs) h (A.frame rs) (B.frame rs) where
  returns := handler.returns.frame rs
  forward := by
    rintro o _ ⟨s,row,rfl⟩ miss
    exact ⟨_,handler.forward _ _ row miss,rfl⟩
  cuts := by
    rintro o _ m c ⟨s,row,rfl⟩ seen
    obtain ⟨f,arm⟩ := handler.cuts o s m c row seen
    refine ⟨fun eq => (f eq).frame rs,?_⟩
    cases m <;> exact arm.frame rs

theorem Checked.frame (checked : Checked I P) (rs : List Resource) : Checked (I.frame rs) P :=
  ⟨fun i => (checked.code i).frame rs,fun h => (checked.handler h).frame rs,
    checked.pureValue,checked.reply⟩

theorem Entry.frame {p : Term V} (entry : Entry word s u p) (rs : List Resource) :
    Entry word (s.frame rs) (u.frame rs) p := by
  cases entry with
  | same => exact .same
  | turn first seen => exact .turn first seen

theorem Guarded.frame (checked : Guarded word I P) (rs : List Resource) :
    Guarded word (I.frame rs) P := by
  refine ⟨?_,fun h => (checked.handler h).frame rs,checked.pureValue,checked.reply⟩
  intro i v arg
  obtain ⟨u,entry,body⟩ := checked.code i v arg
  exact ⟨u.frame rs,entry.frame rs,body.frame rs⟩

def Node.frame (m : Node V W) (rs : List Resource) : Node V W :=
  {m with host := m.host.frame rs}

theorem Move.frame (step : Move P g loans m l n)
    (sep : ∀ e ∈ l.events, Separate loans extra e) :
    Move P g loans (m.frame extra) l (n.frame extra) := by
  cases step with
  | reduce h => exact .reduce h
  | save h => exact .save h
  | resume ext passed => exact .resume ext passed
  | host obs =>
    apply Move.host
    rw [observe_frame _ (sep _ (by simp [Label.events])),obs]; rfl
  | poll seen obs =>
    apply Move.poll seen
    rw [observe_frame _ (sep _ (by simp [Label.events])),obs]; rfl

theorem Run.frame (run : Run P g loans m ls n)
    (sep : ∀ e ∈ ls.flatMap Label.events, Separate loans extra e) :
    Run P g loans (m.frame extra) ls (n.frame extra) := by
  induction run with
  | nil => exact .nil
  | cons step _ ih =>
    rw [List.flatMap_cons] at sep
    exact .cons (step.frame fun e h => sep e (List.mem_append_left _ h))
      (ih fun e h => sep e (List.mem_append_right _ h))

end Koto.Kernel
