import Proof.KernelSchedule

/-! Exact dependence of the numeric driver on resource kinds. A typed
    branch returns the same inventory on both arms. One complete path
    therefore visits every release slot a future poll could require. -/
namespace Koto.Installed
open Sequence (Resource Action)
open Branch (Typed Represents Program)
open BranchExecution (Event)
open EndpointTarget (table Row actionTag)
open LiveRevision (Plan)

variable {s u : Sequence.State} {out : Sequence.Result} {p : Program}
  {g : Branch.Code} {i : Nat} {old alt : Slots} {es : List Event}

/-- The driver decodes releases. The owner still keeps the full inventory. -/
def Covers (slots : Slots) (held returned : List Resource) : Prop :=
  ∀ r ∈ held, r ∉ returned → slots r.name = r.kind

private theorem shrinks (ty : Typed p s out) : out.state.owned ⊆ s.owned := by
  induction ty with
  | pure => exact fun _ h => h
  | seq a _ ih => exact fun _ h => a.no_mint (ih h)
  | receive a _ _ ih _ => exact fun _ h => a.no_mint (ih h)

private theorem covers_step {act : Action} (wf : s.WF) (a : act.Valid s u) (ty : Typed p u out) :
    Covers alt s.owned out.state.owned ↔
      named alt act = true ∧ Covers alt u.owned out.state.owned := by
  constructor
  · intro ok
    refine ⟨?_,fun r h => ok r (a.no_mint h)⟩
    cases a with
    | release mem =>
      exact beq_iff_eq.mpr (ok _ mem (fun kept => (List.Nodup.not_mem_erase wf) (shrinks ty kept)))
    | _ => rfl
  · rintro ⟨head,tail⟩ r mem absent
    cases a with
    | @release _ q _ _ =>
      by_cases eq : r = q
      · subst r
        exact beq_iff_eq.mp head
      · exact tail r ((List.mem_erase_of_ne eq).mpr mem) absent
    | _ => exact tail r mem absent

/-- A symbolic sequence of committed polls, choosing false at every fork.
    It tests decoding alone and makes no assumption about host readiness. -/
def sample : Program → List Event
  | .pure _ => []
  | .seq a p => .poll a ⟨⟨0,.ok⟩,false⟩ :: sample p
  | .receive _ no => .poll (.recv .bool) ⟨⟨0,.ok⟩,false⟩ :: sample no

/-- A fixed worker consumes the same inputs without a change of code. -/
def inputs (g : Branch.Code) : (events : List Event) → Plan g events
  | [] => .stop
  | e :: tail => .input e (inputs g tail)

theorem sample_iff (wf : s.WF) (ty : Typed p s out) (rep : Represents g i p) (alt : Slots) :
    ((inputs g (sample p)).play alt i).isSome ↔ Covers alt s.owned out.state.owned := by
  induction ty generalizing i with
  | pure =>
    exact ⟨fun _ _ mem absent => False.elim (absent mem),fun _ => rfl⟩
  | @seq a _ _ _ _ valid tail ih =>
    cases rep with
    | seq fetch rest =>
      rw [covers_step wf valid tail]
      by_cases ok : named alt a = true
      · simpa [sample,inputs,Plan.play,next,EndpointTarget.action_offer fetch,ok,guard,Row.next]
          using ih (valid.preserves_wf wf) rest
      · simp [sample,inputs,Plan.play,next,EndpointTarget.action_offer fetch,ok,guard,failure]
  | receive valid _ no _ ih =>
    cases rep with
    | receive fetch _ rest =>
      rw [covers_step wf valid no]
      simpa [sample,inputs,Plan.play,next,EndpointTarget.receive_offer fetch,named,actionTag,guard,Row.next]
        using ih (valid.preserves_wf wf) rest

private theorem poll {a b : Action} {row : Row} (fetch : (table g)[i]? = some row)
    (tag : row.offer = actionTag a) (ok : named alt a = true) (r : Branch.Reply) :
    next (table g) alt i (.poll b r) =
      if b = a then some (row.next i (r.observation.control == .ok) r.value) else none := by
  by_cases same : b = a
  · simp [same,next,fetch,ok,tag,guard]
  · simp only [same,ite_false]
    exact Option.eq_none_iff_forall_ne_some.mpr fun _ h =>
      same ((offered_iff fetch ok tag r).mp (Option.isSome_iff_exists.mpr ⟨_,h⟩))

/-- Compare all inputs, including wrong actions, retries and refused moves. -/
def SamePlans (g : Branch.Code) (i : Nat) (old alt : Slots) : Prop :=
  ∀ {events} (plan : Plan g events), plan.play old i = plan.play alt i

private theorem plans_equal (wf : s.WF) (ty : Typed p s out) (rep : Represents g i p)
    (l : Covers old s.owned out.state.owned) (r : Covers alt s.owned out.state.owned)
    (plan : Plan g es) : plan.play old i = plan.play alt i := by
  induction plan generalizing p i s with
  | stop => rfl
  | change rows valid _ _ yes no =>
    simp only [Plan.play]
    split
    next move =>
      obtain ⟨_,_,left,right,eq⟩ := valid.move move
      cases EndpointReplacement.unique_residual rep left
      exact yes wf (EndpointBehavior.typed_of_equal eq ty) right l r
    next => exact no wf ty rep l r
  | input e _ ih =>
    cases e with
    | host => exact ih wf ty rep l r
    | poll act reply =>
      simp only [Plan.play]
      cases rep with
      | pure fetch => simp [next,EndpointTarget.ret_offer fetch,distinct_tags,guard,failure]
      | seq fetch rest =>
        cases ty with
        | seq valid body =>
          obtain ⟨ln,lt⟩ := (covers_step wf valid body).mp l
          obtain ⟨rn,rt⟩ := (covers_step wf valid body).mp r
          rw [poll (EndpointTarget.action_offer fetch) rfl ln,
              poll (EndpointTarget.action_offer fetch) rfl rn]
          split
          · by_cases hit : reply.observation.control = .ok
            · simpa [Row.next,hit] using ih (valid.preserves_wf wf) body rest lt rt
            · simpa [Row.next,hit] using ih wf (.seq valid body) (.seq fetch rest) l r
          · rfl
      | receive fetch yes no =>
        cases ty with
        | receive valid left right =>
          obtain ⟨ln,lt⟩ := (covers_step wf valid left).mp l
          obtain ⟨rn,rt⟩ := (covers_step wf valid left).mp r
          rw [poll (EndpointTarget.receive_offer fetch) rfl ln,
              poll (EndpointTarget.receive_offer fetch) rfl rn]
          split
          · by_cases hit : reply.observation.control = .ok
            · cases bit : reply.value
              · simpa [Row.next,hit] using ih (valid.preserves_wf wf) right no lt rt
              · simpa [Row.next,hit] using ih (valid.preserves_wf wf) left yes lt rt
            · simpa [Row.next,hit] using ih wf (.receive valid left right) (.receive fetch yes no) l r
          · rfl

/-- Matching precisely the released resources suffices for every plan.
    Conversely, a mismatch is witnessed by the fixed sample path. -/
theorem release_iff {start : BranchExecution.State} (ok : Ready old g i start out) (alt : Slots) :
    SamePlans g i old alt ↔ Covers alt (view start).held out.state.owned := by
  obtain ⟨wf,ty⟩ := Branch.check_iff.mp ok.1
  have orig : Covers old (view start).held out.state.owned := fun r h _ => ok.2.1 r h
  constructor
  · intro same
    apply (sample_iff wf ty ok.2.2 alt).mp
    rw [←same]
    exact (sample_iff wf ty ok.2.2 old).mpr orig
  · exact fun needs _ plan => plans_equal wf ty ok.2.2 orig needs plan

/-- Rebuild just the remaining release entries without renumbering them. -/
theorem minimal {start : BranchExecution.State} (ok : Ready old g i start out) :
    SamePlans g i old (slotsOf ((view start).held.filter fun r => r ∉ out.state.owned)) := by
  apply (release_iff ok _).mpr
  have wf : (view start).held.Nodup := (Branch.check_iff.mp ok.1).1
  have ids := (fits_iff_distinct wf).mp ⟨old,ok.2.1⟩
  intro r mem absent
  apply fits_of_distinct ((List.filter_sublist.map Resource.name).nodup ids)
  simp [mem,absent]

end Koto.Installed

namespace Koto.Kernel
open Installed (Slots SamePlans Covers)

/-- A new worker may use the host's current inventory at the cut,
    even before the interpreter finishes processing the last reply. -/
theorem InstalledAt.slots_iff {V W : Type} {P : Program V} {κ : Codec V} {t : Clock W}
    {slots : Slots} {out : Sequence.Result} {m : Node V W} {dst : LiveRevision.Cursor}
    (ok : InstalledAt P κ t slots out m dst) (alt : Slots) :
    SamePlans dst.code dst.pc slots alt ↔ Covers alt m.host.held out.state.owned := by
  obtain ⟨_,_,_,ready,cut,same⟩ := ok
  obtain ⟨_,_,post⟩ := same.transfer ready
  rw [cut.host]
  exact Installed.release_iff post alt

end Koto.Kernel
