-- Appended to the table observations, the proposed cut and the answers
-- returned by the continuing endpoints. Check a real change of grouping.
namespace Live

open Koto.Port.Tournament Koto.Port.Tournament.Regroup Koto.Framed.Flow

def northPayload (r : Routing.Request) : Bool :=
  r.lane == livePeers.1 && r.op == .send &&
  let issued := (liveRoutes.take liveCut.index).reverse.find? fun m =>
    m.action == .issue r.token .send
  issued.any fun m => match live[m.cursor]? with
    | some (k, Koto.Framed.Flow.Event.submit t off len) => k.lane == r.lane && t == r.token && off == header && len == 4
    | _ => false

theorem custody :
    replay header (fun _ => false) live ∧ Routing.check 2 live liveClaims liveRoutes liveCut ∧
    livePeers.1.1 ≠ livePeers.2.1 ∧
    stored live = [(livePeers.1,false,0,proposed.award.val),(livePeers.2,false,1,tableResult)] ∧
    liveCut.prior.any northPayload := by decide +kernel

theorem outstanding :
    ∃ r, northPayload r ∧ Routing.Answered r (liveRoutes.drop liveCut.index) := by
  obtain ⟨r,mem,send⟩ := List.any_eq_true.mp custody.2.2.2.2
  have valid := (Bool.and_eq_true_iff.mp custody.2.1)
  exact ⟨r,send,Routing.inherited (Bool.and_eq_true_iff.mp valid.1).2 valid.2 (.inl mem)⟩

theorem rerouted :
    accept initial ∧ rebind initial.next proposed.next ∧
    initial.old.north.seats.length = 62 ∧ initial.next.north.seats.length = 48 ∧
    proposed.next.north.seats.length = 32 := by decide +kernel

theorem switched :
    accept proposed ∧
    heard = (proposed.old.north.reduce.1.val, proposed.old.south.reduce.1.val) ∧
    proposed.old.north.reduce.1 ≠ proposed.next.north.reduce.1 ∧
    proposed.old.seats.length = 64 ∧ proposed.next.names.length = 62 := by
  refine ⟨(rebind_iff rerouted.1 proposed.next).mp rerouted.2.1, ?_⟩
  decide +kernel

def replies := answers proposed.next.decision
  (.join proposed.next.north.game proposed.next.south.game)

theorem visible :
    Resumed proposed replies ∧ replies.map Fin.val = tableResult :: outcomes.map Prod.snd := by
  obtain ⟨same,recorded,_⟩ := (accept_iff proposed).mp switched.1
  constructor
  · refine (completed same recorded _).mpr ⟨switched.1, (final_iff _ _ _).mpr ?_⟩
    unfold replies
    rw [decision]
  · decide +kernel

theorem original : Final proposed.old.north.game proposed.old.south.game replies :=
  (uninterrupted switched.1 replies).mp visible.1

theorem accounted :
    outcomes.Perm proposed.old.reports ∧ (outcomes.map Prod.fst).Nodup ∧
    proposed.next.remaining = proposed.old.remaining ∧ proposed.next.remaining + 1 = outcomes.length :=
  account switched.1 (by decide +kernel)

-- The first of the two recorded table sends was already queued.
theorem remaining :
    forwarded + ((stored live).length - 1) = proposed.old.remaining ∧
    proposed.old.remaining = 125 := by decide +kernel

#print axioms accounted
#print axioms remaining
#print axioms custody
#print axioms outstanding
#print axioms rerouted
#print axioms switched
#print axioms visible
#print axioms original
end Live
