import Proof.DiscoveryRollout

/-! The combined guard answers whether *some* gate permits a publication.
    An owner that may select a particular gate needs its individual answer. -/
namespace Koto.Discovery.Notice
open Batch Rollout

abbrev Route := Event × List Event

abbrev Pending (es log : List Event) (z : Event) :=
  z ∈ es ∧ z.id ∉ log.map Event.id

def targets (gs : List Gate) (es log : List Event) (u : Event) :=
  es.filter fun z => decide (z.id ∉ log.map Event.id) &&
    gs.any fun g => decide (z ∈ g.hold ∧ u ∈ g.pending log)

/-- In proposal order, with no entry for a notice that nobody needs. -/
def routes (gs : List Gate) (es log : List Event) : List Route :=
  (es.map fun u => (u, targets gs es log u)).filter fun row => !row.2.isEmpty

def watch (rs : List Route) (own : List Event) :=
  (rs.filter fun row => row.2.any fun z => decide (z ∈ own)).map Prod.fst

variable {b : Batch} {p : Policy} {gs : List Gate} {es log own a c : List Event}

theorem mem_watch (wf : WellFormed b es gs) {u} :
    u ∈ watch (routes gs es log) own ↔
      ∃ z ∈ own, Pending es log z ∧ ∃ g ∈ gs, z ∈ g.hold ∧ u ∈ g.pending log := by
  constructor
  · intro h
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp h
    obtain ⟨kept,any⟩ := List.mem_filter.mp hrow
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
    obtain ⟨z,hz,mine⟩ := List.any_eq_true.mp any
    obtain ⟨ze,condition⟩ := List.mem_filter.mp hz
    obtain ⟨fresh,hit⟩ := Bool.and_eq_true_iff.mp condition
    obtain ⟨g,hg,test⟩ := List.any_eq_true.mp hit
    exact ⟨z,of_decide_eq_true mine,⟨ze,of_decide_eq_true fresh⟩,g,hg,of_decide_eq_true test⟩
  rintro ⟨z,mine,⟨ze,fresh⟩,g,hg,held,waiting⟩
  have source := (wf.2 g hg).1.2 u (List.mem_filter.mp waiting).1
  have dest : z ∈ targets gs es log u := List.mem_filter.mpr
    ⟨ze, Bool.and_eq_true_iff.mpr ⟨decide_eq_true fresh,
      List.any_eq_true.mpr ⟨g,hg,decide_eq_true ⟨held,waiting⟩⟩⟩⟩
  have nonempty : (targets gs es log u).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem dest)
  exact List.mem_map.mpr ⟨(u,targets gs es log u),List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,source,rfl⟩,by simp [nonempty]⟩,
      List.any_eq_true.mpr ⟨z,dest,decide_eq_true mine⟩⟩,rfl⟩

theorem together {rs x y u} :
    u ∈ watch rs (x ++ y) ↔ u ∈ watch rs x ∨ u ∈ watch rs y := by
  simp only [watch, List.mem_map, List.mem_filter, List.any_eq_true, decide_eq_true_eq,
    List.mem_append]
  constructor
  · rintro ⟨row,⟨member,z,hz,mine | mine⟩,eq⟩
    · exact .inl ⟨row,⟨member,z,hz,mine⟩,eq⟩
    exact .inr ⟨row,⟨member,z,hz,mine⟩,eq⟩
  rintro (⟨row,⟨member,z,hz,mine⟩,eq⟩ | ⟨row,⟨member,z,hz,mine⟩,eq⟩)
  · exact ⟨row,⟨member,z,hz,.inl mine⟩,eq⟩
  exact ⟨row,⟨member,z,hz,.inr mine⟩,eq⟩

/-- Commit removes both the source and destination of a dependency.
    Other edges survive unchanged while the family stays fixed. -/
theorem after (wf : WellFormed b es gs) {u} {done : List Event} :
    u ∈ watch (routes gs es (log ++ done)) own ↔
      u.id ∉ done.map Event.id ∧
        u ∈ watch (routes gs es log) (own.filter fun z => decide (z.id ∉ done.map Event.id)) := by
  rw [mem_watch wf, mem_watch wf]
  simp only [Pending, Gate.pending, List.mem_filter, decide_eq_true_eq,
    List.map_append, List.mem_append, not_or]
  grind

theorem distinct (ok : b.Checked p es) : (watch (routes gs es log) own).Nodup := by
  have sub : List.Sublist (watch (routes gs es log) own) es := by
    unfold watch
    have rel := (List.filter_sublist (p := fun row : Route => row.2.any fun z => decide (z ∈ own))
      (l := routes gs es log)).trans List.filter_sublist
    simpa [Function.comp_def] using rel.map Prod.fst
  have ids := List.Nodup.sublist (sub.map Event.id) ok.1
  exact (List.pairwise_map.mp ids).imp fun h eq => h (congrArg Event.id eq)

abbrev Permit (g : Gate) (log : List Event) (z : Event) (heard : List Event) :=
  z ∈ g.hold → Includes heard (g.pending log)

abbrev Agree (need a c : List Event) := ∀ e ∈ need, e ∈ a ↔ e ∈ c

/-- The owner may receive any suffix of notices before choosing a plan. -/
def Same (gs : List Gate) (es log own a c : List Event) :=
  ∀ more z, z ∈ own → Pending es log z → ∀ g ∈ gs,
    Permit g log z (a ++ more) ↔ Permit g log z (c ++ more)

private theorem probe {g : Gate} {z u} (held : z ∈ g.hold) (missing : u ∈ g.pending log) :
    Permit g log z (a ++ (g.pending log).filter (· != u)) ↔ u ∈ a := by
  constructor
  · intro h
    exact (List.mem_append.mp (h held u missing)).resolve_right fun bad => by
      simpa using (List.mem_filter.mp bad).2
  intro yes _ x hx
  by_cases eq : x = u
  · exact List.mem_append_left _ (eq.symm ▸ yes)
  exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,by simp [eq]⟩)

theorem same_iff (wf : WellFormed b es gs) :
    Same gs es log own a c ↔ Agree (watch (routes gs es log) own) a c := by
  constructor
  · intro same u wanted
    obtain ⟨z,mine,live,g,hg,held,missing⟩ := (mem_watch wf).mp wanted
    exact (probe held missing).symm.trans
      ((same _ z mine live g hg).trans (probe held missing))
  intro agree more z mine live g hg
  refine imp_congr_right fun held => forall_congr' fun u => forall_congr' fun missing => ?_
  rw [List.mem_append, List.mem_append,
    agree u ((mem_watch wf).mpr ⟨z,mine,live,g,hg,held,missing⟩)]

private theorem permit_at {g z pre}
    (ok : b.Checked p es) (wf : WellFormed b es gs) (hg : g ∈ gs)
    (live : Pending es log z) (sub : Includes es pre) :
    Permit g log z pre ↔ (z.id ∈ g.hold.map Event.id →
      Batch.Subset (g.waitFor.map Event.id) ((log ++ pre).map Event.id)) := by
  have entry := wf.2 g hg
  constructor
  · intro local_ active i required
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp active
    have held : z ∈ g.hold := sameEvent ok.1 x z (entry.2.1.2 x hx) live.1 eq ▸ hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp required
    rw [List.map_append,List.mem_append]
    by_cases past : u.id ∈ log.map Event.id
    · exact .inl past
    exact .inr (List.mem_map.mpr
      ⟨u,local_ held u (List.mem_filter.mpr ⟨hu,decide_eq_true past⟩),rfl⟩)
  intro allowed held u h
  obtain ⟨hu,fresh⟩ := List.mem_filter.mp h
  have present := allowed (List.mem_map.mpr ⟨_,held,rfl⟩) u.id (List.mem_map.mpr ⟨_,hu,rfl⟩)
  rw [List.map_append,List.mem_append] at present
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (present.resolve_left (of_decide_eq_true fresh))
  exact sameEvent ok.1 x u (sub x hx) (entry.1.2 _ hu) eq ▸ hx

/-- Different publishers may see different orders and duplicates. Only
    matching routed notices need evidence of a prior visible event. -/
def Local (rs : List Route) (gs : List Gate) (log more : List Event) :=
  ∀ pre z tail, more = pre ++ z :: tail →
    ∃ heard, (∀ u ∈ watch rs [z], u ∈ heard → u ∈ pre) ∧
      ∃ g ∈ gs, Permit g log z heard

theorem local_iff {more} (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es (log ++ more)) :
    Local (routes gs es log) gs log more ↔ Run gs log more := by
  have atStep (pre : List Event) z tail (eq : more = pre ++ z :: tail) :
      Pending es log z ∧ Includes es pre := by
    have inside : Includes es more := fun e h => part.2 e (List.mem_append_right _ h)
    have hz : z ∈ more := by simp [eq]
    have apart := (List.nodup_append.mp (List.map_append ▸ part.1)).2.2
    exact ⟨⟨inside z hz, fun h => apart _ h _ (List.mem_map.mpr ⟨z,hz,rfl⟩) rfl⟩,
      fun e h => inside e (eq ▸ List.mem_append_left _ h)⟩
  constructor
  · intro local_ pre z tail eq
    obtain ⟨live,sub⟩ := atStep pre z tail eq
    obtain ⟨heard,truth,g,hg,yes⟩ := local_ pre z tail eq
    refine ⟨g,hg,(permit_at ok wf hg live sub).mp ?_⟩
    intro held u missing
    exact truth u ((mem_watch wf).mpr ⟨z,by simp,live,g,hg,held,missing⟩)
      (yes held u missing)
  intro run pre z tail eq
  obtain ⟨live,sub⟩ := atStep pre z tail eq
  obtain ⟨g,hg,yes⟩ := run pre z tail eq
  exact ⟨pre,fun _ _ h => h,g,hg,(permit_at ok wf hg live sub).mpr yes⟩

theorem run_append {done more} :
    Run gs log (done ++ more) ↔ Run gs log done ∧ Run gs (log ++ done) more := by
  constructor
  · intro run
    refine ⟨run_prefix run (List.prefix_append ..),?_⟩
    intro pre z tail eq
    rw [List.append_assoc]
    exact run (done ++ pre) z tail (by simp [eq])
  rintro ⟨early,late⟩ pre z tail eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest,rfl,h⟩ | ⟨rest,hd,h⟩
  · rw [← List.append_assoc]
    exact late rest z tail h
  cases rest with
  | nil =>
    rw [List.append_nil] at hd
    subst done
    simpa using late [] z tail (by simpa using h.symm)
  | cons y ys =>
    have yz := (List.cons.inj h).1
    exact early pre z ys (by rw [hd,yz])

theorem preserve {start done more pre} (ok : b.Checked p es) (wf : WellFormed b es gs)
    (safe : Safe p start es log gs) (doneOK : Run gs log done)
    (part : PrefixOfBatch es ((log ++ done) ++ more))
    (admit : Local (routes gs es (log ++ done)) gs (log ++ done) more)
    (cut : pre <+: done ++ more) :
    ∃ state, replay p (start ++ (log ++ pre)) = some state ∧
      Valid p state ∧ Forced p (slots state) :=
  Rollout.atPrefix safe (List.append_assoc .. ▸ part)
    (run_append.mpr ⟨doneOK, (local_iff ok wf part).mp admit⟩) cut

/-- Positions are local to each source. The old observer covers positions
    strictly below the cut. Its replacement starts at the given position. -/
abbrev History := List (Event × Nat)

def past (cut : Event → Nat) (h : History) :=
  (h.filter fun x => decide (x.2 < cut x.1)).map Prod.fst

def live (start : Event → Nat) (h : History) :=
  (h.filter fun x => decide (start x.1 ≤ x.2)).map Prod.fst

/-- A source covered from the beginning needs no snapshot bit. -/
def saved (need : List Event) (start : Event → Nat) :=
  need.filter fun e => decide (0 < start e)

def snapshot (need : List Event) (start : Event → Nat) (heard : List Event) :=
  (saved need start).filter fun e => decide (e ∈ heard)

def Overlap (need : List Event) (start cut : Event → Nat) :=
  ∀ u ∈ need, start u ≤ cut u

/-- After delivery, equal messages and live reports must be sufficient
    for every future individual query at the new owner. -/
def Transfer (gs : List Gate) (es log own : List Event) (start cut : Event → Nat)
    {α : Type} (send : List Event → α) :=
  ∀ h k, send (past cut h) = send (past cut k) → live start h = live start k →
    Same gs es log own (h.map Prod.fst) (k.map Prod.fst)

variable {start cut : Event → Nat} {α : Type} {send : List Event → α}

/-- A gap hides a single report even from an unbounded snapshot. -/
theorem necessary (wf : WellFormed b es gs) (ok : Transfer gs es log own start cut send) :
    Overlap (watch (routes gs es log) own) start cut := by
  intro u need
  apply Nat.le_of_not_gt
  intro gap
  have same := ok [(u, cut u)] [] (by simp [past]) (by simp [live, Nat.not_le.mpr gap])
  simpa using (same_iff wf).mp same u need

theorem restore (wf : WellFormed b es gs)
    (cover : Overlap (watch (routes gs es log) own) start cut) (h : History) :
    Same gs es log own
      (snapshot (watch (routes gs es log) own) start (past cut h) ++ live start h)
      (h.map Prod.fst) := by
  apply (same_iff wf).mpr
  intro u wanted
  have bound := cover u wanted
  simp only [List.mem_append, snapshot, saved, List.mem_filter, decide_eq_true_eq, wanted, true_and]
  simp only [past, live, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro (⟨_, x, i, ⟨mem, _⟩, eq⟩ | ⟨x, i, ⟨mem, _⟩, eq⟩)
    · exact ⟨x,i,mem,eq⟩
    exact ⟨x,i,mem,eq⟩
  rintro ⟨x,i,mem,rfl⟩
  by_cases le : start x ≤ i
  · exact .inr ⟨x,i,⟨mem,le⟩,rfl⟩
  exact .inl ⟨by omega,x,i,⟨mem,by omega⟩,rfl⟩

theorem transfer_iff (wf : WellFormed b es gs) :
    Transfer gs es log own start cut (snapshot (watch (routes gs es log) own) start) ↔
      Overlap (watch (routes gs es log) own) start cut := by
  refine ⟨necessary wf, ?_⟩
  intro cover h k msg tail
  have left := (same_iff wf).mp (restore wf cover h)
  rw [msg,tail] at left
  have right := (same_iff wf).mp (restore wf cover k)
  exact (same_iff wf).mpr fun u hu => (left u hu).symm.trans (right u hu)

/-- A bit per required event realizes every possible history class. -/
def reports (need : List Event) (mask : {e // e ∈ need} → Bool) :=
  (need.attach.filter mask).map Subtype.val

theorem reported (need : List Event) (mask : {e // e ∈ need} → Bool) (e : {e // e ∈ need}) :
    e.val ∈ reports need mask ↔ mask e = true := by
  constructor
  · intro seen
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp seen
    cases Subtype.ext eq
    exact (List.mem_filter.mp hx).2
  · exact fun seen => List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_attach _ _, seen⟩, rfl⟩

/-- Independent early withdrawals. None is visible to the new observer. -/
def early (need : List Event) (mask : {e // e ∈ need} → Bool) : History :=
  (reports need mask).map fun u => (u, 0)

private theorem unseen {need} (mask : {e // e ∈ saved need start} → Bool) :
    live start (early (saved need start) mask) = [] := by
  unfold live
  suffices (early (saved need start) mask).filter (fun x => decide (start x.1 ≤ x.2)) = []
    by rw [this, List.map_nil]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hu
  have pos : 0 < start e.val := of_decide_eq_true (List.mem_filter.mp e.property).2
  simp [Nat.not_le.mpr pos]

/-- Every exact one-way message must distinguish all subsets of the
    sources missed at position zero, even with unlimited local computation. -/
theorem lower (wf : WellFormed b es gs) (ok : Transfer gs es log own start cut send) :
    let need := saved (watch (routes gs es log) own) start
    Function.Injective fun mask => send (past cut (early need mask)) := by
  intro need a c eq
  have agree := (same_iff wf).mp (ok (early need a) (early need c) eq
    ((unseen a).trans (unseen c).symm))
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [← reported, ← reported]
  simpa [early, Function.comp_def] using agree e.val (List.mem_filter.mp e.property).1

end Koto.Discovery.Notice
