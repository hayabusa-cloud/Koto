import Proof.DiscoveryBarrier

/-! Connect the barrier probes to actual generation-checked membership
    prefixes. A publication can replace an occupied place by a spare. -/
namespace Koto.Discovery.Batch

private def compatible (x y : Ticket) : Bool :=
  match x.slot, y.slot with
  | some old, some next => decide (old.kind = next.kind) && next.vacant
  | _, _ => true

/-- Local checks against the input book. Each ID changes once in a batch. -/
abbrev Checked (b : Batch) (p : Policy) (es : List Event) :=
  (es.map Event.id).Nodup ∧ b.updates.map Ticket.id = es.map Event.id ∧
  (∀ e ∈ es, ∃ t ∈ b.updates, t.id = e.id ∧
    advance p e (b.before.find? (·.id == e.id)) = some t) ∧
  (∀ t ∈ b.updates, ∀ u ∈ b.updates, t.id = u.id → t = u) ∧
  (∀ t ∈ b.before, ∀ u ∈ b.updates, t.id = u.id → compatible t u = true)

abbrev PrefixOfBatch (es log : List Event) :=
  (log.map Event.id).Nodup ∧ ∀ e ∈ log, e ∈ es

private def Snapshot (b : Batch) (done : List String) (state : List Ticket) :=
  ∀ t, t ∈ state ↔ (t ∈ b.before ∧ t.id ∉ done) ∨ (t ∈ b.updates ∧ t.id ∈ done)

private def Untouched (b : Batch) (done : List String) (state : List Ticket) :=
  ∀ id ∉ done, state.find? (·.id == id) = b.before.find? (·.id == id)

private theorem replayRows {b : Batch} {p : Policy} {es} (ok : b.Checked p es)
    (log : List Event) (sub : PrefixOfBatch es log) :
    ∃ state, log.reverse.foldlM (step p) b.before = some state ∧
      b.Snapshot (log.map Event.id) state ∧ b.Untouched (log.map Event.id) state := by
  induction log with
  | nil => exact ⟨b.before, rfl, by simp [Snapshot], fun _ _ => rfl⟩
  | cons e log ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp sub.1
    obtain ⟨state, run, snap, untouched⟩ := ih ⟨distinct, fun a ha => sub.2 a (.tail _ ha)⟩
    obtain ⟨t, ht, eq, valid⟩ := ok.2.2.1 e (sub.2 _ (.head _))
    refine ⟨t :: state.filter (·.id != e.id), ?_, ?_, ?_⟩
    · simp [List.reverse_cons, List.foldlM_append, run, step, untouched _ fresh, valid]
    · intro u
      simp only [List.mem_cons, List.mem_filter, bne_iff_ne, snap u, List.map_cons]
      have uniq := ok.2.2.2.1 u
      by_cases same : u.id = e.id
      · have : u ∈ b.updates ↔ u = t := ⟨fun hu => uniq hu t ht (same.trans eq.symm),
          fun h => h.symm ▸ ht⟩
        simp [same, this]
      · have diff : u ≠ t := fun h => same ((congrArg Ticket.id h).trans eq)
        simp [diff, same]
    · intro id missing
      simp only [List.map_cons, List.mem_cons, not_or] at missing
      rw [← untouched id missing.2, List.find?_cons, List.find?_filter]
      have clean : (fun t : Ticket => decide ((t.id != e.id) = true ∧ (t.id == id) = true)) =
          (fun t => t.id == id) := by
        funext x
        by_cases h : x.id = id <;> simp [h, missing.1]
      rw [clean, eq, beq_eq_false_iff_ne.mpr (Ne.symm missing.1)]

private theorem sides {b : Batch} {p : Policy} {es} (ok : b.Checked p es)
    {id} (d : id ∈ b.withdrawals) (u : id ∈ b.publications) : False := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp d
  obtain ⟨v, hv, eq⟩ := List.mem_map.mp u
  obtain ⟨ht, none⟩ := List.mem_filter.mp ht
  obtain ⟨hv, some⟩ := List.mem_filter.mp hv
  have := ok.2.2.2.1 v hv t ht eq
  subst v
  cases h : t.slot <;> simp [h] at none some

private def Corresponds (b : Batch) (done h : List String) :=
  (∀ id ∈ b.withdrawals, id ∈ h ↔ id ∈ done) ∧
  (∀ id ∈ b.publications, id ∈ h ↔ id ∉ done)

private theorem probe_iff {b : Batch} {p : Policy} {es done state h}
    (apart : p.host ∉ p.accepts) (ok : b.Checked p es)
    (snap : b.Snapshot done state) (valid : ∀ id ∈ done, id ∈ b.updates.map Ticket.id)
    (match_ : b.Corresponds done h) :
    Forced p (b.probe h) ↔ Forced p (slots state) := by
  have pub {t : Ticket} (hu : t ∈ b.updates) {s} (hs : t.slot = some s) :
      t.id ∈ h ↔ t.id ∉ done :=
    match_.2 _ (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨hu, by simp [hs]⟩, rfl⟩)
  constructor
  · intro safe
    obtain ⟨cut, ⟨cover, keep⟩, _⟩ := (forced_iff p _ apart).mp safe
    refine forced cover fun s hs => keep s ?_
    obtain ⟨t, ht, slot⟩ := List.mem_filterMap.mp hs
    apply List.mem_filterMap.mpr
    refine ⟨t, ?_, slot⟩
    rw [List.mem_append]
    rcases (snap t).mp ht with ⟨old, still⟩ | ⟨new, seen⟩
    · exact .inl (List.mem_filter.mpr ⟨old, decide_eq_true fun d hid =>
        still ((match_.1 _ d).mp hid)⟩)
    · exact .inr (List.mem_filter.mpr ⟨new, decide_eq_true fun hid =>
        (pub new slot).mp hid seen⟩)
  · intro safe
    obtain ⟨cut, ⟨cover, keep⟩, _⟩ := (forced_iff p _ apart).mp safe
    have guarded {t : Ticket} {s} (ht : t ∈ state) (hs : t.slot = some s) : Keeps cut s :=
      keep s (List.mem_filterMap.mpr ⟨t, ht, hs⟩)
    refine forced cover fun s hs => ?_
    obtain ⟨t, ht, slot⟩ := List.mem_filterMap.mp hs
    rcases List.mem_append.mp ht with old | new
    · obtain ⟨ht, active⟩ := List.mem_filter.mp old
      by_cases seen : t.id ∈ done
      · obtain ⟨u, hu, same⟩ := List.mem_map.mp (valid _ seen)
        have pair := ok.2.2.2.2 t ht u hu same.symm
        cases next : u.slot with
        | none =>
          have d : t.id ∈ b.withdrawals :=
            List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [next]⟩, same⟩
          exact False.elim (of_decide_eq_true active d ((match_.1 _ d).mpr seen))
        | some spare =>
          simp [compatible, slot, next] at pair
          have guard := guarded ((snap u).mpr (.inr ⟨hu, same.symm ▸ seen⟩)) next
          intro reach
          have impossible := (guard (pair.1 ▸ reach)).1
          simp [pair.2] at impossible
      · exact guarded ((snap t).mpr (.inl ⟨ht, seen⟩)) slot
    · obtain ⟨hu, active⟩ := List.mem_filter.mp new
      have seen := Classical.byContradiction fun missing =>
        of_decide_eq_true active ((pub hu slot).mpr missing)
      exact guarded ((snap t).mpr (.inr ⟨hu, seen⟩)) slot

/-- The host may publish z only after every a that z waits for has left.
    This checks visibility at a single prefix. Apply it at every commit. -/
def Respects (b : Batch) (wait : Waits) (log : List Event) : Prop :=
  ∀ a ∈ b.withdrawals, ∀ z ∈ b.publications, wait a z →
    z ∈ log.map Event.id → a ∈ log.map Event.id

def Preserves (b : Batch) (p : Policy) (es : List Event) (wait : Waits) : Prop :=
  ∀ log, PrefixOfBatch es log → b.Respects wait log →
    ∃ state, log.foldlM (step p) b.before = some state ∧ Forced p (slots state)

private theorem atPrefix {b : Batch} {p : Policy} {es log h}
    (apart : p.host ∉ p.accepts) (ok : b.Checked p es)
    (sub : PrefixOfBatch es log) (same : b.Corresponds (log.map Event.id) h) :
    Forced p (b.probe h) ↔
      ∃ state, log.foldlM (step p) b.before = some state ∧ Forced p (slots state) := by
  have rev : PrefixOfBatch es log.reverse := by
    refine ⟨?_, fun e he => sub.2 e (List.mem_reverse.mp he)⟩
    rw [List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr sub.1
  obtain ⟨state, run, snap, _⟩ := replayRows ok _ rev
  rw [List.reverse_reverse] at run
  simp only [Snapshot, List.map_reverse, List.mem_reverse] at snap
  have valid : ∀ id ∈ log.map Event.id, id ∈ b.updates.map Ticket.id := by
    rw [ok.2.1]
    exact fun _ hit => List.map_subset Event.id (fun _ he => sub.2 _ he) hit
  rw [run, probe_iff apart ok snap valid same]
  simp

/-- Exactness for every selection of events in every order. A selection
    respecting the waits at its end can be reached by withdrawing first. -/
theorem replay_iff {b : Batch} {p : Policy} {es wait}
    (apart : p.host ∉ p.accepts) (ok : b.Checked p es) :
    b.Safe p wait ↔ b.Preserves p es wait := by
  constructor
  · intro safe log sub held
    let done := log.map Event.id
    let h := b.withdrawals.filter (· ∈ done) ++ b.publications.filter (· ∉ done)
    have same : b.Corresponds done h := by
      constructor
      · intro id d
        have neg : id ∉ b.publications := fun u => sides ok d u
        simp [h, d, neg]
      · intro id u
        have neg : id ∉ b.withdrawals := fun d => sides ok d u
        simp [h, u, neg]
    apply (atPrefix apart ok sub same).mp
    refine safe h fun a d z u w => ?_
    by_cases seen : z ∈ done
    · exact .inl ((same.1 a d).mpr (held a d z u w seen))
    · exact .inr ((same.2 z u).mpr seen)
  · intro preserve h allowed
    let choose := fun id : String =>
      if id ∈ b.withdrawals then decide (id ∈ h) else decide (id ∉ h)
    let log := es.filter fun e => choose e.id
    have ids : log.map Event.id = (es.map Event.id).filter choose :=
      by rw [List.filter_map] <;> rfl
    have sub : PrefixOfBatch es log :=
      ⟨ids.symm ▸ ok.1.sublist List.filter_sublist,
       fun _ he => (List.mem_filter.mp he).1⟩
    have same : b.Corresponds (log.map Event.id) h := by
      rw [ids, ← ok.2.1]
      constructor
      · intro id d
        obtain ⟨t, ht, eq⟩ := List.mem_map.mp d
        have mem : id ∈ b.updates.map Ticket.id :=
          List.mem_map.mpr ⟨t, (List.mem_filter.mp ht).1, eq⟩
        simp [mem, choose, d]
      · intro id u
        have neg : id ∉ b.withdrawals := fun d => sides ok d u
        obtain ⟨t, ht, eq⟩ := List.mem_map.mp u
        have mem : id ∈ b.updates.map Ticket.id :=
          List.mem_map.mpr ⟨t, (List.mem_filter.mp ht).1, eq⟩
        simp [mem, choose, neg]
    exact (atPrefix apart ok sub same).mpr (preserve log sub fun a d z u w seen =>
      (same.1 _ d).mp ((allowed a d z u w).resolve_right fun no => (same.2 _ u).mp no seen))

/-- Checked bounds on both sides. The optimizing search is outside the
    proof. The inputs suffice to check either side by computation. -/
structure Plan where
  drop : List String
  hold : List String
  left : List String
  right : List String
  retirements : List Challenge
  arrivals : List Challenge

abbrev Certifies (b : Batch) (p : Policy) (plan : Plan) :=
  p.host ∉ p.accepts ∧
  Subset plan.drop b.withdrawals ∧ Subset plan.hold b.publications ∧
  Boundary p (b.probe plan.drop) plan.left ∧ Boundary p (b.probe plan.hold) plan.right ∧
  b.Packing p b.withdrawals plan.retirements ∧ b.Packing p b.publications plan.arrivals ∧
  plan.retirements.length = plan.drop.length ∧ plan.arrivals.length = plan.hold.length

theorem install {b : Batch} {p : Policy} {es plan}
    (valid : b.Checked p es) (proof : b.Certifies p plan) :
    b.Preserves p es (barrier plan.drop plan.hold) := by
  obtain ⟨apart, d, u, left, right, _⟩ := proof
  exact (replay_iff apart valid).mp (protect apart d u
    (forced left.1 left.2) (forced right.1 right.2))

theorem minimum {b : Batch} {p : Policy} {es plan}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    {wait drop hold} (d : Subset drop b.withdrawals) (u : Subset hold b.publications)
    (sub : b.Within wait drop hold) (safe : b.Preserves p es wait) :
    plan.drop.length ≤ drop.length ∧ plan.hold.length ≤ hold.length := by
  obtain ⟨apart, _, _, _, _, l, r, ld, rh⟩ := proof
  rw [← ld, ← rh]
  exact lower apart l r d u sub ((replay_iff apart valid).mpr safe)

theorem commit {b : Batch} {p : Policy} {es plan start log}
    (input : replay p start = some b.before)
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (sub : PrefixOfBatch es log) (ordered : b.Respects (barrier plan.drop plan.hold) log) :
    ∃ state, replay p (start ++ log) = some state ∧ Valid p state ∧ Forced p (slots state) := by
  obtain ⟨state, run, fixed⟩ := install valid proof log sub ordered
  have full : replay p (start ++ log) = some state := by
    unfold replay at *
    rw [List.foldlM_append, input]
    exact run
  exact ⟨state, full, replay_valid full, fixed⟩

/-- Inspect only the part before the first held publication. A log may
    end there, even if some withdrawals are still pending. -/
abbrev Plan.InOrder (plan : Plan) (log : List Event) :=
  let early := log.takeWhile fun e => decide (e.id ∉ plan.hold)
  early = log ∨ Subset plan.drop (early.map Event.id)

theorem inOrder_iff {b : Batch} {p : Policy} {es plan log}
    (valid : b.Checked p es) (proof : b.Certifies p plan) :
    plan.InOrder log ↔
      ∀ pre, pre <+: log → b.Respects (barrier plan.drop plan.hold) pre := by
  let free := fun e : Event => decide (e.id ∉ plan.hold)
  let early := log.takeWhile free
  have split : early ++ log.dropWhile free = log := List.takeWhile_append_dropWhile
  constructor
  · intro order pre cut a _ z _ wait seen
    have late : ¬ pre <+: early := by
      intro before
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((before.map Event.id).subset seen)
      have outside : free e = true := List.all_eq_true.mp List.all_takeWhile e he
      exact (show e.id ∉ plan.hold from of_decide_eq_true outside) wait.2
    rcases order with whole | ready
    · change early = log at whole
      rw [whole] at late
      exact False.elim (late cut)
    · have past := (List.prefix_or_prefix_of_prefix cut (List.takeWhile_prefix free)).resolve_left late
      exact (past.map Event.id).subset (ready a wait.1)
  · intro all
    cases tail : log.dropWhile free with
    | nil =>
      rw [tail, List.append_nil] at split
      exact .inl split
    | cons e rest =>
      have held : e.id ∈ plan.hold := by
        have first := List.head?_dropWhile_not free log
        rw [tail] at first
        simpa [free] using first
      have cut : early ++ [e] <+: log := ⟨rest, by
        rw [tail] at split
        rw [List.append_assoc]
        exact split⟩
      refine .inr fun a ha => ?_
      have d := proof.2.1 a ha
      have u := proof.2.2.1 e.id held
      have seen := all _ cut a d e.id u ⟨ha, held⟩ (by simp)
      rw [List.map_append, List.mem_append] at seen
      refine seen.resolve_right fun h => ?_
      have eq : a = e.id := by simpa using h
      exact sides valid d (eq.symm ▸ u)

/-- A single check of the recorded changes supplies both premises of
    `commit` at every cut, including the empty and incomplete ones. -/
theorem atEachPrefix {b : Batch} {p : Policy} {es plan log pre}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (part : PrefixOfBatch es log) (order : plan.InOrder log) (cut : pre <+: log) :
    PrefixOfBatch es pre ∧ b.Respects (barrier plan.drop plan.hold) pre :=
  ⟨⟨part.1.sublist (cut.map Event.id).sublist, fun e he => part.2 e (cut.subset he)⟩,
    (inOrder_iff valid proof).mp order pre cut⟩

/-- Keep the original events and their proposal order. Only changes
    still behind the selected barrier need to wait. -/
def Plan.enabled (plan : Plan) (es log : List Event) : List Event :=
  let seen := log.map Event.id
  es.filter fun e => decide (e.id ∉ seen ∧ (e.id ∈ plan.hold → Subset plan.drop seen))

private theorem enabled_mem {plan : Plan} {es log e} :
    e ∈ plan.enabled es log ↔ e ∈ es ∧ e.id ∉ log.map Event.id ∧
      (e.id ∈ plan.hold → Subset plan.drop (log.map Event.id)) := by
  simp only [Plan.enabled, List.mem_filter, decide_eq_true_eq]

/-- Any selection from a single result, in any order, can be appended
    without rechecking the barrier between changes. -/
theorem enabled_order {b : Batch} {p : Policy} {es plan log more}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (part : PrefixOfBatch es log) (order : plan.InOrder log)
    (pick : PrefixOfBatch (plan.enabled es log) more) :
    PrefixOfBatch es (log ++ more) ∧ plan.InOrder (log ++ more) := by
  have chosen := fun e he => enabled_mem.mp (pick.2 e he)
  refine ⟨⟨?_, ?_⟩, (inOrder_iff valid proof).mpr ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨part.1, pick.1, ?_⟩
    intro a ha z hz eq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    exact (chosen e he).2.1 (eq ▸ ha)
  · intro e he
    exact (List.mem_append.mp he).elim (part.2 e) fun h => (chosen e h).1
  · have past := (inOrder_iff valid proof).mp order
    intro pre cut
    rcases List.prefix_or_prefix_of_prefix cut (List.prefix_append log more) with early | late
    · exact past _ early
    intro a ha z hz wait posted
    apply (late.map Event.id).subset
    have present := (cut.map Event.id).subset posted
    rw [List.map_append, List.mem_append] at present
    rcases present with old | new
    · exact past _ List.prefix_rfl a ha z hz wait old
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp new
    exact (chosen e he).2.2 wait.2 a wait.1

/-- Exact for the installed plan, even when a different plan of the same
    cost would admit a different first change. -/
theorem enabled_iff {b : Batch} {p : Policy} {es plan log} {e : Event}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (part : PrefixOfBatch es log) (order : plan.InOrder log) :
    e ∈ plan.enabled es log ↔
      PrefixOfBatch es (log ++ [e]) ∧ plan.InOrder (log ++ [e]) := by
  constructor
  · intro h
    exact enabled_order valid proof part order ⟨by simp, by simpa using h⟩
  · rintro ⟨sub, ordered⟩
    have unique := sub.1
    rw [List.map_append, List.nodup_append] at unique
    refine enabled_mem.mpr ⟨sub.2 _ (by simp), fun seen =>
      unique.2.2 _ seen _ (by simp) rfl, ?_⟩
    intro held a ha
    have d := proof.2.1 a ha
    have u := proof.2.2.1 e.id held
    have seen := (inOrder_iff valid proof).mp ordered _ List.prefix_rfl
      a d e.id u ⟨ha, held⟩ (by simp)
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at seen
    exact seen.resolve_right fun eq => sides valid d (eq.symm ▸ u)

/-- Taking the full list releases every remaining change. This is a
    bound on rounds of admission, independent of actual delivery. -/
theorem enabled_second {b : Batch} {p : Policy} {es plan log more}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (done : plan.enabled es log ⊆ more) :
    ∀ e ∈ es, e.id ∉ (log ++ more).map Event.id → e ∈ plan.enabled es (log ++ more) := by
  intro e he pending
  refine enabled_mem.mpr ⟨he, pending, ?_⟩
  intro _ a ha
  have d := proof.2.1 a ha
  have proposed : a ∈ es.map Event.id := by
    rw [← valid.2.1]
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp d
    exact List.mem_map.mpr ⟨t, (List.mem_filter.mp ht).1, eq⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp proposed
  rw [List.map_append, List.mem_append]
  by_cases seen : x.id ∈ log.map Event.id
  · exact .inl seen
  · exact .inr (List.mem_map_of_mem (done (enabled_mem.mpr ⟨hx, seen,
      fun held => False.elim (sides valid d (proof.2.2.1 _ held))⟩)))

/-- A valid incomplete log always has a next change. -/
theorem enabled_empty_iff {b : Batch} {p : Policy} {es plan log}
    (valid : b.Checked p es) (proof : b.Certifies p plan)
    (part : PrefixOfBatch es log) (order : plan.InOrder log) :
    plan.enabled es log = [] ↔ es.length - log.length = 0 := by
  constructor
  · intro none
    have free := enabled_second valid proof (log := log) (more := []) (by simp [none])
    simp only [List.append_nil, none, List.not_mem_nil, imp_false, Classical.not_not] at free
    have smaller := valid.1.length_le_of_subset (l₂ := log.map Event.id) (by
      intro id h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact free e he)
    simpa [Nat.sub_eq_zero_iff_le] using smaller
  · intro complete
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have step := ((enabled_iff valid proof part order).mp he).1
    have longer := step.1.length_le_of_subset (List.map_subset Event.id (fun _ h => step.2 _ h))
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at longer
    omega

end Koto.Discovery.Batch
