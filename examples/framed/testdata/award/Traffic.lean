import Proof.TransportFile

/-! Count physical issues in a continuation, including retransmission.
A packet is identified by both its directed exchange and payload. -/
namespace Koto.Port.Transport.Traffic

/-- The receiver has already consumed this packet or a provider copy
can deliver it without a new issue. -/
def covered (p : Program) (s : State) (v : Packet) : Prop :=
  prior p s.pc (· = .receive v) ∨ available s v

private theorem fresh {s : State} {v w : Packet} (h : available (issue s w) v) :
    available s v ∨ v = w := by
  rcases h with seen | ⟨i,hi,get⟩
  · exact .inl (.inl seen)
  simp only [issue,List.getElem?_append] at get
  split at get
  · rename_i lt
    simp only [issue,List.mem_cons,Nat.ne_of_lt lt,false_or] at hi
    exact .inl (.inr ⟨i,hi,get⟩)
  · exact .inr (List.mem_singleton.mp (List.mem_of_getElem? get))

private theorem one {p : Program} {s t : State} {e : Event} (h : step p s e = some t) :
    ∃ xs, t.copies = s.copies ++ xs ∧
      ∀ v, covered p t v → covered p s v ∨ v ∈ xs := by
  have pos := (single h).1
  cases e with
  | call r =>
    change direct s.pc r = t.pc at pos
    have op := h
    simp only [step,invoke,bind,Option.bind_eq_some_iff] at op
    obtain ⟨i,hi,row,hr,c,hc,out⟩ := op
    have old (v : Packet) (hv : prior p t.pc (· = .receive v)) : covered p s v := by
      rw [← pos,prior_step hi hr hc] at hv
      rcases hv with prior|rfl
      · exact .inl prior
      · exact .inr (.inl (receive hi (by simp [hr,hc]) h).1)
    suffices ∃ xs, t.copies = s.copies ++ xs ∧
        ∀ v, available t v → available s v ∨ v ∈ xs by
      obtain ⟨xs,hx,rest⟩ := this
      exact ⟨xs,hx,fun v hv => hv.elim (fun a => .inl (old v a))
        (fun a => (rest v a).imp Or.inr id)⟩
    cases c with
    | send w =>
      cases out
      exact ⟨[w],rfl,fun _ ok => (fresh ok).imp id (fun eq => List.mem_singleton.mpr eq)⟩
    | localStep =>
      cases out
      exact ⟨[],(List.append_nil _).symm,fun _ => Or.inl⟩
    | receive w =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp out
      cases eq
      exact ⟨[],(List.append_nil _).symm,fun _ => Or.inl⟩
  | retry a =>
    simp [step,bind,Option.bind_eq_some_iff] at h
    obtain ⟨w,_,rfl⟩ := h
    refine ⟨[w],rfl,fun v hv => ?_⟩
    exact hv.elim (fun ok => .inl (.inl ok))
      (fun ok => (fresh ok).imp Or.inr List.mem_singleton.mpr)
  | arrive a w =>
    simp [step] at h
    obtain ⟨⟨ha,hv⟩,rfl⟩ := h
    refine ⟨[],(List.append_nil _).symm,fun v => Or.inl ∘ ?_⟩
    simp only [covered,record_available ha hv]
    exact id
  | drop a =>
    simp [step] at h
    obtain ⟨_,rfl⟩ := h
    refine ⟨[],(List.append_nil _).symm,fun v hv => .inl (hv.imp id ?_)⟩
    simp only [available,List.mem_filter]
    rintro (seen | ⟨b,ok,copy⟩)
    · exact .inl seen
    · exact .inr ⟨b,ok.imp And.left id,copy⟩
  | settle a | switch a =>
    simp only [step] at h
    split at h <;> cases h <;> exact ⟨[],(List.append_nil _).symm,fun _ => Or.inl⟩

theorem issued {p : Program} {s t : State} {es : List Event} (path : run p s es = some t) :
    ∃ xs, t.copies = s.copies ++ xs ∧
      ∀ v, covered p t v → covered p s v ∨ v ∈ xs := by
  induction es generalizing s with
  | nil =>
    cases path
    exact ⟨[],(List.append_nil _).symm,fun _ => Or.inl⟩
  | cons e es ih =>
    obtain ⟨m,h,rest⟩ := Option.bind_eq_some_iff.mp path
    obtain ⟨xs,hx,first⟩ := one h
    obtain ⟨ys,hy,last⟩ := ih rest
    refine ⟨xs ++ ys,by rw [hy,hx,List.append_assoc],fun v hv => ?_⟩
    rw [List.mem_append,← or_assoc]
    exact (last v hv).imp (first v) id

/-- Every list of distinct unavailable packets required by new receives
is a lower bound, regardless of delivery order or custodian release. -/
theorem minimum {p : Program} {s t : State} {es : List Event}
    (path : run p s es = some t) (needed : List Packet) (unique : needed.Nodup)
    (demand : ∀ v ∈ needed, prior p t.pc (· = .receive v) ∧ ¬ covered p s v) :
    s.copies.length + needed.length ≤ t.copies.length := by
  obtain ⟨xs,hx,gain⟩ := issued path
  rw [hx,List.length_append]
  exact Nat.add_le_add_left (unique.length_le_of_subset fun {v} hv =>
    (gain v (.inl (demand v hv).1)).resolve_left (demand v hv).2) _

end Koto.Port.Transport.Traffic
