import Proof.PortTransport

/-! A provider copy has exactly one custodian until its release. The
history index survives settlement, including a retry of a settled copy. -/
namespace Koto.Port.Transport

def held (s : State) (a : Nat) := a ∈ s.loans.map Prod.fst

def valid (s : State) : Prop :=
  (s.loans.map Prod.fst).Nodup ∧ ∀ a, held s a → a < s.copies.length

def retired (s : State) (a : Nat) := a < s.copies.length ∧ ¬held s a

theorem issue_valid {s : State} (h : valid s) (v : Packet) :
    valid (issue s v) ∧ ∀ a, retired s a → retired (issue s v) a := by
  have fresh : ¬ held s s.copies.length := fun ha => Nat.lt_irrefl _ (h.2 _ ha)
  simp only [valid,held,retired,issue,List.map_cons,List.nodup_cons,List.mem_cons,
    List.length_append,List.length_cons,List.length_nil] at *
  rcases h with ⟨uniq,bound⟩
  refine ⟨⟨⟨fresh,uniq⟩,fun a ha => ?_⟩,fun a ha => ?_⟩
  · rcases ha with rfl|h
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (bound _ h)
  · exact ⟨Nat.lt_succ_of_lt ha.1,fun k => k.elim (Nat.ne_of_lt ha.1) ha.2⟩

def safe (s t : State) :=
  valid t ∧ ∀ a, retired s a → retired t a

theorem safe_step {p : Program} {s t : State} {e : Event} (h : valid s)
    (ok : step p s e = some t) : safe s t := by
  cases e with
  | call r =>
    simp only [step,invoke,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨i,_,row,_,op,_,ok⟩ := ok
    cases op with
    | send v =>
      cases ok
      exact issue_valid h v
    | localStep => cases ok; exact ⟨h,fun _ => id⟩
    | receive v =>
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨h,fun _ => id⟩
  | retry a =>
    simp [step,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨v,_,rfl⟩ := ok
    exact issue_valid h v
  | arrive a v | switch ks | drop a =>
    simp only [step] at ok
    split at ok <;> cases ok <;> exact ⟨h,fun _ => id⟩
  | settle a =>
    simp [step] at ok
    obtain ⟨_,rfl⟩ := ok
    have sub := (List.filter_sublist (p := fun d : Nat × Nat => d.1 != a) (l := s.loans)).map Prod.fst
    exact ⟨⟨h.1.sublist sub,fun b hb => h.2 b (sub.subset hb)⟩,
      fun _ hb => ⟨hb.1,fun l => hb.2 (sub.subset l)⟩⟩

theorem safe_prefix {p : Program} {s t : State} {es : List Event} (h : valid s)
    (ok : run p s es = some t) : safe s t := by
  induction es generalizing s with
  | nil => cases ok; exact ⟨h,fun _ => id⟩
  | cons e es ih =>
    obtain ⟨u,he,hu⟩ := Option.bind_eq_some_iff.mp ok
    have first := safe_step h he
    have rest := ih first.1 hu
    exact ⟨rest.1,fun a k => rest.2 a (first.2 a k)⟩

theorem unique {p : Program} {t : State} {es : List Event}
    (ok : run p (start p) es = some t) : valid t :=
  (safe_prefix (by simp [start,valid,held]) ok).1

theorem no_reuse {p : Program} {s u t : State} {a : Nat} {es : List Event} (h : valid s)
    (settled : step p s (.settle a) = some u) (ok : run p u es = some t) :
    step p t (.settle a) = none := by
  have k : retired u a := by
    simp only [step] at settled
    split at settled
    · rename_i ha
      cases settled
      exact ⟨h.2 a ha,by simp [held]⟩
    · contradiction
  have no := ((safe_prefix (safe_step h settled).1 ok).2 a k).2
  simpa [step,held] using no

end Koto.Port.Transport
