import Proof.ConcurrentRun

/-! Comparing a cut with the last cut before an observer's next event. -/
namespace Koto.Concurrent
namespace Observer

variable {State Event Role Port : Type}
variable {step : State → Event → State → Prop} {view : Role → Event → Option Port}

def count (see : Event → Option Port) (w : List Event) : Nat := (w.filterMap see).length
private def cost (see : Event → Option Port) (e : Event) : Nat :=
  if (see e).isSome then 1 else 0

private theorem count_cons (see : Event → Option Port) (e : Event) (es : List Event) :
    count see (e :: es) = cost see e + count see es := by
  cases obs : see e <;> simp [count, cost, obs, Nat.add_comm]

private def Limited (step : State → Event → State → Prop) (see : Event → Option Port)
    (s : State × Nat) (e : Event) (t : State × Nat) : Prop :=
  step s.1 e t.1 ∧ s.2 = t.2 + cost see e

private theorem limited_commutes (law : Commutes step view) (r : Role) :
    Commutes (Limited step (view r)) view := by
  constructor
  · intro s e t u first other
    obtain ⟨a, ha⟩ := first
    obtain ⟨b, hb⟩ := other
    exact Prod.ext (law.unique a b) (by omega)
  · intro s a b t u first other ne
    obtain ⟨pa, ha⟩ := first
    obtain ⟨pb, hb⟩ := other
    obtain ⟨v, right, left⟩ := law.diamond pa pb ne
    have zero : cost (view r) a = 0 ∨ cost (view r) b = 0 := by
      rcases law.separate pa pb ne r with one | two
      · exact Or.inl (by simp [cost, one])
      · exact Or.inr (by simp [cost, two])
    exact ⟨(v, s.2 - cost (view r) a - cost (view r) b),
      ⟨right, by dsimp; omega⟩, ⟨left, by dsimp; omega⟩⟩
  · exact fun a b => law.separate a.1 b.1

private theorem withLimit (see : Event → Option Port) (run : Path step s w t) (left : Nat) :
    Path (Limited step see) (s, count see w + left) w (t, left) := by
  induction run with
  | nil => simp [count]; exact .nil
  | @cons s e t es u st _ ih =>
    exact .cons (t := (t, count see es + left)) ⟨st, by dsimp; rw [count_cons]; omega⟩ ih

private theorem forgetLimit (see : Event → Option Port) {s t : State × Nat}
    (run : Path (Limited step see) s w t) :
    Path step s.1 w t.1 ∧ s.2 = count see w + t.2 := by
  induction run with
  | nil => exact ⟨.nil, by simp [count]⟩
  | cons st _ ih =>
    exact ⟨.cons st.1 ih.1, by rw [st.2, ih.2, count_cons]; omega⟩

/-- Under any finite list of local limits, a run that cannot advance within
    the limits contains the local history of every other admitted prefix. -/
theorem bounded_complete (law : Commutes step view) (limits : List (Role × Nat))
    (reference : Path step s h f)
    (fits : ∀ b ∈ limits, count (view b.1) h ≤ b.2)
    (full : ∀ e t, step f e t →
      ∃ b ∈ limits, count (view b.1) h = b.2 ∧ (view b.1 e).isSome = true)
    (run : Path step s w u)
    (within : ∀ b ∈ limits, count (view b.1) w ≤ b.2) :
    ∃ tail, Path step u tail f ∧
      ∀ r, (w ++ tail).filterMap (view r) = h.filterMap (view r) := by
  induction limits generalizing State with
  | nil =>
    have stopped : ∀ e t, ¬step f e t := by
      intro e t st
      obtain ⟨b, mem, _⟩ := full e t st
      exact List.not_mem_nil mem
    obtain ⟨tail, run, _, words⟩ := complete_prefix law run reference stopped
    exact ⟨tail, run, words⟩
  | cons b rest ih =>
    have hf := fits b List.mem_cons_self
    have hw := within b List.mem_cons_self
    let credits := fun (z : List Event) => b.2 - count (view b.1) z
    have start (z : List Event) (enough : count (view b.1) z ≤ b.2) :
        count (view b.1) z + credits z = b.2 := by dsimp [credits]; omega
    have ref' := withLimit (view b.1) reference (credits h)
    have run' := withLimit (view b.1) run (credits w)
    rw [start h hf] at ref'
    rw [start w hw] at run'
    have stopped : ∀ e t, Limited step (view b.1) (f, credits h) e t →
        ∃ d ∈ rest, count (view d.1) h = d.2 ∧ (view d.1 e).isSome = true := by
      rintro e t ⟨st, credit⟩
      obtain ⟨d, member, atLimit, observes⟩ := full e t.1 st
      rcases List.mem_cons.mp member with same | later
      · subst d
        simp [credits, atLimit, cost, observes] at credit
      · exact ⟨d, later, atLimit, observes⟩
    obtain ⟨tail, run, words⟩ := ih (limited_commutes law b.1) ref'
      (fun d mem => fits d (List.mem_cons_of_mem _ mem)) stopped run'
      (fun d mem => within d (List.mem_cons_of_mem _ mem))
    exact ⟨tail, (forgetLimit _ run).1, words⟩

/-- If every enabled step at a cut would advance this observer, every other
    cut at the same observer count can reach it without advancing the observer. -/
theorem catchUp (law : Commutes step view) (r : Role) (first : Path step s w u)
    (last : Path step s z v) (same : count (view r) w = count (view r) z)
    (wait : ∀ e t, step v e t → (view r e).isSome = true) :
    ∃ tail, Path step u tail v ∧ count (view r) tail = 0 := by
  have stop : ∀ e t, ¬Limited step (view r) (v, 0) e t := by
    rintro e t ⟨st, credit⟩
    have one : cost (view r) e = 1 := by simp [cost, wait _ _ st]
    simp [one] at credit
  have a := withLimit (view r) first 0
  have b := withLimit (view r) last 0
  rw [same] at a
  obtain ⟨tail, run, _, _⟩ := complete_prefix (limited_commutes law r) a b stop
  obtain ⟨base, clock⟩ := forgetLimit _ run
  exact ⟨tail, base, by simpa using clock.symm⟩

/-- Every enabled step at this state advances the observer. -/
def Only (step : State → Event → State → Prop) (see : Event → Option Port) (s : State) : Prop :=
  ∀ e t, step s e t → (see e).isSome = true

/-- An observed step runs only when every enabled step would be observed. -/
inductive Deferred (step : State → Event → State → Prop) (see : Event → Option Port) :
    State → List Event → State → Prop where
  | nil {s} (stopped : ∀ e t, ¬step s e t) : Deferred step see s [] s
  | cons {s e t es f} (first : step s e t) (wait : (see e).isSome = true → Only step see s)
      (rest : Deferred step see t es f) : Deferred step see s (e :: es) f

theorem Deferred.path (late : Deferred step see s h f) : Path step s h f := by
  induction late with
  | nil => exact .nil
  | cons st _ _ ih => exact .cons st ih

theorem Deferred.stopped (late : Deferred step see s h f) : ∀ e t, ¬step f e t := by
  induction late with
  | nil stop => exact stop
  | cons _ _ _ ih => exact ih

/-- Every reference reaching a stopped state has such a schedule. Each
    chosen step leaves a reference with one fewer commitment. -/
theorem deferred_exists (law : Commutes step view) (r : Role)
    (ref : Path step s h f) (stop : ∀ e t, ¬step f e t) :
    ∃ z, Deferred step (view r) s z f := by
  generalize size : h.length = k
  induction k using Nat.strongRecOn generalizing s h with
  | ind k ih =>
    cases ref with
    | nil => exact ⟨[], .nil stop⟩
    | @cons s e t es f st rest =>
      have select : ∃ e v, step s e v ∧ ((view r e).isSome = true → Only step (view r) s) := by
        by_cases other : ∃ d u, step s d u ∧ view r d = none
        · obtain ⟨d,u,take,unseen⟩ := other
          exact ⟨d,u,take,by simp [unseen]⟩
        · refine ⟨e,t,st,fun _ d u take => ?_⟩
          cases eq : view r d with
          | none => exact (other ⟨d,u,take,eq⟩).elim
          | some => rfl
      obtain ⟨d,u,chosen,wait⟩ := select
      obtain ⟨remains, finish, len, _⟩ := complete_prefix law (.cons chosen .nil) (.cons st rest) stop
      have less : remains.length < k := by simp at len size; omega
      obtain ⟨z, late⟩ := ih _ less finish rfl
      exact ⟨d :: z, .cons chosen wait late⟩

private theorem at_count (late : Deferred step see s h f) (k) (bound : k ≤ count see h) :
    ∃ z v, z.IsPrefix h ∧ Path step s z v ∧ count see z = k ∧ Only step see v := by
  induction late generalizing k with
  | nil stop =>
    have zero : k = 0 := Nat.eq_zero_of_le_zero bound
    exact ⟨[], _, ⟨[], rfl⟩, .nil, zero.symm, fun e t st => (stop e t st).elim⟩
  | @cons s e t es f st wait _ ih =>
    by_cases seen : (see e).isSome = true
    · cases k with
      | zero => exact ⟨[], s, ⟨_,rfl⟩, .nil, rfl, wait seen⟩
      | succ j =>
        have b : j ≤ count see es := by rw [count_cons] at bound; simp [cost, seen] at bound; omega
        obtain ⟨z,v,pre,run,len,only⟩ := ih j b
        exact ⟨e :: z, v, List.cons_prefix_cons.mpr ⟨rfl,pre⟩, .cons st run,
          by rw [count_cons, len]; simp [cost, seen, Nat.add_comm], only⟩
    · have b : k ≤ count see es := by simpa [count_cons, cost, seen] using bound
      obtain ⟨z,v,pre,run,len,only⟩ := ih k b
      exact ⟨e :: z, v, List.cons_prefix_cons.mpr ⟨rfl,pre⟩, .cons st run,
        by simp [count_cons, cost, seen, len], only⟩

/-- From any reachable state some prefix of this single schedule can be
    reached without taking another observed step. -/
theorem covers (law : Commutes step view) (r : Role) (late : Deferred step (view r) s h f)
    (run : Path step s w u) :
    ∃ z v tail, z.IsPrefix h ∧ Path step s z v ∧ Path step u tail v ∧ count (view r) tail = 0 := by
  obtain ⟨more, _, _, proj⟩ := complete_prefix law run late.path late.stopped
  have bound : count (view r) w ≤ count (view r) h := by
    have eq := congrArg List.length (proj r)
    simp only [List.filterMap_append, List.length_append] at eq
    unfold count
    omega
  obtain ⟨z,v,pre,ref,eq,only⟩ := at_count late _ bound
  obtain ⟨tail, ends, none⟩ := catchUp law r run ref eq.symm only
  exact ⟨z,v,tail,pre,ref,ends,none⟩

end Observer
end Koto.Concurrent
