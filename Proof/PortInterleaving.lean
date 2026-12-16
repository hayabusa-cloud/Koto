import Proof.PortHandoff

/-! Tests at one snapshot suffice for every interleaving of polls, worker
    changes and host operations that keeps the protected requests live. -/
namespace Koto.Port.Cut.Handoff

def allowed (keep : List Lifetime.Key) : Event → Prop
  | .host (.cqe q false) => q ∉ keep
  | _ => True

def within (b : Cursor) (log : List Event) := ∀ e ∈ log, allowed b.ledger.live e

def Robust (s : CutData X) (report : X → R) (l : Lifetime.Loans) (b : Cursor)
    (done : List Lifetime.Key) : Prop :=
  ∀ x y, report x = report y → ∀ log, within (afterCompletions b done) log →
    (run l (rebind (localAt s x) b) log).map (offer ∘ erase) =
    (run l (rebind (localAt s y) b) log).map (offer ∘ erase)

-- The fixed ledger keeps only keys that cannot finish during this test.
private def retains (b a : Cursor) := b.ledger.live ⊆ a.ledger.live

private theorem keep_poll {l a d v} (ok : poll l a true v = some d)
    {b} (safe : retains b a) :
    poll l (rebind a b) true v = some (rebind d b) ∧ retains b d := by
  have free (r) (h : Lifetime.Clear l a.ledger r) : Lifetime.Clear l b.ledger r :=
    fun q m => h q (safe m)
  cases op : a.rest with
  | nil => simp [poll,op] at ok
  | cons k tail =>
    cases k <;> cases v <;>
      simp [rebind, poll, op, calls, guard, failure, relinquish, Lifetime.advance,
        Lifetime.Clear] at ok ⊢ <;> grind [retains]

private theorem swap_poll {l a d v} (ok : poll l a true v = some d)
    {b xs z} (alt : poll l {rebind a b with data := xs} true v = some z) :
    poll l {a with data := xs} true v = some {d with data := z.data} ∧
      z = {rebind d b with data := z.data} := by
  cases op : a.rest with
  | nil => simp [poll,op] at ok
  | cons k tail =>
    cases k <;> cases v <;>
      simp [rebind, poll, op, calls, guard, failure, relinquish, Lifetime.advance] at ok alt ⊢ <;>
      grind

private theorem skip {l a e d} (ok : advance l a e = some d) (silent : success e = none)
    {b} (safe : retains b a) (okEvent : allowed b.ledger.live e) :
    rebind a b = rebind d b ∧ retains b d ∧
      ∀ xs, advance l {a with data := xs} e = some {d with data := xs} := by
  cases e with
  | move =>
    simp [advance] at ok ⊢
    grind [rebind, retains]
  | poll w commit v =>
    cases commit
    · cases op : a.rest <;>
        simp [advance,poll,op,guard,failure] at ok ⊢ <;> grind [rebind, retains]
    · contradiction
  | host e =>
    cases e <;>
      simp [allowed, advance, Lifetime.advance, failure, guard, Option.bind_eq_some_iff] at okEvent ok ⊢
    case admit key =>
      obtain ⟨held,_,⟨fresh,rfl⟩,rfl⟩ := ok
      exact ⟨rfl,fun _ mem => List.mem_cons_of_mem key (safe mem),
        ⟨held,_,⟨fresh,rfl⟩,rfl,rfl,rfl,rfl⟩⟩
    all_goals grind [rebind, retains, Lifetime.State.complete, allowed]

private theorem flatten {l a log d} (ok : run l a log = some d)
    {b} (safe : retains b a) (bound : within b log) :
    play l (rebind a b) (log.filterMap success) = some (rebind d b) ∧
    ∀ xs z, play l {rebind a b with data := xs} (log.filterMap success) = some z →
      run l {a with data := xs} log = some {d with data := z.data} ∧ z.rest = d.rest := by
  induction log generalizing a with
  | nil =>
    simp [run] at ok
    subst d
    simp [run, play, rebind]
  | cons e log ih =>
    simp only [run,Option.bind_eq_some_iff] at ok
    obtain ⟨u,one,more⟩ := ok
    have tail : within b log := fun t mem => bound t (List.mem_cons_of_mem _ mem)
    cases event : success e with
    | none =>
      obtain ⟨same,next,swap⟩ := skip one event safe (bound e (by simp))
      obtain ⟨base,alt⟩ := ih more next tail
      simp only [List.filterMap_cons, event, same, run, swap, Option.bind_some]
      exact ⟨base,alt⟩
    | some v =>
      obtain ⟨w,rfl⟩ : ∃ w, e = .poll w true v := by
        cases e <;> simp [success] at event ⊢
        grind [success]
      simp [advance] at one
      obtain ⟨first,next⟩ := keep_poll one.2 safe
      obtain ⟨base,alt⟩ := ih more next tail
      constructor
      · simpa [play, success, run, advance, first,
          show (rebind a b).worker = b.worker from rfl,
          show (rebind u b).worker = b.worker from rfl] using base
      · intro xs z ran
        simp [play, success, run, advance, Option.bind_eq_some_iff] at ran
        obtain ⟨y,head,rest⟩ := ran
        obtain ⟨swapped,eq⟩ := swap_poll one.2 head
        simp only [run, advance, one.1, ite_true, swapped, Option.bind_some]
        apply alt y.data
        rw [← eq]
        simpa [play, show y.worker = (rebind a b).worker by rw [eq]; rfl] using rest

private theorem simulate {s : CutData X} {report : X → R} {l b done}
    (enough : Sufficient s report l (afterCompletions b done))
    {x y} (same : report x = report y) {log} (bound : within (afterCompletions b done) log)
    {d} (ran : run l (rebind (localAt s x) b) log = some d) :
    (run l (rebind (localAt s y) b) log).map (offer ∘ erase) = some (offer (erase d)) := by
  let last := afterCompletions b done
  have keep : retains last (rebind (localAt s x) b) := fun _ m => (List.mem_filter.mp m).1
  obtain ⟨ok,swap⟩ := flatten ran keep bound
  have sameView := enough y x same.symm (log.filterMap success)
  change play l (rebind (localAt s x) last) _ = _ at ok
  simp only [answer, show afterCompletions b done = last from rfl, ok, Option.map_some,
    Option.map_eq_some_iff] at sameView
  obtain ⟨z,other,out⟩ := sameView
  obtain ⟨replay,rest⟩ := swap (s.history y) z other
  change run l (rebind (localAt s y) b) log = _ at replay
  rw [replay, Option.map_some]
  simpa [erase, rebind, rest] using out

theorem robust_of_sufficient {s : CutData X} {report : X → R} {l b done}
    (enough : Sufficient s report l (afterCompletions b done)) :
    Robust s report l b done := by
  intro x y same log bound
  cases h : run l (rebind (localAt s x) b) log with
  | some d => exact (simulate enough same bound h).symm
  | none =>
    cases k : run l (rebind (localAt s y) b) log with
    | none => rfl
    | some d =>
      have bad := simulate enough same.symm bound k
      rw [h] at bad
      contradiction

-- A request can finish only once. Ignore absent and repeated identities
-- when constructing the common history that realizes the upper bound.
private theorem settle (l : Lifetime.Loans) (done : List Lifetime.Key) (b : Cursor) :
    ∃ log, within (afterCompletions b done) log ∧
      ∀ a, run l (rebind a b) log = some (rebind a (afterCompletions b done)) := by
  induction done generalizing b with
  | nil =>
    refine ⟨[], by simp [within], ?_⟩
    have empty : afterCompletions b [] = b := by
      simp only [afterCompletions]
      have h : b.ledger.live.filter (fun q => decide (q ∉ ([] : List Lifetime.Key))) =
          b.ledger.live := List.filter_eq_self.mpr (by simp)
      rw [h]
    rw [empty]
    exact fun _ => rfl
  | cons q qs ih =>
    by_cases pending : q ∈ b.ledger.live
    · let next := {b with ledger := b.ledger.complete q false}
      obtain ⟨log,ok,yes⟩ := ih next
      have eq : afterCompletions next qs = afterCompletions b (q::qs) := by
        simp only [next, afterCompletions, Lifetime.State.complete, Bool.false_eq_true,
          ↓reduceIte, List.filter_filter]
        congr 2
        apply List.filter_congr
        intro k _
        by_cases h : k = q <;> simp [h]
      refine ⟨.host (.cqe q false) :: log,?_,?_⟩
      · intro e h
        rcases List.mem_cons.mp h with rfl | mem
        · simp [allowed, afterCompletions]
        · rw [← eq]
          exact ok e mem
      · intro a
        rw [← eq, ← yes a]
        simp [run, advance, Lifetime.advance, pending, next, rebind, Lifetime.State.complete]
    · obtain ⟨log,ok,yes⟩ := ih b
      have eq : afterCompletions b (q::qs) = afterCompletions b qs := by
        simp only [afterCompletions]
        congr 2
        apply List.filter_congr
        intro k mem
        have ne : k ≠ q := fun h => pending (h ▸ mem)
        simp [ne]
      rw [eq]
      exact ⟨log,ok,yes⟩

/-- The owner may report the permitted final completions at any time.
    One snapshot captures all finite histories, including repeated moves,
    failed attempts, admissions, cancellations, results and nonfinal completions. -/
theorem robust_iff (s : CutData X) (report : X → R) (l b done) :
    Robust s report l b done ↔ Sufficient s report l (afterCompletions b done) := by
  refine ⟨?_, robust_of_sufficient⟩
  intro safe x y same vs
  obtain ⟨log,ok,yes⟩ := settle l done b
  let polls := vs.map fun v => Event.poll b.worker true v
  have bound : within (afterCompletions b done) (log ++ polls) := by
    intro e mem
    rcases List.mem_append.mp mem with left | right
    · exact ok e left
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp right
      trivial
  have h := safe x y same _ bound
  rw [append, append, yes, yes] at h
  exact h

theorem unsafe_iff [DecidableEq R] (s : CutData X) (report : X → R)
    {xs : List X} (all : ∀ x, x ∈ xs) (l b done) :
    ¬ Robust s report l b done ↔
      ∃ keys, exposes s report xs l b = some keys ∧ keys ⊆ done := by
  rw [robust_iff, exposes_iff s report all]

end Koto.Port.Cut.Handoff
