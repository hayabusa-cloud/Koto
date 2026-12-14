import Proof.PortNext

/-! The greatest prefix executable without changing the reported physical loans.
A delivery is available in a round only if its producer has already committed. -/
namespace Koto.Port.Cut
open Lifetime.Causal

/-- Count successful calls at one worker until the first local refusal.
The peer order will impose an additional bound. -/
def window (l : Lifetime.Loans) (worker : Nat) (c : Cursor) : List Entry → Nat × List Lifetime.Key
  | [] => (0, [])
  | e :: es =>
    match advance l c (.poll worker true e.2) with
    | none => (0, borrowers l c)
    | some d =>
      let more := window l worker d es
      (more.1 + 1, more.2)

/-- A local bound is exact with the reported requests held fixed. -/
theorem window_iff (l : Lifetime.Loans) (worker : Nat) (c : Cursor) (es : List Entry) (n : Nat) :
    n ≤ (window l worker c es).1 ↔ n ≤ es.length ∧
      (run l c ((es.take n).map fun e => .poll worker true e.2)).isSome := by
  induction es generalizing c n with
  | nil => simp [window,run]
  | cons e es ih =>
    cases n with
    | zero => simp [run]
    | succ n =>
      cases h : advance l c (.poll worker true e.2) with
      | none => simp [window,h,run]
      | some d => simpa [window,h,run] using ih d n

def windows (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat)) (rows : List Row) :=
  rows.zipIdx.map fun (r,i) =>
    let s := r.service
    let x := r.entries.length
    let w := window s.loans s.final.worker s.final ((expected bs vs ts i).drop x)
    (x + w.1, w.2)

def limitsFor (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat)) (rows : List Row) :=
  (windows bs vs ts rows).map Prod.fst

/-- The reported absolute limit counts exactly the calls this worker can
    append, with the original ledger and prescribed ranks. -/
theorem limit_iff {rows : List Row} {r i} (atRow : rows[i]? = some r)
    (bs vs ts) (n : Nat) :
    let s := r.service
    let es := (expected bs vs ts i).drop r.entries.length
    r.entries.length + n ≤ counts (limitsFor bs vs ts rows) i ↔
      n ≤ es.length ∧ (run s.loans s.final ((es.take n).map fun e =>
        .poll s.final.worker true e.2)).isSome := by
  have pair : rows.zipIdx[i]? = some (r,i) := by simp [atRow]
  simp only [limitsFor,windows,counts,List.getElem?_map,pair,Option.map_some,Option.getD_some,
    Nat.add_le_add_iff_left,window_iff]

def ready (g : Graph) (limits : List Nat) (x : Counts Nat) : List Nat :=
  (List.range limits.length).filter fun i =>
    decide (x i < counts limits i) && (missing g x i).isEmpty

theorem mem_ready (g : Graph) (limits : List Nat) (x : Counts Nat) (i : Nat) :
    i ∈ ready g limits x ↔ x i < counts limits i ∧ Enabled g.edges x i := by
  simp only [ready, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, missing_iff]
  refine and_iff_right_of_imp ?_
  intro h
  apply Nat.lt_of_not_ge
  intro large
  have outside := List.getElem?_eq_none (l := limits) large
  simp [counts, outside] at h

def together (x : Counts Nat) (batch : List Nat) : Counts Nat :=
  fun i => if i ∈ batch then x i + 1 else x i

/-- A competing schedule can pick any subset, including no calls. -/
def Round (g : Graph) (limits : List Nat) (x y : Counts Nat) : Prop :=
  ∀ i, y i = x i ∨ y i = x i + 1 ∧ x i < counts limits i ∧ Enabled g.edges x i

inductive Rounds (g : Graph) (limits : List Nat) : Nat → Counts Nat → Counts Nat → Prop where
  | nil {x} : Rounds g limits 0 x x
  | cons {x y z n} : Round g limits x y → Rounds g limits n y z → Rounds g limits (n+1) x z

private theorem persists {g : Graph} {x y : Counts Nat} {i : Nat} (le : Below x y)
    (eq : x i = y i) (ok : Enabled g.edges x i) : Enabled g.edges y i := by
  intro d mem role idx
  exact Nat.lt_of_lt_of_le (ok d mem role (idx.trans eq.symm)) (le _)

theorem parallel {g : Graph} {limits : List Nat} {x : Counts Nat} {batch : List Nat}
    (ok : batch ⊆ ready g limits x) : Round g limits x (together x batch) := by
  intro i
  by_cases h : i ∈ batch
  · exact .inr ⟨by simp [together,h], (mem_ready ..).mp (ok h)⟩
  · exact .inl (by simp [together,h])

inductive Ordered (g : Graph) (limits : List Nat) :
    Counts Nat → List Nat → Counts Nat → Prop where
  | nil {x} : Ordered g limits x [] x
  | cons {x y i is} : i ∈ ready g limits x → Ordered g limits (nextCount x i) is y →
      Ordered g limits x (i :: is) y

theorem Ordered.path {g limits x is y} (h : Ordered g limits x is y) :
    Schedulable g.edges x y := by
  induction h with
  | nil => exact .done
  | cons h _ ih => exact .step _ ((mem_ready ..).mp h).2 ih

/-- Any ordering of a subset of the ready roles has the same final counts. -/
theorem serialize {g : Graph} {limits : List Nat} {x : Counts Nat} {order : List Nat}
    (once : order.Nodup) (ok : order ⊆ ready g limits x) :
    Ordered g limits x order (together x order) := by
  induction order generalizing x with
  | nil => rw [show together x [] = x by funext j; simp [together]]; exact .nil
  | cons i rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp once
    obtain ⟨first, more⟩ := List.cons_subset.mp ok
    have step : together x (i :: rest) = together (nextCount x i) rest := by
      funext j
      by_cases eq : j = i
      · simp [together,eq,nextCount,fresh]
      · simp [together,eq,nextCount]
    rw [step]
    refine .cons first (ih tail ?_)
    intro j mem
    have ne : j ≠ i := fun eq => fresh (eq ▸ mem)
    have eq : x j = nextCount x i j := by simp [nextCount,ne]
    obtain ⟨bound, pre⟩ := (mem_ready ..).mp (more mem)
    exact (mem_ready ..).mpr ⟨by rw [← eq]; exact bound, persists
      (fun k => by simp [nextCount]; split <;> omega) eq pre⟩

theorem Rounds.bounds {g limits n x y} (run : Rounds g limits n x y)
    (start : Below x (counts limits)) : Below x y ∧ Below y (counts limits) := by
  induction run with
  | nil => exact ⟨fun _ => Nat.le_refl _, start⟩
  | @cons x z y n step _ ih =>
    have next (i) : x i ≤ z i ∧ z i ≤ counts limits i := by
      have := start i
      rcases step i with h | ⟨h,space,_⟩ <;> omega
    obtain ⟨after,stop⟩ := ih fun i => (next i).2
    exact ⟨fun i => Nat.le_trans (next i).1 (after i), stop⟩

private theorem initial_bounds (bs vs ts rows) :
    Below (counts (positions rows)) (counts (limitsFor bs vs ts rows)) := by
  intro i
  cases h : rows[i]? with
  | none => simp [counts,positions,h]
  | some r =>
    have bound := (limit_iff h bs vs ts 0).mpr (by simp [run])
    simpa [counts,positions,h] using bound

private theorem commit_cost (l : Lifetime.Loans) (w : Nat) (es : List Entry)
    {c d : Cursor} (ran : run l c (es.map fun e => .poll w true e.2) = some d) :
    remaining (erase c) = remaining (erase d) + es.length := by
  induction es generalizing c with
  | nil => cases ran; rfl
  | cons e es ih =>
    simp only [List.map_cons,run,Option.bind_eq_some_iff] at ran
    obtain ⟨u,ok,tail⟩ := ran
    have cost := erase_step ok
    simp only [attempts,List.filterMap_cons,List.filterMap_nil,execute,Option.bind_eq_some_iff]
      at cost
    obtain ⟨v,one,last⟩ := cost
    cases last
    rw [invoke_cost one, ih tail]
    simp [Nat.add_assoc]

/-- Project every competitor, including the checked schedule, into a
    continuation of the recorded host and its erased direct implementation. -/
theorem local_execution {bs vs ts rows n y}
    (path : Rounds (graph bs) (limitsFor bs vs ts rows) n (counts (positions rows)) y)
    {i r} (atRow : rows[i]? = some r) :
    let s := r.service
    let k := y i - r.entries.length
    let es := ((expected bs vs ts i).drop r.entries.length).take k
    let next := es.map fun e => Event.poll s.final.worker true e.2
    ∃ d, run s.loans s.initial (s.log ++ next) = some d ∧
      execute (erase s.final) (attempts next) = some (erase d) ∧
      remaining (erase d) + k = s.residual.length := by
  have ⟨lo,hi⟩ := path.bounds (initial_bounds bs vs ts rows)
  have start : r.entries.length ≤ y i := by simpa [counts,positions,atRow] using lo i
  have ok := (limit_iff atRow bs vs ts (y i - r.entries.length)).mp
    (by rw [Nat.add_sub_of_le start]; exact hi i)
  obtain ⟨d,ran⟩ := Option.isSome_iff_exists.mp ok.2
  have size := commit_cost _ _ _ ran
  rw [List.length_take, Nat.min_eq_left ok.1] at size
  have consumed := consumption (direct r.service.observed) r.service.paid r.service.aligned
  refine ⟨d,?_,direct ran,size.symm.trans consumed⟩
  rw [Port.append,r.service.observed]
  exact ran

private theorem lead {g limits x y z} (xy : Below x y) (r : Round g limits x z) :
    Below z (together y (ready g limits y)) := by
  intro i
  have hi := xy i
  have stays : y i ≤ together y (ready g limits y) i := by
    unfold together
    split <;> omega
  rcases r i with idle | ⟨inc,space,can⟩
  · omega
  by_cases same : x i = y i
  · have eligible := (mem_ready g limits y i).mpr ⟨same ▸ space, persists xy same can⟩
    simp [together,eligible,inc,same]
  · omega

def finish (x : Counts Nat) (bs : List (List Nat)) : Counts Nat := bs.foldl together x

/-- Check a supplied schedule, including its stopping point. Empty padding
    would make the reported number of rounds ambiguous. -/
def checkRounds (g : Graph) (limits : List Nat) (x : Counts Nat) : List (List Nat) → Bool
  | [] => (ready g limits x).isEmpty
  | a :: bs => !a.isEmpty && a == ready g limits x && checkRounds g limits (together x a) bs

theorem dominates {g limits y bs} (h : checkRounds g limits y bs)
    {n x z} (le : Below x y) (other : Rounds g limits n x z) :
    Below z (finish y (bs.take n)) := by
  induction other generalizing y bs with
  | nil => simpa [finish] using le
  | @cons x u z n r _ ih =>
    have next := lead le r
    cases bs with
    | nil =>
      have stuck : ready g limits y = [] := List.isEmpty_iff.mp h
      rw [stuck, show together y [] = y by funext i; simp [together]] at next
      simpa using ih h next
    | cons a bs =>
      simp only [checkRounds,Bool.and_eq_true,beq_iff_eq] at h
      rw [← h.1.2] at next
      simpa [finish] using ih h.2 next

private theorem completed {g limits x bs} (h : checkRounds g limits x bs) :
    Rounds g limits bs.length x (finish x bs) ∧ Schedulable g.edges x (finish x bs) ∧
      ∀ n, Below (finish x (bs.take n)) (finish x bs) ∧
        (Below (finish x bs) (finish x (bs.take n)) → bs.length ≤ n) := by
  induction bs generalizing x with
  | nil => exact ⟨.nil, .done, fun n => by simp [finish,Below]⟩
  | cons a bs ih =>
    simp only [checkRounds,Bool.and_eq_true,beq_iff_eq] at h
    have eq := h.1.2
    have subset : a ⊆ ready g limits x := eq ▸ List.Subset.refl _
    have once : a.Nodup := by rw [eq]; exact List.nodup_range.filter _
    obtain ⟨tail,path,bound⟩ := ih h.2
    have chain {p q r : Counts Nat} (s : Schedulable g.edges p q)
        (t : Schedulable g.edges q r) : Schedulable g.edges p r := by
      induction s with
      | done => exact t
      | step i e _ ih => exact .step i e (ih t)
    refine ⟨.cons (parallel subset) tail, chain (serialize once subset).path path, ?_⟩
    intro n
    cases n with
    | succ n => simpa [finish] using bound n
    | zero =>
      have lower : Below (together x a) (finish x (a :: bs)) := by
        simpa [finish] using (bound 0).1
      constructor
      · intro i
        change x i ≤ _
        exact Nat.le_trans (by unfold together; split <;> omega) (lower i)
      · intro upper
        have nonempty : a ≠ [] := by intro e; simp [e] at h
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ nonempty
        have bad : together x a i ≤ x i := Nat.le_trans (lower i) (upper i)
        simp [together,hi] at bad
        omega

/-- The checked batches reach the greatest attainable cut in the fewest
    rounds. Every finite prefix also dominates its competitors pointwise. -/
theorem optimal {g limits x bs} (h : checkRounds g limits x bs) :
    Rounds g limits bs.length x (finish x bs) ∧ Schedulable g.edges x (finish x bs) ∧
    ∀ n z, Rounds g limits n x z →
      Below z (finish x (bs.take n)) ∧ Below z (finish x bs) ∧
      (z = finish x bs → bs.length ≤ n) := by
  obtain ⟨done,path,bound⟩ := completed h
  refine ⟨done,path,?_⟩
  intro n z other
  have le := dominates h (fun _ => Nat.le_refl _) other
  exact ⟨le, fun i => Nat.le_trans (le i) ((bound n).1 i), fun e => (bound n).2 (e ▸ le)⟩

end Koto.Port.Cut
