import Proof.RoleSeparation

/-! A physical owner remembers all accepted admissions. Even when
    every request has settled, each independently eligible identity
    contributes a bit of distinguishable local history. -/
namespace Koto.Role.Recursive
open Koto.Role.Execution (initial)
open BranchExecution (Event)
open Observation (Cut Admits Realizable)

def Eligible (s : Spec) (loans : Lifetime.Loans) (q : Lifetime.Key) :=
  ∀ r ∈ loans q, r ∈ s.owned

variable {s : Spec}
  {loans : Lifetime.Loans} {q t : Lifetime.Key} {ks : List Key}

private theorem observe_issued {a b : Installed.Host}
    (step : Installed.observe loans a e = some b) :
    q ∈ b.ledger.issued ↔ q ∈ a.ledger.issued ∨ e = .host (.admit q) := by
  cases e with
  | host ev =>
    simp only [Installed.observe] at step
    split at step
    · obtain ⟨l,run,rfl⟩ := Option.map_eq_some_iff.mp step
      cases Lifetime.advance_iff.mp run <;> simp [Lifetime.State.complete,eq_comm,or_comm]
    · contradiction
  | poll action reply =>
    simp only [Installed.observe] at step
    split at step
    · obtain ⟨l,run,rfl⟩ := Option.map_eq_some_iff.mp step
      have retire := Koto.Execution.retire_iff.mp run
      cases action <;> simp only [Koto.Execution.Flow] at retire
      all_goals cases retire <;> simp
    · cases step; simp

/-- The full issued set at every cut, including moves, silent steps,
    refusals, cancellations and final completions. -/
theorem issued_iff (cut : Cut (machine s ks loans) (entry s ks) xs m) :
    q ∈ m.host.ledger.issued ↔ Notice.event (.host (.admit q)) ∈ xs := by
  induction cut with
  | start => simp [entry,initial]
  | silent _ step ih =>
    obtain ⟨l,h,move⟩ := step
    cases move <;> first | exact ih | contradiction
  | @event _ _ ev _ _ step ih =>
    rw [List.mem_append,List.mem_singleton]
    cases ev with
    | change => cases (show _ = _ from step); simpa using ih
    | event e =>
      change Kernel.Move _ _ _ _ (.io e) _ at step
      cases step with
      | host run | poll _ run =>
        rw [← ih]
        simpa only [Notice.event.injEq,eq_comm] using (observe_issued (q := q) run)

private theorem visible (cut : Cut (fixed s ks loans) (entry s ks) xs m) :
    Cut (machine s ks loans) (entry s ks) (xs.map Notice.event) m := by
  induction cut with
  | start => exact .start
  | silent _ step ih => exact ih.silent step
  | event _ step ih => rw [List.map_append]; exact ih.event step

/-- No accepted prefix permits another admission of the same key. -/
theorem no_replay (seen : Notice.event (.host (.admit q)) ∈ xs) :
    ¬ Admits (machine s ks loans) (entry s ks) (xs ++ [.event (.host (.admit q))]) := by
  rintro ⟨_,cut⟩
  obtain ⟨m,_,pre,act⟩ := cut.last
  have used := (issued_iff pre).mpr seen
  change Kernel.Move _ _ _ _ (.io _) _ at act
  cases act with
  | host run =>
    simp only at used
    simp [Installed.observe,Lifetime.advance,used] at run

/-- When the resources are available, the owner can decide admission
    from the issued set alone, even in the middle of a reduction. -/
theorem admission_iff (cut : Cut (machine s ks loans) (entry s ks) xs m)
    (available : ∀ r ∈ loans q, r ∈ m.host.held ∧ r ∉ m.host.ledger.retired) :
    Admits (machine s ks loans) (entry s ks) (xs ++ [.event (.host (.admit q))]) ↔
      Notice.event (.host (.admit q)) ∉ xs := by
  refine ⟨fun yes used => no_replay used yes,?_⟩
  intro absent
  have fresh : q ∉ m.host.ledger.issued := fun h => absent ((issued_iff cut).mp h)
  have held : ∀ r ∈ loans q, r ∈ m.host.held := fun _ hr => (available _ hr).1
  have active : ∀ r ∈ loans q, r ∉ m.host.ledger.retired := fun _ hr => (available _ hr).2
  have step : Installed.observe loans m.host (.host (.admit q)) =
      some ⟨m.host.held,{m.host.ledger with
        issued := q :: m.host.ledger.issued
        live := q :: m.host.ledger.live}⟩ := by
    simp [Installed.observe,Koto.Execution.HostAllowed,Lifetime.advance,fresh]
    exact ⟨held,active⟩
  exact ⟨_,cut.event (Kernel.Move.host step)⟩

/-- A list of pairwise distinct keys, issued and settled one at a time.
    The newest key comes first in the list, as in the lifetime ledger. -/
def cleared : List Lifetime.Key → List Event
  | [] => []
  | k :: rest => cleared rest ++ [.host (.admit k),.host (.cqe k false)]

private theorem admit (can : Eligible s loans q) (fresh : q ∉ qs) :
    Installed.observe loans ⟨s.owned,{issued := qs}⟩ (.host (.admit q)) =
      some ⟨s.owned,{issued := q :: qs,live := [q]}⟩ := by
  simp [Installed.observe,Koto.Execution.HostAllowed,Lifetime.advance,fresh]
  exact can

theorem completed (available : ∀ k ∈ qs, Eligible s loans k) (unique : qs.Nodup)
    (ks : List Key) :
    Cut (fixed s ks loans) (entry s ks) (cleared qs)
      {entry s ks with host := ⟨s.owned,{issued := qs}⟩} := by
  induction qs with
  | nil => exact .start
  | cons k rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have pre := ih (fun x h => available x (.tail k h)) tail
    have first := admit (available k (.head _)) fresh
    have last : Installed.observe loans ⟨s.owned,{issued := k :: rest,live := [k]}⟩
        (.host (.cqe k false)) = some ⟨s.owned,{issued := k :: rest}⟩ := by
      simp [Installed.observe,Koto.Execution.HostAllowed,Lifetime.advance,Lifetime.State.complete]
    rw [cleared,← List.singleton_append,← List.append_assoc]
    exact .event (.event pre (Kernel.Move.host first)) (Kernel.Move.host last)

theorem fresh_iff (available : ∀ k ∈ qs, Eligible s loans k) (unique : qs.Nodup)
    (can : Eligible s loans q) :
    Admits (fixed s ks loans) (entry s ks) (cleared qs ++ [.host (.admit q)]) ↔ q ∉ qs := by
  constructor
  · rintro ⟨_,path⟩ seen
    have used := (issued_iff (q := q) (visible (completed available unique ks))).mp seen
    have full := visible path
    rw [List.map_append] at full
    exact no_replay used ⟨_, full⟩
  · intro unused
    exact ⟨_,.event (completed available unique ks) (Kernel.Move.host (admit can unused))⟩

/-- Hiding the difference between any two eligible admission keys
    destroys realizability for every choice of local state spaces. -/
theorem identity_visible {I : Type} {A Y : I → Type} {view : Observation.Views Event A}
    (impl : Observation.Distributed (fixed s ks loans) (entry s ks) view Y delay)
    (can : Eligible s loans q) (other : Eligible s loans t)
    (equal : ∀ i, view i (.host (.admit q)) = view i (.host (.admit t))) : q = t := by
  obtain ⟨_,_,plan⟩ := Observation.distributed_iff.mp impl
  have one : ∀ k ∈ [t], Eligible s loans k := by simpa using other
  apply Classical.byContradiction
  intro ne
  have yes := (fresh_iff (ks := ks) one (by simp) can).mpr (by simp [ne])
  have bad := plan.relabel ⟨_,completed one (by simp) ks⟩ equal yes
  exact (fresh_iff one (by simp) other).mp bad (.head _)

/-- With no further polls, two settlement histories with different
    issued sets can already be distinguished by a single admission. -/
theorem distinguish (can : Eligible s loans q) (other : Eligible s loans t)
    (eq : Observation.future (fixed s ks loans) (entry s ks) (cleared [q]) =
      Observation.future (fixed s ks loans) (entry s ks) (cleared [t])) : q = t := by
  apply Classical.byContradiction
  intro ne
  have yes : Observation.future (fixed s ks loans) (entry s ks) (cleared [t])
      [.host (.admit q)] :=
    (fresh_iff (qs := [t]) (by simpa using other) (by simp) can).mpr (by simp [ne])
  rw [← eq] at yes
  exact (fresh_iff (qs := [q]) (by simpa using can) (by simp) can).mp yes (.head _)

private theorem bound {n m : Nat} {f : Fin n → Fin m} (inj : Function.Injective f) :
    n ≤ m := by
  have nd : ((List.finRange n).map f).Nodup :=
    List.Pairwise.map f (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange n)
  have le := nd.length_le_of_subset (l₂ := List.finRange m) (fun v _ => List.mem_finRange v)
  simpa using le

theorem no_finite_worker (request : Nat → Lifetime.Key) (unique : Function.Injective request)
    (available : ∀ i, Eligible s loans (request i)) (states delay : Nat) :
    ¬ Realizable (fixed s ks loans) (entry s ks) (Fin states) delay := by
  intro worker
  obtain ⟨decode,cover⟩ := (Observation.realizable_iff.mp worker).2
  have each (i : Fin (states+1)) := cover (completed (qs := [request i])
    (by simpa using available i) (by simp) ks)
  have inj : Function.Injective (fun i => (each i).choose) := by
    intro i j same
    exact Fin.ext (unique (distinguish (available i) (available j)
      ((each i).choose_spec.symm.trans ((congrArg decode same).trans (each j).choose_spec))))
  exact Nat.not_succ_le_self _ (bound inj)

variable {n : Nat} {Y : Site → Type} {delay : Nat}

private def selected (request : Fin n → Lifetime.Key) (d : Fin (2^n)) :=
  ((List.finRange n).filter (fun i : Fin n => d.val.testBit i.val)).map request

private theorem selected_iff (unique : Function.Injective request)
    (i : Fin n) (d : Fin (2^n)) :
    request i ∈ selected request d ↔ d.val.testBit i = true := by
  simp [selected,List.mem_map,unique.eq_iff]

/-- The state cost falls on the I/O owner even if control has arbitrary
    storage. Encode a bit vector by admitting and settling exactly its set
    bits. Probing an identity reads out the corresponding bit by refusal. -/
theorem owner_states (request : Fin n → Lifetime.Key) (unique : Function.Injective request)
    (available : ∀ i, Eligible s loans (request i))
    (impl : Observation.Distributed (fixed s ks loans) (entry s ks) projection Y delay) :
    ∃ f : Fin (2^n) → Y .owner, Function.Injective f := by
  obtain ⟨_,name,plan⟩ := Observation.distributed_iff.mp impl
  have can (d : Fin (2^n)) : ∀ q ∈ selected request d, Eligible s loans q := by
    intro q h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact available i
  have once (d : Fin (2^n)) : (selected request d).Nodup :=
    List.Pairwise.map request (fun _ _ (ne : _ ≠ _) eq => ne (unique eq))
      ((List.nodup_finRange n).filter _)
  let encode := fun d => cleared (selected request d)
  have seen (d) : Admits (fixed s ks loans) (entry s ks) (encode d) :=
    ⟨_,completed (can d) (once d) ks⟩
  refine ⟨_,plan.memory (j := .owner) seen ?_⟩
  intro d f same
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < n
  · let p : Fin n := ⟨i,lt⟩
    have agree := same (.host (.admit (request p))) (by intro j diff; cases j <;> first | rfl | contradiction)
    unfold encode at agree
    rw [fresh_iff (can d) (once d) (available p),fresh_iff (can f) (once f) (available p),
      selected_iff unique,selected_iff unique] at agree
    change (¬d.val.testBit i = true) ↔ (¬f.val.testBit i = true) at agree
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => Classical.byContradiction fun ne => agree.mpr ne h,
      fun h => Classical.byContradiction fun ne => agree.mp ne h⟩
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt lt)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le d.isLt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f.isLt le)]

theorem owner_bound (request : Fin n → Lifetime.Key) (unique : Function.Injective request)
    (available : ∀ i, Eligible s loans (request i))
    (impl : Observation.Distributed (fixed s ks loans) (entry s ks) projection Y delay)
    (store : Y .owner → Fin states) (lossless : Function.Injective store) :
    2^n ≤ states := by
  obtain ⟨_,inj⟩ := owner_states request unique available impl
  exact bound (lossless.comp inj)

end Koto.Role.Recursive
