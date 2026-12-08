import Proof.CapturedRelease

/-! Additional borrower reports for a release decision. Decisions observe
    which subsets of captured terminals allow the source to release one
    resource after the admissions. The final section realizes the sharp
    report bound using the capture machine and the ordinary lifetime ledger. -/
namespace Koto.CapturedRelease.Admissions
open Lifetime (Key Loans State)
open Sequence (Resource)

abbrev Row := Option (List Nat)

def together (original extra : Row) : Row := do
  let a ← original
  let b ← extra
  return a ++ b

def additional (known : List Nat) (extra : Row) : Row :=
  extra.map (fun indices => indices.filter (fun i => decide (i ∉ known)))

private theorem both (a b : Row) (sent : List Nat) :
    allows (together a b) sent ↔ allows a sent ∧ allows b sent := by
  cases a <;> cases b <;> simp [together, allows, List.append_subset]

private theorem borrowers (loans : Loans) (keys : List Key) (r : Resource) (terminal : Terminal)
    (sent : List Nat) : allows (demand loans keys r terminal) sent ↔
      ∀ q ∈ keys, r ∈ loans q → ∃ i, terminal q = some i ∧ i ∈ sent := by
  induction keys with
  | nil => simp [demand, allows]
  | cons q tail ih =>
    have split : demand loans (q :: tail) r terminal =
        together (demand loans [q] r terminal) (demand loans tail r terminal) :=
      composed_demand loans [q] tail r terminal
    have one : allows (demand loans [q] r terminal) sent ↔
        (r ∈ loans q → ∃ i, terminal q = some i ∧ i ∈ sent) := by
      by_cases h : r ∈ loans q
      · cases e : terminal q <;> simp [demand, h, e, allows]
      · simp [demand, h, allows]
    rw [split, both, one, ih]
    simp

private theorem difference (base extra sent : List Nat) :
    extra ⊆ base ++ sent ↔ (extra.filter (fun i => decide (i ∉ base))) ⊆ sent := by
  constructor
  · intro all i mem
    obtain ⟨inside, outside⟩ := List.mem_filter.mp mem
    exact (List.mem_append.mp (all inside)).resolve_left (of_decide_eq_true outside)
  · intro all i mem
    by_cases old : i ∈ base
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (all (List.mem_filter.mpr ⟨mem, decide_eq_true old⟩))

theorem after_known (known sent : List Nat) (extra : Row) :
    allows (together (some known) extra) (known ++ sent) ↔ allows (additional known extra) sent := by
  cases extra with
  | none => simp [together, additional, allows]
  | some extra =>
    change allows (some (known ++ extra)) (known ++ sent) ↔
      allows (some (extra.filter (fun i => decide (i ∉ known)))) sent
    simp only [allows, Option.some.injEq, exists_eq_left']
    constructor
    · intro all
      exact (difference ..).mp (fun _ h => all (List.mem_append_right _ h))
    · intro all i mem
      rcases List.mem_append.mp mem with h | h
      · exact List.mem_append_left _ h
      · exact (difference ..).mpr all h

theorem decide_after_admission (known sent : List Nat) (extra : Row) :
    allows (together (some known) extra) sent ↔ known ⊆ sent ∧ allows (additional known extra) sent := by
  constructor
  · intro ok
    have k : known ⊆ sent := by
      cases extra with
      | none => simp [together, allows] at ok
      | some xs =>
        obtain ⟨is, shape, all⟩ := ok
        cases shape
        exact fun _ h => all (List.mem_append_left _ h)
    refine ⟨k, (after_known ..).mp ?_⟩
    obtain ⟨xs, shape, all⟩ := ok
    exact ⟨xs, shape, fun _ h => List.mem_append_right _ (all h)⟩
  · rintro ⟨k, ok⟩
    obtain ⟨xs, shape, all⟩ := (after_known ..).mpr ok
    refine ⟨xs, shape, fun _ h => ?_⟩
    exact (List.mem_append.mp (all h)).elim (fun h => k h) id

/-- Two possible collections of extra borrowers can send the same report
    precisely when their additional requirements agree on every delivery. -/
theorem same_report (known : List Nat) (a b : Row) :
    (∀ sent, allows (together (some known) a) sent ↔ allows (together (some known) b) sent) ↔
    equivalent (additional known a) (additional known b) := by
  constructor
  · intro all
    exact (all_release_queries ..).mp (fun sent =>
      (after_known known sent a).symm.trans ((all _).trans (after_known known sent b)))
  · intro eq sent
    simp only [decide_after_admission]
    exact and_congr_right (fun _ => (all_release_queries ..).mpr eq sent)

/-- The releaser may use any message format. Agreement is necessary and
    sufficient even if the additional borrowers' histories are correlated. -/
theorem decoder_iff {History Report : Type} (known : List Nat) (extra : History → Row)
    (report : History → Report) :
    (∃ decode : Report → List Nat → Prop, ∀ h sent,
      decode (report h) sent ↔ allows (together (some known) (extra h)) sent) ↔
    (∀ x y, report x = report y → equivalent (additional known (extra x)) (additional known (extra y))) := by
  constructor
  · rintro ⟨decode, ok⟩ x y eq
    apply (same_report ..).mp
    intro sent
    rw [← ok, ← ok, eq]
  · intro enough
    refine ⟨fun msg sent => ∃ x, report x = msg ∧ allows (together (some known) (extra x)) sent, ?_⟩
    intro y sent
    constructor
    · rintro ⟨x, eq, v⟩
      exact ((same_report ..).mpr (enough x y eq) sent).mp v
    · exact fun v => ⟨y, rfl, v⟩

/-- The observation is the ordinary physical loan ledger's release step. -/
theorem actual_release (loans : Loans) (s : State) (r : Resource) (terminal : Terminal)
    (sent known : List Nat) (prior extra : List Key) (cut : ∀ q, q ∈ s.live ↔ q ∈ prior ++ extra)
    (old : demand loans prior r terminal = some known) (distinct : s.live.Nodup) (fresh : r ∉ s.retired) :
    (∃ last, Lifetime.Step loans (drain s (s.live.filter (ready terminal sent))) (.release r) last) ↔
    known ⊆ sent ∧ allows (additional known (demand loans extra r terminal)) sent := by
  apply (release_enabled loans s r terminal sent distinct fresh).trans
  have same : allows (demand loans s.live r terminal) sent ↔
      allows (demand loans (prior ++ extra) r terminal) sent := by
    simp only [borrowers, cut]
  rw [same, composed_demand, old]
  exact decide_after_admission ..

theorem masked (extra : Row) (sent : List Nat) : ¬ allows (together none extra) sent := by
  simp [together, allows]

def selected {n : Nat} (bits : Fin n → Bool) : List Nat :=
  ((List.finRange n).filter bits).map Fin.val

private theorem selected_iff {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    i.val ∈ selected bits ↔ bits i = true := by
  constructor
  · intro h
    obtain ⟨j, mem, eq⟩ := List.mem_map.mp h
    exact Fin.ext eq ▸ (List.mem_filter.mp mem).2
  · intro h
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, h⟩, rfl⟩

def Selectable (n : Nat) (sent : List Nat) : Prop :=
  sent.Nodup ∧ ∀ i ∈ sent, i < n

private theorem selectable {n : Nat} (bits : Fin n → Bool) : Selectable n (selected bits) := by
  refine ⟨List.Pairwise.map Fin.val (fun _ _ ne eq => ne (Fin.ext eq))
    ((List.nodup_finRange n).filter bits), ?_⟩
  intro i mem
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
  exact a.isLt

/-- Each of n independent terminals may be required. An extra possible
    borrower with no captured terminal adds one more distinguishable case. -/
theorem independent {n : Nat} {Report : Type} (report : Option (Fin n → Bool) → Report)
    (decode : Report → List Nat → Prop)
    (accurate : ∀ h sent, Selectable n sent → (decode (report h) sent ↔ allows (h.map selected) sent)) :
    ∀ x y, report x = report y → x = y := by
  intro x y same
  have eq (sent) (ok : Selectable n sent) : allows (x.map selected) sent ↔ allows (y.map selected) sent :=
    (accurate x sent ok).symm.trans (same ▸ accurate y sent ok)
  have self {bits : Fin n → Bool} : allows (some (selected bits)) (selected bits) := ⟨_, rfl, fun _ h => h⟩
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => simpa [allows] using (eq _ (selectable y)).mpr self
  | some x =>
    cases y with
    | none => simpa [allows] using (eq _ (selectable x)).mp self
    | some y =>
      have xy : selected x ⊆ selected y := by simpa [allows] using (eq _ (selectable y)).mpr self
      have yx : selected y ⊆ selected x := by simpa [allows] using (eq _ (selectable x)).mp self
      apply congrArg some
      funext i
      have h : x i = true ↔ y i = true := (selected_iff x i).symm.trans
        (Iff.trans ⟨fun mem => xy mem, fun mem => yx mem⟩ (selected_iff y i))
      cases a : x i <;> cases b : y i <;> simp_all

namespace Witness
open CompletionBatch (Notice)
open CompletionBatch.Capture (Input)
open Lifetime (Event)

def key (i : Nat) : Key := ⟨i + 1, 1⟩

def keys : Nat → List Key
  | 0 => []
  | n + 1 => key n :: keys n

def receipts : Nat → List (Nat × Event)
  | 0 => []
  | n + 1 => receipts n ++ [(n, .cqe (key n) false)]

def capture : Nat → List Input
  | 0 => []
  | n + 1 => capture n ++ [.admit (key n), .fetch ⟨(key n).token, false⟩]

def fetched (n : Nat) : CompletionBatch.Capture.State :=
  {next := n, pending := (receipts n).reverse, emitted := (keys n).map .admit}

private theorem capture_run (n : Nat) : CompletionBatch.Capture.run {} (capture n) = some (fetched n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [capture, CompletionBatch.Capture.run_append, ih, CompletionBatch.Capture.run,
      CompletionBatch.Capture.advance, CompletionBatch.matchNotice, fetched, receipts, keys, key]

/-- All participants can see the same physical tokens and the same receipt
    positions. One last admission has no fetched terminal at this cut. -/
theorem common_capture (n : Nat) :
    CompletionBatch.Capture.evidence (capture n ++ [.admit (key n)]) =
      some (((keys (n+1)).reverse.map .admit), receipts n) := by
  simp [CompletionBatch.Capture.evidence, CompletionBatch.Capture.run_append, capture_run,
    CompletionBatch.Capture.run, CompletionBatch.Capture.advance, fetched, keys, List.map_reverse]

private def OnlyTerminals (rows : List (Nat × Event)) : Prop :=
  ∀ row ∈ rows, ∃ q, row.2 = .cqe q false

private theorem terminal_rows (n : Nat) : OnlyTerminals (receipts n).reverse := by
  induction n with
  | zero => simp [receipts, OnlyTerminals]
  | succ n ih =>
    simp only [receipts, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    intro row mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_, rfl⟩
    · exact ih row h

private theorem lookup_receipt {n i : Nat} (lt : i < n) :
    (receipts n).reverse.lookup i = some (.cqe (key i) false) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i
      simp [receipts]
    · have prior : i < n := by omega
      simp [receipts, List.lookup_cons, beq_eq_false_iff_ne.mpr eq, ih prior]

private theorem deliver_selected (s : CompletionBatch.Capture.State) (sent : List Nat)
    (only : OnlyTerminals s.pending) (distinct : sent.Nodup)
    (present : ∀ i ∈ sent, i < s.next ∧ ∃ q, s.pending.lookup i = some (.cqe q false)) :
    ∃ last, CompletionBatch.Capture.run s (sent.map Input.deliver) = some last := by
  induction sent generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons i rest ih =>
    obtain ⟨_, q, found⟩ := present i List.mem_cons_self
    have noMore : s.pending.any (fun row => decide (row.2 = .cqe q true)) = false := by
      apply List.any_eq_false.mpr
      intro row mem
      obtain ⟨_, old⟩ := only row mem
      simp [old]
    let mid := {s with
      pending := s.pending.filter (fun row => row.1 != i)
      emitted := .cqe q false :: s.emitted}
    have step : CompletionBatch.Capture.advance s (.deliver i) = some mid := by
      simp [CompletionBatch.Capture.advance, found, CompletionBatch.Capture.canDeliver, noMore, mid]
    have one : CompletionBatch.Capture.run s [.deliver i] = some mid := by
      simp [CompletionBatch.Capture.run, step]
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨last, ran⟩ := ih mid (fun row h => only row (List.mem_filter.mp h).1) nodup (by
      intro j mem
      obtain ⟨lt, k, atJ⟩ := present j (List.mem_cons_of_mem _ mem)
      have ne : i ≠ j := fun eq => absent (eq ▸ mem)
      have kept := CompletionBatch.Capture.pending_until_delivery s mid [.deliver i] j lt one
      exact ⟨lt, k, by simpa [Ne.symm ne, atJ] using kept⟩)
    exact ⟨last, by simp [CompletionBatch.Capture.run, step, ran]⟩

/-- All experiments used to distinguish these loan assignments can actually
    run on the copied physical receipts, in whichever order was requested. -/
theorem physical_deliveries (n : Nat) (sent : List Nat) (valid : Selectable n sent) :
    ∃ last, CompletionBatch.Capture.run {}
      (capture n ++ [.admit (key n)] ++ sent.map Input.deliver) = some last := by
  let mid := {fetched n with
    active := [((key n).token, 1)]
    emitted := .admit (key n) :: (fetched n).emitted}
  have first : CompletionBatch.Capture.run {} (capture n ++ [.admit (key n)]) = some mid := by
    simp [CompletionBatch.Capture.run_append, capture_run, CompletionBatch.Capture.run,
      CompletionBatch.Capture.advance, fetched, mid, key]
  rw [CompletionBatch.Capture.run_append, first]
  exact deliver_selected mid sent (terminal_rows n) valid.1
    (fun i mem => ⟨valid.2 i mem, key i, lookup_receipt (valid.2 i mem)⟩)

private theorem mem_keys {q : Key} {n : Nat} :
    q ∈ keys n ↔ ∃ i < n, q = key i := by
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    simp only [keys, List.mem_cons, ih]
    constructor
    · rintro (eq | ⟨i, lt, eq⟩)
      · exact ⟨n, Nat.lt_succ_self _, eq⟩
      · exact ⟨i, Nat.lt_trans lt (Nat.lt_succ_self _), eq⟩
    · rintro ⟨i, lt, eq⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | h
      · exact Or.inr ⟨i, h, eq⟩
      · exact Or.inl (h ▸ eq)

private theorem unused (n : Nat) : key n ∉ keys n := by
  rintro h
  obtain ⟨i, lt, eq⟩ := mem_keys.mp h
  have same : n = i := Nat.add_right_cancel (congrArg Key.token eq)
  exact Nat.lt_irrefl _ (same ▸ lt)

private theorem distinct (n : Nat) : (keys n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => exact List.nodup_cons.mpr ⟨unused n, ih⟩

def opened (n : Nat) : State := {issued := keys n, live := keys n}

private theorem snoc {loans : Loans} {before after final : State} {events : List Event} {e : Event}
    (h : Lifetime.Run loans before events after) (step : Lifetime.Step loans after e final) :
    Lifetime.Run loans before (events ++ [e]) final := by
  induction h with
  | nil => exact .cons step .nil
  | cons head _ ih => exact .cons head (ih step)

theorem common_admissions (loans : Loans) (n : Nat) :
    Lifetime.Run loans {} ((keys n).reverse.map .admit) (opened n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    simp only [keys, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact snoc ih (.admit (unused n) (by simp [opened]))

private theorem terminal (n i : Nat) :
    terminalAt (receipts n) (key i) = if i < n then some i else none := by
  induction n with
  | zero => simp [receipts, terminalAt]
  | succ n ih =>
    change (receipts n ++ [(n, Event.cqe (key n) false)]).findSome? _ = _
    rw [List.findSome?_append]
    change (terminalAt (receipts n) (key i)).or _ = _
    rw [ih]
    by_cases h : i < n
    · simp [h, Nat.lt_trans h (Nat.lt_succ_self n)]
    · by_cases eq : n = i
      · subst i; simp [Option.or, List.findSome?]
      · have diff : key n ≠ key i := fun e => eq (Nat.add_right_cancel (congrArg Key.token e))
        have ge : ¬ i < n + 1 := by omega
        simp [h, ge, Option.or, List.findSome?, diff]

def loanBits {n : Nat} (world : Option (Fin n → Bool)) (i : Nat) : Bool :=
  match world with
  | none => i == n
  | some bits => if h : i < n then bits ⟨i,h⟩ else false

def inventory {n : Nat} (r : Resource) (world : Option (Fin n → Bool)) : Loans :=
  fun q => if loanBits world (q.token - 1) then [r] else []

private theorem borrowed {n : Nat} (r : Resource) (w : Option (Fin n → Bool)) (i : Nat) :
    r ∈ inventory r w (key i) ↔ loanBits w i = true := by
  cases h : loanBits w i <;> simp [inventory, key, h]

/-- The information bound is realized by ordinary capture and loan events
    with a common admission sequence. Only the borrowers of r vary. -/
theorem actual_family {n : Nat} (r : Resource) (w : Option (Fin n → Bool)) (sent : List Nat) :
    let live := opened (n+1)
    let terminals := terminalAt (receipts n)
    (∃ last, Lifetime.Step (inventory r w) (drain live (live.live.filter (ready terminals sent)))
      (.release r) last) ↔ allows (w.map selected) sent := by
  dsimp only
  apply (release_enabled (inventory r w) (opened (n+1)) r (terminalAt (receipts n))
    sent (distinct _) (by simp [opened])).trans
  rw [borrowers]
  cases w with
  | none =>
    constructor
    · intro all
      obtain ⟨i, eq, _⟩ := all (key n) List.mem_cons_self ((borrowed ..).mpr (by simp [loanBits]))
      simp [terminal] at eq
    · simp [allows]
  | some bits =>
    change _ ↔ allows (some (selected bits)) sent
    simp only [allows, Option.some.injEq, exists_eq_left']
    constructor
    · intro all i mem
      obtain ⟨j, present, rfl⟩ := List.mem_map.mp mem
      have inKeys : key j.val ∈ keys (n+1) :=
        mem_keys.mpr ⟨_, Nat.lt_trans j.isLt (Nat.lt_succ_self _), rfl⟩
      have loan := (borrowed r (some bits) j.val).mpr (by
        simpa [loanBits, j.isLt] using (List.mem_filter.mp present).2)
      obtain ⟨k, eq, arrived⟩ := all (key j.val) inKeys loan
      have pos : j.val = k := by simpa [terminal, j.isLt] using eq
      exact pos.symm ▸ arrived
    · intro all q present loan
      obtain ⟨i, _, rfl⟩ := mem_keys.mp present
      have h := (borrowed ..).mp loan
      by_cases lt : i < n
      · have yes : bits ⟨i,lt⟩ = true := by simpa [loanBits, lt] using h
        exact ⟨i, by simp [terminal, lt], all ((selected_iff bits ⟨i,lt⟩).mpr yes)⟩
      · simp [loanBits, lt] at h

theorem minimum {n : Nat} {Report : Type} (r : Resource) (report : Option (Fin n → Bool) → Report)
    (decode : Report → List Nat → Prop) (correct : ∀ w sent, Selectable n sent → (decode (report w) sent ↔
      ∃ last, Lifetime.Step (inventory r w)
        (drain (opened (n+1)) ((keys (n+1)).filter (ready (terminalAt (receipts n)) sent)))
        (.release r) last)) : ∀ x y, report x = report y → x = y :=
  independent report decode (fun w sent valid => (correct w sent valid).trans (actual_family r w sent))

end Witness
end Koto.CapturedRelease.Admissions
