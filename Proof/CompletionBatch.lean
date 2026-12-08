import Proof.Lifetime

/-! A consumer delivers copies from one poll. Its live request table can change
    between deliveries. The observer sees the owner of each notice and its
    terminality, including lookup misses. Payloads pass through unchanged. -/
namespace Koto.CompletionBatch

open Lifetime (Key Event)

abbrev Table := Nat → Option Nat

structure Notice where
  token : Nat
  more : Bool
  deriving DecidableEq

inductive Action where
  | deliver (notice : Notice)
  | bind (token : Nat) (generation : Option Nat)
  deriving DecidableEq

def matchNotice (table : Table) (n : Notice) : Option Event :=
  (table n.token).map fun g => .cqe ⟨n.token, g⟩ n.more

private theorem match_eq (l r : Table) (n : Notice) :
    matchNotice l n = matchNotice r n ↔ l n.token = r n.token := by
  cases hl : l n.token <;> cases hr : r n.token <;> simp [matchNotice, hl, hr]

def write (table : Table) (t : Nat) (g : Option Nat) : Table :=
  fun u => if u = t then g else table u

/-- The reference consumer captures an association before the table can change. -/
def observed (polled : Table) : List Action → List (Option Event)
  | [] => []
  | .deliver n :: tail => matchNotice polled n :: observed polled tail
  | .bind _ _ :: tail => observed polled tail

/-- The replacement retains poll-time associations only for the selected tokens. -/
def dispatch (polled live : Table) (saved : List Nat) : List Action → List (Option Event)
  | [] => []
  | .deliver n :: tail =>
    matchNotice (if n.token ∈ saved then polled else live) n :: dispatch polled live saved tail
  | .bind t g :: tail => dispatch polled (write live t g) saved tail

/-- Tokens looked up after their poll-time association has changed. Repeated
    uses impose the same obligation. A restored association costs nothing at that use. -/
def required (polled live : Table) : List Action → List Nat
  | [] => []
  | .deliver n :: tail =>
    if live n.token = polled n.token then required polled live tail
    else n.token :: required polled live tail
  | .bind t g :: tail => required polled (write live t g) tail

theorem dispatch_exact (polled live : Table) (saved : List Nat) (actions : List Action) :
    dispatch polled live saved actions = observed polled actions ↔
    required polled live actions ⊆ saved := by
  induction actions generalizing live with
  | nil => simp [dispatch, observed, required]
  | cons a tail ih =>
    cases a with
    | bind t g => exact ih _
    | deliver n =>
      by_cases same : live n.token = polled n.token <;>
        by_cases held : n.token ∈ saved <;>
        simp [dispatch, observed, required, match_eq, ih, same, held]

def after (live : Table) : List Action → Table
  | [] => live
  | .deliver _ :: tail => after live tail
  | .bind t g :: tail => after (write live t g) tail

theorem required_append (polled live : Table) (first second : List Action) :
    required polled live (first ++ second) =
      required polled live first ++ required polled (after live first) second := by
  induction first generalizing live with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | bind t g => exact ih _
    | deliver n => by_cases same : live n.token = polled n.token <;> simp [required, after, same, ih]

abbrev Rows := List (Nat × Option Nat)

def capture (polled : Table) (keys : List Nat) : Rows :=
  keys.eraseDups.map fun t => (t, polled t)

/-- An explicitly saved miss is distinct from the absence of a row. -/
def replay (rows : Rows) (live : Table) : List Action → List (Option Event)
  | [] => []
  | .deliver n :: tail =>
    matchNotice (fun t => (rows.lookup t).getD (live t)) n :: replay rows live tail
  | .bind t g :: tail => replay rows (write live t g) tail

private theorem lookup_map (p : Table) (keys : List Nat) (t : Nat) :
    (keys.map (fun u => (u, p u))).lookup t = if t ∈ keys then some (p t) else none := by
  induction keys with
  | nil => rfl
  | cons u tail ih =>
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    cases e : Nat.beq t u with
    | true =>
      have hit : (t == u) = true := e
      have same := Nat.eq_of_beq_eq_true e
      rw [hit]
      subst u
      simp
    | false =>
      have miss : (t == u) = false := e
      simp only [miss, Nat.ne_of_beq_eq_false e, false_or, ih]

theorem replay_capture (polled live : Table) (keys : List Nat) (a : List Action) :
    replay (capture polled keys) live a = dispatch polled live keys a := by
  induction a generalizing live with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | bind t g => exact ih _
    | deliver n =>
      by_cases held : n.token ∈ keys <;>
        simp [replay, dispatch, matchNotice, capture, lookup_map, List.mem_eraseDups, held, ← ih]

theorem sparse_replay (polled live : Table) (a : List Action) :
    replay (capture polled (required polled live a)) live a = observed polled a := by
  rw [replay_capture]
  exact (dispatch_exact ..).mpr (fun _ h => h)

def reads : List Action → List Nat
  | [] => []
  | .deliver n :: tail => n.token :: reads tail
  | .bind _ _ :: tail => reads tail

theorem observations_eq (l r : Table) (a : List Action) :
    observed l a = observed r a ↔ ∀ t ∈ reads a, l t = r t := by
  induction a with
  | nil => simp [reads, observed]
  | cons op tail ih =>
    cases op with
    | deliver n => simp [reads, observed, match_eq, ih]
    | bind t g => exact ih

/-- A replacement may use any representation of a possible history. Include
    everything the replacement already knows in its report. A decoder exists
    exactly when equal reports preserve poll-time bindings on unread tokens. -/
theorem decoder_iff {History Report : Type} (polled : History → Table)
    (report : History → Report) (a : List Action) :
    (∃ decode : Report → List (Option Event), ∀ h, decode (report h) = observed (polled h) a) ↔
    (∀ x y, report x = report y → ∀ t ∈ reads a, polled x t = polled y t) := by
  classical
  constructor
  · rintro ⟨decode, correct⟩ x y same
    apply (observations_eq ..).mp
    rw [← correct, ← correct, same]
  · intro enough
    let decode (v : Report) := if h : ∃ x, report x = v then
      observed (polled (Classical.choose h)) a else []
    refine ⟨decode, fun x => ?_⟩
    have h : ∃ y, report y = report x := ⟨x, rfl⟩
    simp only [decode, dite_eq_left h]
    exact (observations_eq ..).mpr (enough _ _ (Classical.choose_spec h))

/-- If d unread tokens can independently have g owners at poll time, recovery
    distinguishes all g^d assignments, including under a non-table encoding. -/
theorem independent_owners {d g : Nat} {Report : Type}
    (token : Fin d → Nat) (polled : (Fin d → Fin g) → Table)
    (assigned : ∀ v i, polled v (token i) = some (v i).val)
    (a : List Action) (read : ∀ i, token i ∈ reads a)
    (report : (Fin d → Fin g) → Report) (decode : Report → List (Option Event))
    (correct : ∀ v, decode (report v) = observed (polled v) a) :
    ∀ x y, report x = report y → x = y := by
  intro x y same
  have eq := (decoder_iff polled report a).mp ⟨decode, correct⟩ x y same
  funext i
  have slot := eq (token i) (read i)
  rw [assigned, assigned] at slot
  exact Fin.ext (Option.some.inj slot)

/-- The order of writes and deliveries is public. Their written values may vary. -/
def outline : List Action → List Action
  | [] => []
  | .deliver n :: tail => .deliver n :: outline tail
  | .bind t _ :: tail => .bind t none :: outline tail

def exposed (written : List Nat) : List Action → List Nat
  | [] => []
  | .deliver n :: tail =>
    if n.token ∈ written then n.token :: exposed written tail else exposed written tail
  | .bind t _ :: tail => exposed (t :: written) tail

private theorem exposed_outline (written : List Nat) (a : List Action) :
    exposed written (outline a) = exposed written a := by
  induction a generalizing written with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | deliver n => simp [outline, exposed, ih]
    | bind t g => exact ih _

private theorem required_exposed (polled live : Table) (written : List Nat) (a : List Action)
    (changed : ∀ t, live t ≠ polled t → t ∈ written) :
    required polled live a ⊆ exposed written a := by
  induction a generalizing live written with
  | nil => exact fun _ h => h
  | cons op tail ih =>
    cases op with
    | deliver n =>
      have rest := ih live written changed
      by_cases same : live n.token = polled n.token
      · by_cases seen : n.token ∈ written
        · simpa [required, exposed, same, seen] using
            (List.Subset.trans rest (List.subset_cons_self _ _))
        · simpa [required, exposed, same, seen] using rest
      · simpa [required, exposed, same, changed _ same] using List.cons_subset_cons n.token rest
    | bind t g =>
      apply ih (write live t g) (t :: written)
      intro u diff
      by_cases h : u = t
      · simp [h]
      · exact List.mem_cons_of_mem _ (changed u (by simpa [write, h] using diff))

private def other : Option Nat → Option Nat
  | none => some 0
  | some _ => none

private theorem other_ne (v : Option Nat) : other v ≠ v := by cases v <;> simp [other]

private def changeAll (polled : Table) : List Action → List Action
  | [] => []
  | .deliver n :: tail => .deliver n :: changeAll polled tail
  | .bind t _ :: tail => .bind t (other (polled t)) :: changeAll polled tail

private theorem outline_changeAll (p : Table) (a : List Action) :
    outline (changeAll p a) = outline a := by
  induction a with
  | nil => rfl
  | cons op tail ih => cases op <;> simp [changeAll, outline, ih]

private theorem required_changeAll (polled live : Table) (written : List Nat) (a : List Action)
    (changed : ∀ t, live t ≠ polled t ↔ t ∈ written) :
    required polled live (changeAll polled a) = exposed written a := by
  induction a generalizing live written with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | deliver n =>
      by_cases h : live n.token = polled n.token
      · have m : n.token ∉ written := fun k => (changed _).mpr k h
        simp [required, exposed, changeAll, h, m, ih live written changed]
      · simp [required, exposed, changeAll, h, (changed _).mp h, ih live written changed]
    | bind t g =>
      apply ih (write live t (other (polled t))) (t :: written)
      intro u
      by_cases h : u = t
      · subst u; simp [write, other_ne]
      · simp [write, h, changed]

/-- An exact static criterion for arbitrary written bindings, including removal.
    A token needs its old association precisely when a delivery can read it after a write. -/
theorem all_bindings_exact (polled : Table) (saved : List Nat) (schedule : List Action) :
    (∀ actual, outline actual = outline schedule →
      dispatch polled polled saved actual = observed polled actual) ↔
    exposed [] schedule ⊆ saved := by
  constructor
  · intro correct
    have bound := (dispatch_exact ..).mp (correct _ (outline_changeAll polled schedule))
    rwa [required_changeAll polled polled [] schedule (by simp)] at bound
  · intro bound actual same
    apply (dispatch_exact ..).mpr
    have eq : exposed [] actual = exposed [] schedule := by
      rw [← exposed_outline [] actual, same, exposed_outline]
    exact (required_exposed polled polled [] actual (by simp)).trans (eq ▸ bound)

/-- The direct path carries the current table alone. -/
def direct (live : Table) : List Action → List (Option Event)
  | [] => []
  | .deliver n :: tail => matchNotice live n :: direct live tail
  | .bind t g :: tail => direct (write live t g) tail

private theorem dispatch_empty (old live : Table) (a : List Action) :
    dispatch old live [] a = direct live a := by
  induction a generalizing live with
  | nil => rfl
  | cons op tail ih =>
    cases op with
    | bind t g => exact ih _
    | deliver n => simp [dispatch, direct, ih]

theorem direct_exact (polled : Table) (schedule : List Action) :
    (∀ actual, outline actual = outline schedule → direct polled actual = observed polled actual) ↔
    exposed [] schedule = [] := by
  simpa only [dispatch_empty, List.subset_nil] using all_bindings_exact polled [] schedule

/-- A terminal matched to a new read can change an actual release decision in
    Koto's existing ledger. Both candidate events are individually well-formed. -/
theorem reused_token_changes_release :
    let old : Key := ⟨7, 1⟩
    let fresh : Key := ⟨7, 2⟩
    let buffer : Sequence.Resource := ⟨.buffer, 0⟩
    let loans : Lifetime.Loans := fun q => if q = fresh then [buffer] else []
    let start := [Event.admit old, .admit fresh]
    (Lifetime.execute loans {} (start ++ [.cqe old false])).isSome = true ∧
    (Lifetime.execute loans {} (start ++ [.cqe fresh false])).isSome = true ∧
    Lifetime.execute loans {} (start ++ [.cqe old false, .release buffer]) = none ∧
    (Lifetime.execute loans {} (start ++ [.cqe fresh false, .release buffer])).isSome = true := by
  decide

end Koto.CompletionBatch
