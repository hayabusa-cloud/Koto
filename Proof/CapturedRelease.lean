import Proof.CompletionCapture

/-! Release permission while draining a fixed set of copied completions.
    An eligible query observes only whether the resource's current borrowers
    have settled. Each captured terminal identifies one physical request. -/
namespace Koto.CapturedRelease
open Lifetime (State Event Key Loans)
open Sequence (Resource)

/-- The index of each live request's unread terminal, if already fetched. -/
abbrev Terminal := Key → Option Nat

def terminalAt (pending : List (Nat × Event)) (q : Key) : Option Nat :=
  pending.findSome? fun (i, e) => if e = .cqe q false then some i else none

def demand (loans : Loans) (live : List Key) (r : Resource) (terminal : Terminal) :
    Option (List Nat) :=
  (live.filter (fun q => decide (r ∈ loans q))).mapM terminal

def allows (row : Option (List Nat)) (delivered : List Nat) : Prop :=
  ∃ indices, row = some indices ∧ indices ⊆ delivered

private theorem covers (borrowers : List Key) (terminal : Terminal) (sent : List Nat) :
    allows (borrowers.mapM terminal) sent ↔
    ∀ q ∈ borrowers, ∃ i, terminal q = some i ∧ i ∈ sent := by
  induction borrowers with
  | nil => simp [allows]
  | cons q tail ih =>
    cases h : terminal q with
    | none => simp [List.mapM_cons, h, allows]
    | some i =>
      cases t : tail.mapM terminal with
      | none =>
        have no : ¬ ∀ k ∈ tail, ∃ j, terminal k = some j ∧ j ∈ sent := by
          intro all; simpa [allows, t] using ih.mpr all
        simp [List.mapM_cons, h, t, allows, no]
      | some js =>
        have rest : (js ⊆ sent) ↔ ∀ k ∈ tail, ∃ j, terminal k = some j ∧ j ∈ sent := by
          simpa [allows, t] using ih
        simp [List.mapM_cons, h, t, allows, rest]

def ready (terminal : Terminal) (sent : List Nat) (q : Key) : Bool :=
  (terminal q).any (fun i => decide (i ∈ sent))

private theorem ready_iff (terminal : Terminal) (sent : List Nat) (q : Key) :
    ready terminal sent q = true ↔ ∃ i, terminal q = some i ∧ i ∈ sent := by
  cases h : terminal q <;> simp [ready, h]

def drain (s : State) : List Key → State
  | [] => s
  | q :: tail => drain (s.complete q false) tail

private theorem live_drain (s : State) (keys : List Key) (q : Key) :
    q ∈ (drain s keys).live ↔ q ∈ s.live ∧ q ∉ keys := by
  induction keys generalizing s with
  | nil => simp [drain]
  | cons k tail ih =>
    simp only [drain, ih, State.complete, Bool.false_eq_true, ↓reduceIte, List.mem_filter,
      bne_iff_ne, List.mem_cons, not_or]
    exact and_assoc

private theorem drain_run (loans : Loans) (s : State) (keys : List Key)
    (distinct : keys.Nodup) (live : keys ⊆ s.live) :
    Lifetime.Run loans s (keys.map (fun q => .cqe q false)) (drain s keys) := by
  induction keys generalizing s with
  | nil => exact .nil
  | cons k tail ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp distinct
    refine .cons (.cqe (live List.mem_cons_self)) (ih _ rest ?_)
    intro q mem
    have diff : q ≠ k := by rintro rfl; exact absent mem
    simpa [State.complete] using And.intro (live (List.mem_cons_of_mem _ mem)) diff

/-- The selected set identifies which independently deliverable terminal receipts
    the new participant has processed. The existing ledger checks every step. -/
theorem release_exact (loans : Loans) (s : State) (r : Resource) (terminal : Terminal)
    (sent : List Nat) (distinct : s.live.Nodup) :
    let keys := s.live.filter (ready terminal sent)
    Lifetime.Run loans s (keys.map fun q => .cqe q false) (drain s keys) ∧
    (Lifetime.Clear loans (drain s keys) r ↔ allows (demand loans s.live r terminal) sent) := by
  dsimp only
  constructor
  · exact drain_run loans s _ (distinct.filter _) (fun _ h => (List.mem_filter.mp h).1)
  · rw [demand, covers]
    constructor
    · intro clear q member
      obtain ⟨live, loan⟩ := List.mem_filter.mp member
      apply (ready_iff ..).mp
      apply Classical.byContradiction
      intro h
      have left := (live_drain s (s.live.filter (ready terminal sent)) q).mpr
        ⟨live, fun mem => h (List.mem_filter.mp mem).2⟩
      exact clear q left (of_decide_eq_true loan)
    · intro all q left loan
      obtain ⟨live, absent⟩ := (live_drain ..).mp left
      exact absent (List.mem_filter.mpr ⟨live, (ready_iff ..).mpr
        (all q (List.mem_filter.mpr ⟨live, decide_eq_true loan⟩))⟩)

private theorem retired_drain (s : State) (keys : List Key) :
    (drain s keys).retired = s.retired := by
  induction keys generalizing s with
  | nil => rfl
  | cons k rest ih => exact ih (s.complete k false)

/-- For a resource still owned by the source, the row decides whether the
    existing ledger admits the release step after these terminal deliveries. -/
theorem release_enabled (loans : Loans) (s : State) (r : Resource) (terminal : Terminal)
    (sent : List Nat) (distinct : s.live.Nodup) (fresh : r ∉ s.retired) :
    let after := drain s (s.live.filter (ready terminal sent))
    (∃ last, Lifetime.Step loans after (.release r) last) ↔
      allows (demand loans s.live r terminal) sent := by
  dsimp only
  rw [← (release_exact loans s r terminal sent distinct).2]
  constructor
  · rintro ⟨last, h⟩; cases h with | release clear _ => exact clear
  · intro clear
    exact ⟨_, .release clear (by rwa [retired_drain])⟩

def equivalent (left right : Option (List Nat)) : Prop :=
  match left with
  | none => match right with
    | none => True
    | some _ => False
  | some a => match right with
    | none => False
    | some b => a ⊆ b ∧ b ⊆ a

/-- Equal answers for every delivery subset characterize the row up to set
    equality. A borrower with no terminal in this capture window masks the row. -/
theorem all_release_queries (a b : Option (List Nat)) :
    (∀ sent, allows a sent ↔ allows b sent) ↔ equivalent a b := by
  cases a with
  | none =>
    cases b with
    | none => simp [equivalent]
    | some b =>
      refine ⟨fun h => ?_, False.elim⟩
      have := (h b).mpr ⟨b, rfl, fun _ m => m⟩
      simp [allows] at this
  | some a =>
    cases b with
    | none =>
      refine ⟨fun h => ?_, False.elim⟩
      have := (h a).mp ⟨a, rfl, fun _ m => m⟩
      simp [allows] at this
    | some b =>
      simp only [equivalent, allows, Option.some.injEq, exists_eq_left']
      constructor
      · intro h; exact ⟨(h b).mpr (fun _ m => m), (h a).mp (fun _ m => m)⟩
      · rintro ⟨ab, ba⟩ sent; exact ⟨fun h => ba.trans h, fun h => ab.trans h⟩

theorem composed_demand (loans : Loans) (a b : List Key) (r : Resource) (terminal : Terminal) :
    demand loans (a ++ b) r terminal = do
      let left ← demand loans a r terminal
      let right ← demand loans b r terminal
      return left ++ right := by
  simp [demand, List.filter_append, List.mapM_append]

end Koto.CapturedRelease
