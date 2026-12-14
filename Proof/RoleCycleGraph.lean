import Proof.RoleCycle
import Proof.CallbackGraphSearch

/-! Connect source requests to the finite graphs observed by one-shot
    handlers. The observer sees role names. Custody of the opaque argument
    is a separate obligation throughout, including after a handler stops. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Cycle
open Koto.OpenHandler.Discard.Recursive (Boundary Graph Enumeration)

def map (c : Cycle α) (g : α → β) : Cycle β :=
  ⟨c.stem.map g,c.period.map g,c.entryCalls,c.lapCalls⟩

theorem map_word (c : Cycle α) (g : α → β) (i : Nat) : (c.map g).word i = (c.word i).map g := by
  induction i <;> simp_all [word,map]

theorem covers_map (c : Cycle α) (g : α → β) (w : List β) :
    (c.map g).covers w ↔ ∃ u, c.covers u ∧ w = u.map g := by
  simp only [covers,map_word,List.prefix_map_iff]
  constructor
  · rintro ⟨i,u,h,e⟩; exact ⟨u,⟨i,h⟩,e⟩
  · rintro ⟨u,⟨i,h⟩,e⟩; exact ⟨i,u,h,e⟩

private def suffixes : List α → List (List α)
  | [] => [[]]
  | a::w => (a::w)::suffixes w

private theorem mem_suffixes (u w : List α) : u ∈ suffixes w ↔ u <:+ w := by
  induction w <;> simp_all [suffixes,List.suffix_cons_iff]

/-- A cursor names the remaining part of either block. -/
abbrev Cursor (c : Cycle α) := {u : List α // u <:+ c.stem ∨ u <:+ c.period}

def cursors (c : Cycle α) : Enumeration c.Cursor :=
  let xs := suffixes c.stem ++ suffixes c.period
  have all (u : List α) : u ∈ xs ↔ u <:+ c.stem ∨ u <:+ c.period := by
    simp only [xs,List.mem_append,mem_suffixes]
  ⟨xs.attachWith _ (fun u => (all u).mp),fun q =>
    (List.mem_attachWith _ _).mpr ((all _).mpr q.property)⟩

private def refill (c : Cycle α) (q : c.Cursor) : c.Cursor :=
  if q.val.isEmpty then ⟨c.period,.inr List.suffix_rfl⟩ else q

private def advance [DecidableEq α] (c : Cycle α) (q : c.Cursor) (a : α) : Option c.Cursor :=
  match eq : q.val with
  | [] => none
  | b::w => if a = b then
      some ⟨w,by
        have h : b::w <:+ c.stem ∨ b::w <:+ c.period := eq ▸ q.property
        exact h.imp ((List.suffix_cons _ _).trans ·) ((List.suffix_cons _ _).trans ·)⟩
    else none

def graph [DecidableEq α] (c : Cycle α) : Graph α c.Cursor where
  states := c.cursors
  initial := ⟨c.stem,.inl List.suffix_rfl⟩
  next q a := advance c (refill c q) a
  returns _ := false

private def remaining (v u w : List α) := ∃ i, w <+: u ++ (List.replicate i v).flatten

private theorem restart (v w : List α) : remaining v [] w ↔ remaining v v w := by
  constructor
  · rintro ⟨i,t⟩
    cases i with
    | zero => simp at t; subst w; exact ⟨0,by simp⟩
    | succ i => exact ⟨i,by simpa [List.replicate_succ] using t⟩
  · rintro ⟨i,t⟩
    exact ⟨i+1,by simpa [List.replicate_succ] using t⟩

private theorem refill_exact (c : Cycle α) (q : c.Cursor) (w : List α) :
    remaining c.period q.val w ↔ remaining c.period (refill c q).val w := by
  unfold refill
  split
  next h =>
    have eq := List.isEmpty_iff.mp h
    rw [eq]
    exact restart _ _
  next => rfl

private theorem reached [DecidableEq α] (c : Cycle α) (q : c.Cursor) (w : List α) :
    (w.foldl c.graph.step (some q)).isSome = true ↔ remaining c.period q.val w := by
  induction w generalizing q with
  | nil => exact iff_of_true rfl ⟨0,by simp⟩
  | cons a w ih =>
    rw [refill_exact c q]
    change (w.foldl c.graph.step (advance c (refill c q) a)).isSome = true ↔ _
    have refill_empty : (refill c q).val = [] → c.period = [] := by
      unfold refill
      split
      · exact id
      next h => exact fun eq => False.elim (h (List.isEmpty_iff.mpr eq))
    generalize refill c q = t at *
    unfold advance
    split
    next eq =>
      have empty := refill_empty eq
      rw [c.graph.dead]
      simp [remaining,eq,empty]
    next b u eq =>
      by_cases ab : a = b
      · simp [ab,ih,remaining,eq]
      · simp [ab,c.graph.dead,remaining,eq]

private theorem word_eq (c : Cycle α) (i : Nat) :
    c.word i = c.stem ++ (List.replicate i c.period).flatten := by
  induction i with
  | zero => simp [word]
  | succ i ih => rw [word,ih,List.replicate_succ',List.flatten_append]; simp

theorem graph_exact [DecidableEq α] (c : Cycle α) (w : List α) (b : Boundary) :
    c.graph.source.cut w b ↔ b = .pending ∧ c.covers w := by
  cases b with
  | pending =>
    change (w.foldl c.graph.step (some c.graph.initial)).isSome = true ↔ _
    rw [reached]
    simp [covers,word_eq,remaining,graph]
  | returned =>
    change (c.graph.reached w).any c.graph.returns = true ↔ _
    cases c.graph.reached w <;> simp [graph]

/-- Only the requests are observed. This projection makes no disposition
    of a source token. A handler with its own session work is still tested. -/
def requests (e : Term) (name : Fin n → α) : OpenHandler.Discard.Recursive.Source α :=
  ⟨True,fun w b => ∃ u a z, Path n e a u z ∧ w = u.map name ∧ (b = .returned → z = token)⟩

theorem Certifies.source [DecidableEq α] {c : Cycle (Fin n)} (h : c.Certifies e)
    (name : Fin n → α) : (c.map name).graph.source = requests e name := by
  suffices (c.map name).graph.source.cut = (requests e name).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  funext w b
  apply propext
  rw [graph_exact,covers_map]
  constructor
  · rintro ⟨rfl,u,seen,rfl⟩
    obtain ⟨a,z,p⟩ := (h.exact u).mp seen
    exact ⟨u,a,z,p,rfl,by simp⟩
  · rintro ⟨u,a,z,p,rfl,ret⟩
    refine ⟨?_,u,(h.exact u).mpr ⟨_,_,p⟩,rfl⟩
    cases b with
    | pending => rfl
    | returned => exact False.elim (h.pending p ((ret rfl).symm ▸ Value.var))

open Koto.OpenHandler.Discard.Recursive in
theorem compare_sources [DecidableEq α] {c : Cycle (Fin n)} {d : Cycle (Fin m)}
    (left : c.Certifies e) (right : d.Certifies z) (g : Fin n → α) (f : Fin m → α)
    (alphabet : Enumeration α) {R : α → Type} (reply : ∀ a, R a) :
    Graph.compare alphabet (c.map g).graph (d.map f).graph = none ↔
      Indistinguishable (requests e g) (requests z f) R := by
  rw [Graph.compare_clients reply,left.source,right.source]

end Koto.RecursiveFunctions.Usage.Roles.Cycle
