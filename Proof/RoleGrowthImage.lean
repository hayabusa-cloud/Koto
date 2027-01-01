import Proof.Artifact
import Proof.RoleGrowthPhase

/-! Source-bound execution and handoff decisions for the two blocks. -/
namespace Koto.RecursiveFunctions.Usage.Roles.Growth
open Koto.UtilityTarget
open Lean

structure Certified (s : Source) (g : Growth (Fin n)) : Prop where
  typed : ∃ d : Code (context n) atom, d.term = s.raw ∧ Valid scope d
  source : g.program = s.raw

theorem checked (good : (elaborate n s).isSome = true) (found : read n s.raw = some g) :
    Certified s g := by
  obtain ⟨d,_⟩ := Option.isSome_iff_exists.mp good
  exact ⟨⟨d.code,d.source,d.valid⟩,read_iff.mp found⟩

variable {g : Growth (Fin n)}

theorem Certified.offer (h : Certified s g) {r : Fin n} (hit : g.covers (w ++ [r]))
    (vf : ∀ i, Value (f i)) (vx : Value x) (calls : Calls f w x k v) :
    ∃ a fs stack, Path n s.raw a w (plug fs (request r)) ∧
      SourceRun (a+k) (s.raw.sub (supply f x)) (plug stack (.app (f r) v)) ∧
      ∀ answer, plug stack answer = (plug fs token).sub (supply f answer) := by
  obtain ⟨d,start,ok⟩ := h.typed
  obtain ⟨_,_,p⟩ := (g.exact _).mp hit
  rw [h.source] at p
  obtain ⟨a,fs,t⟩ := p.offer
  obtain ⟨stack,run,resume⟩ := t.issued d ok start vf vx calls
  exact ⟨a,fs,stack,t,run,resume⟩

theorem Certified.no_return (h : Certified s g) (vf : ∀ j, Value (f j)) (vx : Value x)
    (run : SourceRun k (s.raw.sub (supply f x)) y) : ¬ Value y := by
  intro vy
  obtain ⟨d,start,ok⟩ := h.typed
  obtain ⟨_,_,p⟩ := discover s.raw d ok start vf vx k run vy
  rw [← h.source] at p
  exact g.pending p .var

theorem Certified.lower (h : Certified s g) (i : Nat)
    (vf : ∀ j, Value (f j)) (vx : Value x) (hf : ∀ j : Fin n, Typed [] (f j) (.arr t t))
    (tx : Typed [] x t) :
    ∃ next : Code (context n) atom, Valid scope next ∧
      ∀ k y, (TargetRun k (erase (emit f (g.word i) x)) y ∧ Value y) ↔
        ∃ v, Calls f (g.word i) x k v ∧ erase v = y ∧
          SourceRun (localCalls i + k) (s.raw.sub (supply f x))
            (next.term.sub (supply f v)) := by
  obtain ⟨d,start,ok⟩ := h.typed
  have p := g.rounds i
  rw [h.source] at p
  exact p.lower d ok start vf vx hf tx

def bind (names : List String) (p : Growth (Fin names.length)) : Growth String :=
  p.map fun i => names[i.val]

variable {names : List String} {p : Growth (Fin names.length)}

theorem Certified.memory (h : Certified s p) {R : String → Type} (reply : ∀ a, R a) :
    FiniteReports names.length s.raw (fun i => names[i.val]) R ↔ (bind names p).commutes := by
  rw [← h.source]
  exact p.finite_iff _ reply

theorem Certified.capacity (h : Certified s p) {R : String → Type} (reply : ∀ a, R a) (m : Nat) :
    Fits names.length s.raw (fun i => names[i.val]) R m ↔
    ∃ d, (bind names p).reports = some d ∧ d ≤ m := by
  rw [← h.source]
  exact p.fits_iff _ reply m

/-- Run one round without constructing the source closure or expanding its word. -/
def execute (plan : Growth String) (host : String → α → α) : Nat → α → α
  | 0, x => run host plan.finish x
  | k+1, x => execute plan host k (run host plan.increment x)

theorem execute_exact (plan : Growth String) (host : String → α → α) (i : Nat) (x : α) :
    plan.execute host i x = run host (plan.round i) x := by
  induction i generalizing x with
  | zero => simp [execute,round,copies]
  | succ i ih => simp only [execute,ih,round,copies_front,List.append_assoc,run_append]

theorem Certified.round (h : Certified s p) (i : Nat) (host : String → α → α) (x : α) :
    (bind names p).execute host i (run host (named names (p.word i)) x) =
      run host (named names (p.word (i+1))) x ∧
    ∃ z, Path names.length s.raw (localCalls (i+1)) (p.word (i+1)) z := by
  constructor
  · rw [execute_exact,bind,map_round,word,named,named,List.map_append,run_append]
  · rw [← h.source]
    exact ⟨_,p.rounds _⟩

/-- A recording host forces every implementation by a word of direct
    calls to issue precisely the dynamic calls of the counted loop. -/
theorem exact_calls (plan : Growth String) (i : Nat) (w : List String)
    (same : ∀ f : String → List String → List String, run f w [] = plan.execute f i []) :
    w = plan.round i ∧ w.length = i * plan.increment.length + plan.finish.length := by
  have eq := (word_iff w (plan.round i)).mp (fun f => (same f).trans (execute_exact ..))
  exact ⟨eq,by rw [eq,round,List.length_append,copies_length]⟩

def fields (plan : Growth String) :=
  [("increment",toJson plan.increment),("finish",toJson plan.finish),
    ("reports",toJson plan.reports)]

def image (plan : Growth String) : Json := Json.mkObj (fields plan)

def render (original : ByteArray) (names : List String) (s : Source) (plan : Growth (Fin names.length))
    (_ : Certified s plan) (args : List String) : IO UInt32 := do
  let [input,output] := args | throw <| IO.userError "supply the source and output paths"
  checkSource input original names s
  Koto.Artifact.writeText output ((image (bind names plan)).compress ++ "\n")
  return 0

/-- What can be reconstructed from the canonical old report alone,
    with a second field, or with a single message supporting either
    installation? None of these judgments grants permission to rename. -/
structure Transfer (e : Term) (old new : Fin n → String) (a b : Nat) : Prop where
  previous {M : Type} {S : String → Type} (reply : ∀ x, S x) (send : Residual n e → M) :
    Cycle.Adequate old S send ↔ ∀ p q, send p = send q → p.word.length % a = q.word.length % a
  reuse {R : String → Type} (reply : ∀ x, R x) :
    Cycle.Adequate new R (fun p : Residual n e => p.word.length % a) ↔ Phase.extra a b = 1
  additional {R : String → Type} (reply : ∀ x, R x) (m : Nat) :
    Supplements n e new R a m ↔ ∃ k, alphabet (Phase.extra a b) = some k ∧ k ≤ m
  joint {S R : String → Type} (prior : ∀ x, S x) (reply : ∀ x, R x) (m : Nat) :
    (∃ send : Residual n e → Fin m, Cycle.Adequate old S send ∧ Cycle.Adequate new R send) ↔
      ∃ k, alphabet (Nat.lcm a b) = some k ∧ k ≤ m

theorem Certified.rebind (h : Certified s g) (old new : Fin n → String) :
    Transfer s.raw old new (g.map old).modulus (g.map new).modulus := by
  rw [← h.source]
  exact ⟨g.required old,fun reply => (g.convert_iff new reply _).trans (Phase.reuse_iff ..).symm,
    fun reply => g.supplement_iff new reply _,g.joint_iff new old⟩

def naming (old : List String) (arity : old.length = n) (i : Fin n) :=
  old[(Fin.cast arity.symm i).val]

end Koto.RecursiveFunctions.Usage.Roles.Growth
