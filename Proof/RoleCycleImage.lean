import Proof.Artifact
import Proof.RoleCycleSearch
import Proof.RoleCycleLive

/-! The schedule is executed one request at a time. A block boundary does
    not return from the utility. The answer at that boundary supplies the
    opaque input of the next block. -/
namespace Koto.RecursiveFunctions.Usage.Roles
open Lean

/-- Any strict path can be lowered up to its current cut. Erasing local
    work preserves the ordered answers and the typed residual. -/
theorem Path.lower (p : Path n e work w z)
    (d : Code (context n) atom) (ok : Valid scope d) (start : d.term = e)
    (vf : ∀ j, Value (f j)) (vx : Value x) (hf : ∀ j : Fin n, Typed [] (f j) (.arr t t))
    (tx : Typed [] x t) :
    ∃ next : Code (context n) atom, Valid scope next ∧
      ∀ k y, (TargetRun k (erase (emit f w x)) y ∧ Value y) ↔
        ∃ v, Calls f w x k v ∧ erase v = y ∧
          SourceRun (work + k) (e.sub (supply f x))
            (next.term.sub (supply f v)) := by
  obtain ⟨next,eq,good⟩ := p.valid d ok start
  have vi : Valid scope (initial n) := variable_valid rfl rfl
  have target := installed_type (direct_valid w _ vi).typed vf vx hf tx
  rw [direct_term] at target
  change Typed [] (emit f w x) t at target
  refine ⟨next,good,fun k y => ?_⟩
  rw [returns_exact target,eq]
  constructor
  · rintro ⟨v,run,done,rfl⟩
    obtain ⟨a,u,b,head,ready,calls,cost⟩ := (emit_returns _ vf).mp ⟨run,done⟩
    obtain ⟨rfl,rfl⟩ := uniqueReturn (.nil (e := x)) vx head ready
    rw [cost,Nat.zero_add]
    exact ⟨v,calls,rfl,p.replay d ok start vf vx calls⟩
  · rintro ⟨v,calls,rfl,_⟩
    have run := (emit_returns (k := k) w vf).mpr ⟨0,x,k,.nil,vx,calls,by omega⟩
    exact ⟨v,run.1,run.2,rfl⟩

namespace Cycle

/-- Supplying real values can only move the source along the same schedule.
    The request at the end of the prefix needs no answer. -/
theorem Certifies.offer {c : Cycle (Fin n)} (h : c.Certifies e)
    (d : Code (context n) atom) (ok : Valid scope d) (start : d.term = e)
    {r : Fin n} (hit : c.covers (w ++ [r]))
    (vf : ∀ i, Value (f i)) (vx : Value x) (calls : Calls f w x k v) :
    ∃ a fs stack, Path n e a w (plug fs (request r)) ∧
      SourceRun (a+k) (e.sub (supply f x)) (plug stack (.app (f r) v)) ∧
      ∀ answer, plug stack answer = (plug fs token).sub (supply f answer) := by
  obtain ⟨_,_,p⟩ := (h.exact _).mp hit
  obtain ⟨a,fs,t⟩ := p.offer
  obtain ⟨stack,run,resume⟩ := t.issued d ok start vf vx calls
  exact ⟨a,fs,stack,t,run,resume⟩

/-- For each finite expansion the direct target spends just the host calls.
    The original pays the entry cost once and the lap cost at every turn.
    Its residual still checks at the original result type. -/
theorem Certifies.lower {c : Cycle (Fin n)} (h : c.Certifies e)
    (d : Code (context n) atom) (ok : Valid scope d) (start : d.term = e) (i : Nat)
    (vf : ∀ j, Value (f j)) (vx : Value x) (hf : ∀ j : Fin n, Typed [] (f j) (.arr t t))
    (tx : Typed [] x t) :
    ∃ next : Code (context n) atom, Valid scope next ∧
      ∀ k y, (TargetRun k (erase (emit f (c.word i) x)) y ∧ Value y) ↔
        ∃ v, Calls f (c.word i) x k v ∧ erase v = y ∧
          SourceRun (c.entryCalls + i*c.lapCalls + k) (e.sub (supply f x))
            (next.term.sub (supply f v)) := by
  obtain ⟨_,p⟩ := h.rounds i
  exact p.lower d ok start vf vx hf tx

theorem Certifies.no_target_return {c : Cycle (Fin n)} (h : c.Certifies e)
    (d : Code (context n) atom) (ok : Valid scope d) (start : d.term = e)
    (vf : ∀ j, Value (f j)) (vx : Value x) (hf : ∀ j : Fin n, Typed [] (f j) (.arr t t))
    (tx : Typed [] x t) (run : TargetRun k (erase (e.sub (supply f x))) y) : ¬ Value y := by
  intro vy
  have ty := installed_type (start ▸ ok.typed) vf vx hf tx
  obtain ⟨_,source,done,_⟩ := (returns_exact ty).mp ⟨run,vy⟩
  exact h.no_return d ok start vf vx source done

structure Certified (s : Source) (c : Cycle (Fin n)) : Prop where
  typed : ∃ d : Code (context n) atom, d.term = s.raw ∧ Valid scope d
  recurrence : c.Certifies s.raw

theorem checked (good : (elaborate n s).isSome = true) (found : search n s.raw fuel = some c) :
    Certified s c := by
  obtain ⟨d,_⟩ := Option.isSome_iff_exists.mp good
  exact ⟨⟨d.code,d.source,d.valid⟩,search_sound found⟩

def bind (names : List String) (c : Cycle (Fin names.length)) : Cycle String :=
  c.map fun i => names[i.val]

theorem Certified.protocol {names : List String} {c : Cycle (Fin names.length)} (h : Certified s c) :
    (bind names c).graph.source = requests s.raw (fun i : Fin names.length => names[i.val]) :=
  h.recurrence.source _

def image (c : Cycle String) : Json :=
  Json.mkObj [("stem",toJson c.stem),("period",toJson c.period),
    ("entry_calls",toJson c.entryCalls),("lap_calls",toJson c.lapCalls)]

def render (original : ByteArray) (names : List String) (s : Source) (c : Cycle (Fin names.length))
    (_ : Certified s c) (args : List String) : IO UInt32 := do
  let [input,outputPath] := args | throw <| IO.userError "supply the source and output paths"
  checkSource input original names s
  Koto.Artifact.writeText outputPath ((image (bind names c)).compress ++ "\n")
  return 0

end Cycle
end Koto.RecursiveFunctions.Usage.Roles
