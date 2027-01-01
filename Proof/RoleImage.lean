import Proof.Artifact
import Proof.RoleLowering
import Proof.PureImage

namespace Koto.RecursiveFunctions.Usage.Roles
open Lean

structure Body (n : Nat) (s : Source) where
  code : Code (context n) atom
  source : code.term = s.raw
  valid : Valid scope code

def elaborate (n : Nat) (s : Source) : Option (Body n s) := do
  let d ← s.elaborate (context n)
  let body ← d.atType atom
  if ok : check scope body.val then
    return ⟨body.val,body.property,(check_exact _ _).mp ok⟩
  else none

def admitted (names : List String) (s : Source) (fuel : Nat) (prefixOnly : Bool) :=
  (elaborate names.length s).isSome &&
    (prefixOnly || decide ((observe names.length fuel s.raw).remaining = token))

def bindRoles (names : List String) (host : String → Term) (i : Nat) : Term :=
  (names[i]?).elim .unit host

private theorem ready (names : List String) (h : ∀ s, Value (host s)) :
    ∀ i, Value (bindRoles names host i) := by
  intro i
  cases eq : names[i]? <;> simp only [bindRoles,eq,Option.elim] <;> first | exact .unit | apply h

abbrev initial (n : Nat) : Code (context n) atom := .var 0 rfl
def output (w : List (Fin n)) := (direct w (initial n)).quote

def named (names : List α) (w : List (Fin names.length)) := w.map fun r => names[r.val]

def protocol (names : List α) (s : Source) (fuel : Nat) : List α :=
  named names (observe names.length fuel s.raw).word

/-- Linking may identify two imported roles. Renaming the imports commutes
    with derivation, including under a many-to-one assignment. -/
theorem map_protocol (g : α → β) (names : List α) (s : Source) (fuel : Nat) :
    protocol (names.map g) s fuel = (protocol names s fuel).map g := by
  have transport {m n : Nat} (h : m = n) (u : Fin m → β) (v : Fin n → β)
      (agree : ∀ i, u i = v (Fin.cast h i)) :
      (observe m fuel s.raw).word.map u = (observe n fuel s.raw).word.map v := by
    subst n
    exact congrArg (fun fn => (observe m fuel s.raw).word.map fn) (funext agree)
  unfold protocol named
  rw [List.map_map]
  apply transport (List.length_map ..)
  intro i
  simp

theorem output_source (w : List (Fin n)) (f : Nat → Term) (x : Term) :
    (output w).raw.sub (supply f x) = emit f w x := by
  rw [output,Code.quote_raw,direct_term]; rfl

/-- The emitted source and protocol share the role order in the supplied
    interface. A prefix applies to runs in which the preceding calls answered. -/
def Contract (names : List String) (s : Source) (fuel : Nat) (prefixOnly : Bool) : Prop :=
  let summary := observe names.length fuel s.raw
  (∃ d : Code (context names.length) atom, d.term = s.raw ∧ Valid scope d) ∧
  ∀ (host : String → Term), (∀ name, Value (host name)) → ∀ x, Value x →
    let f := bindRoles names host
    (∀ k v, Calls f summary.word x k v →
      SourceRun (summary.work+k) (s.raw.sub (supply f x)) (summary.remaining.sub (supply f v))) ∧
    (∀ (ask : Await names.length summary.remaining) k v, Calls f summary.word x k v →
      ∃ stack, SourceRun (summary.work+k) (s.raw.sub (supply f x))
        (plug stack (.app (host names[ask.role.val]) v)) ∧
        ∀ answer, plug stack answer = (plug ask.frames token).sub (supply f answer)) ∧
    (prefixOnly = false → ∀ t, (∀ i : Fin names.length, Typed [] (host names[i.val]) (.arr t t)) →
      Typed [] x t → ∀ total y,
        (TargetRun total (erase (s.raw.sub (supply f x))) y ∧ Value y) ↔
          ∃ k, TargetRun k (erase ((output summary.word).raw.sub (supply f x))) y ∧ Value y ∧
            total = summary.work+k)

theorem checked (ok : admitted names s fuel prefixOnly = true) : Contract names s fuel prefixOnly := by
  simp only [admitted,Bool.and_eq_true] at ok
  obtain ⟨existsBody,last⟩ := ok
  obtain ⟨d,_⟩ := Option.isSome_iff_exists.mp existsBody
  let summary := observe names.length fuel s.raw
  exact ⟨⟨d.code,d.source,d.valid⟩,by
    intro host vh x vx
    let f := bindRoles names host
    have values := ready names vh
    refine ⟨fun _ _ calls => summary.path.replay d.code d.valid d.source values vx calls,?_,?_⟩
    · intro ask k v calls
      have p : Path names.length s.raw summary.work summary.word (plug ask.frames (request ask.role)) :=
        ask.source ▸ summary.path
      simpa [bindRoles,ask.role.isLt] using p.issued d.code d.valid d.source values vx calls
    · intro mode t ht tx total y
      have finished : summary.remaining = token := by simpa [mode,summary] using last
      have p : Path names.length s.raw summary.work summary.word token := finished ▸ summary.path
      have hf (r : Fin names.length) : Typed [] (f r) (.arr t t) := by
        simpa [f,bindRoles,r.isLt] using ht r
      rw [output_source]
      exact target_returns p d.code d.valid d.source values vx hf tx⟩

/-- The compiler finds a complete schedule for every accepted source
    elaboration that returns on at least one choice of callbacks and token. -/
theorem compiler_complete (d : Code (context names.length) atom) (ok : Valid scope d)
    (vf : ∀ i, Value (f i)) (vx : Value x)
    (run : SourceRun k (d.term.sub (supply f x)) y) (vy : Value y) :
    ∃ fuel, admitted names d.quote fuel false = true := by
  obtain ⟨a,w,p⟩ := discover d.term d ok rfl vf vx k run vy
  obtain ⟨fuel,_,_,finish⟩ := p.found
  refine ⟨fuel,?_⟩
  have present : (elaborate names.length d.quote).isSome = true := by
    simp [elaborate,d.elaborate_quote,Elaboration.atType,(check_exact _ _).mpr ok]
  simp only [admitted,present,Bool.true_and,Bool.false_or,decide_eq_true_eq]
  rw [d.quote_raw]
  exact finish

def image (names : List String) (s : Source) (fuel : Nat) (prefixOnly : Bool) : Json :=
  let summary := observe names.length fuel s.raw
  let calls := named names summary.word
  if prefixOnly then
    let next := (locate names.length summary.remaining).map (fun q => names[q.role.val])
    Json.mkObj [("complete",toJson (decide (summary.remaining = token))),
      ("local_calls",toJson summary.work),("next_role",toJson next),("protocol",toJson calls)]
  else
    Json.mkObj [("calls_removed",toJson summary.work),("protocol",toJson calls),
      ("term",Identity.sourceImage (output summary.word))]

def checkSource (path : String) (original : ByteArray) (names : List String) (s : Source) : IO Unit :=
  Identity.checkInput path original (.arr #[.str "koto/roles/1",toJson names,Identity.sourceImage s])
    "role bindings or source differ from the certified program"

/-- An independent reader checks the exact bytes and the binding order before
    rendering any source expression or reporting a prefix. -/
def render (original : ByteArray) (names : List String) (s : Source) (fuel : Nat) (prefixOnly : Bool)
    (_ : admitted names s fuel prefixOnly = true) (args : List String) : IO UInt32 := do
  let [input,outputPath] := args | throw <| IO.userError "supply the source and output paths"
  checkSource input original names s
  Koto.Artifact.writeText outputPath ((image names s fuel prefixOnly).compress ++ "\n")
  return 0

end Koto.RecursiveFunctions.Usage.Roles
