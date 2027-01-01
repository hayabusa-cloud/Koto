import Proof.Artifact
import Proof.PortDelivery
import Proof.PortHistory
import Proof.ReplayJSON

/-! Bind a finite update problem to one reported protocol execution.
    Alternate turns change the received ranks and recompute the sends.
    The host events, retries, moves and successful calls stay fixed. -/
namespace Koto.Port.Cut.Handoff

open Lean (Json toJson)
open Lifetime (Key)
open Target (Layout)

structure Specification where
  tags : Nat
  turns : List (List Nat × Nat)
  requests : List (Key × Nat)

namespace Specification

variable (a : Specification) (p : Interface) (l : Lifetime.Loans) (events : List Event)
  (cut : Cursor) (layout : Layout)

def problem : CutData (Fin a.turns.length) := ⟨cut,fun x => a.turns[x].1⟩
def kept (x : Fin a.turns.length) := a.turns[x].2
def symbols (q : Key) := (a.requests.lookup q).getD 0

def menu := Menu.compile (a.problem cut) l a.tags a.symbols a.kept
def solution := (a.menu l cut).solve (List.finRange a.turns.length)

def vary (inputs : List Nat) (code : List Op) (i : Nat) : List Event → List Event
  | [] => []
  | .poll w true v :: tail =>
    let value := match code.head? with
      | some (.recv ..) => inputs[i]?
      | some (.send _ _ _ e) => some (e.eval inputs)
      | _ => v
    .poll w true value :: vary inputs code.tail
      (if code.head?.any Target.reads then i+1 else i) tail
  | e :: tail => e :: vary inputs code i tail

def history (x : Fin a.turns.length) := vary a.turns[x].1 p.code 0 events

/-- The recorded turn is among the possibilities. Each alternative reaches
    the same instruction with exactly the same worker and physical ledger. -/
def accepts :=
  let keys := a.requests.map Prod.fst
  let inputs := a.turns.map Prod.fst
  decide (a.tags > 0 ∧ keys.Nodup ∧ cut.data ∈ inputs ∧ inputs.Nodup) &&
    a.requests.all (fun r => cut.ledger.live.contains r.1 && r.2 > 0) &&
    cut.ledger.live.all keys.contains &&
    (List.finRange a.turns.length).all fun x =>
      a.turns[x].1.length == cut.data.length &&
      decide (run l (start p) (a.history p events x) = some (localAt (a.problem cut) x))

def machine (x : Fin a.turns.length) :=
  (layout.play (layout.initial p) (attempts (a.history p events x))).getD (layout.initial p)

theorem reaches (valid : a.accepts p l events cut) (x : Fin a.turns.length) :
    a.turns[x].1.length = cut.data.length ∧
    run l (start p) (a.history p events x) = some (localAt (a.problem cut) x) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 x (List.mem_finRange _)
  simpa using h

theorem refusal :
    a.solution l cut = none ↔
      ¬ ∃ e, Menu.Admits (a.problem cut) l a.tags a.symbols a.kept e :=
  Menu.rejected ..

/-- Specialize the finite solver and both lookups to the actual allocation
    and history. Neither the host's population nor its kept value is inferred. -/
theorem delivered (valid : a.accepts p l events cut) (safe : layout.valid p.code)
    {e} (found : a.solution l cut = some e) :
    Menu.Admits (a.problem cut) l a.tags a.symbols a.kept e ∧
    ∀ prior batch, prior ⊆ cut.ledger.live → batch ⊆ cut.ledger.live → ∀ x,
      Menu.deliver (a.problem cut) l a.kept layout (a.machine p events layout) e prior batch
        (Menu.report (a.problem cut) l prior x) (a.kept x)
        (Update.key layout (a.machine p events layout x)) =
          some (Menu.report (a.problem cut) l (prior ++ batch) x) := by
  have ok := (Menu.valid_iff ..).mp (Menu.sound _ List.mem_finRange found)
  refine ⟨ok,?_⟩
  have correct (x) : layout.Represents (erase (localAt (a.problem cut) x))
      (a.machine p events layout x) := by
    obtain ⟨m,h,rep⟩ := Layout.replay safe (a.reaches p l events cut valid x).2
    simpa only [machine,h,Option.getD_some] using rep
  have count (x) : (a.machine p events layout x).n = cut.data.length :=
    (correct x).count.trans (a.reaches p l events cut valid x).1
  exact Menu.delivery _ _ _ _ _ _ _ _ correct (fun x y => (count x).trans (count y).symm) ok

private def json :=
  Json.mkObj [("format",toJson "koto/updates/1"),("tags",toJson a.tags),
    ("turns",Json.arr (a.turns.toArray.map fun t => Json.mkObj
      [("inputs",toJson t.1),("kept",toJson t.2)])),
    ("requests",Json.arr (a.requests.toArray.map fun r => Json.mkObj
      [("token",toJson r.1.token),("generation",toJson r.1.generation),("symbols",toJson r.2)]))]

/-- Each list of labels or packets is indexed by the same finite population.
    Store only one save row per cell key and one send row per saved record. -/
def render :=
  let m := a.menu l cut
  let xs := List.finRange a.turns.length
  let needed := toJson (m.needed.map fun (q : Key) => Json.mkObj
    [("token",toJson q.token),("generation",toJson q.generation)])
  match m.solve xs with
  | none => Json.mkObj [("feasible",toJson false),("needed",needed)]
  | some e =>
    let cells := ((Target.demand cut.data.length cut.rest).filter (· < cut.data.length)).map layout.addr
    let bank := fun x => Update.key layout (a.machine p events layout x)
    let saved := (xs.map fun x => (a.kept x,bank x)).eraseDups
    let records := (xs.map fun x => (a.kept x,e.tag x)).eraseDups
    let columns := m.keys.map fun (q : Key) => Json.mkObj [
      ("token",toJson q.token),("generation",toJson q.generation),
      ("rank",toJson (Barrier.rank l cut cut.rest q)),
      ("before",toJson (xs.map (m.before q))),("packet",toJson (xs.map (e.packet q)))]
    Json.mkObj [("feasible",toJson true),("needed",needed),
      ("cells",toJson cells),("full",toJson (xs.map m.full)),
      ("columns",toJson columns),
      ("save",toJson (saved.map fun (k : Nat × List (Option Nat)) => Json.mkObj [
        ("kept",toJson k.1),("values",toJson k.2),("tag",toJson (Menu.save a.kept layout
          (a.machine p events layout) e k))])),
      ("send",toJson (records.map fun (r : Nat × Nat) => Json.mkObj [
        ("kept",toJson r.1),("tag",toJson r.2),
        ("symbols",toJson (m.keys.map fun q => Menu.send a.kept e q r))]))]

def write (checkHistory : List String → IO Unit) (bytes : ByteArray) (args : List String) :
    IO Unit := do
  let [input,historyPath,spec,path] := args |
    throw (IO.userError "expected a protocol, history, update specification and output")
  checkHistory [input,historyPath]
  let actual ← IO.FS.readBinFile spec
  unless actual == bytes do throw (IO.userError "update specification bytes differ")
  let some text := String.fromUTF8? actual | throw (IO.userError "invalid update specification")
  unless (← IO.ofExcept (ReplayJSON.parseRecords text)) == a.json do
    throw (IO.userError "update specification differs")
  Koto.Artifact.writeText path (a.render p l events cut layout).compress

end Specification
end Koto.Port.Cut.Handoff
