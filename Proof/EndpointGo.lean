import Proof.RoleText
import Proof.RoleSites
import Proof.Lowering

/-! The switch emitted for a Go host. Each successful edge already knows
    whether it enters a return. A noncommitting host result skips the
    address assignment and the test of the received value. -/
namespace Koto.Role.Switch
open EndpointTarget (actionTag valueTag table)
open BranchExecution (Event)

structure Exit where
  pc : Nat
  result : Option Sequence.Value

def Exit.done (d : Exit) := d.result.isSome

inductive Arm where
  | stop (v : Sequence.Value)
  | call (a : Sequence.Action) (next : Exit)
  | receive (yes no : Exit)

def exit (g : Branch.Code) (i : Nat) : Exit :=
  ⟨i,match g[i]? with | some (.ret v) => some v | _ => none⟩

def lower (g : Branch.Code) := g.map fun
  | .ret v => Arm.stop v
  | .action a j => .call a (exit g j)
  | .receive j k => .receive (exit g j) (exit g k)

def Arm.offer : Arm → Nat
  | .stop v => valueTag v
  | .call a _ => actionTag a
  | .receive .. => 7

def Arm.resume (i : Nat) (q : Poll) : Arm → Exit
  | .stop v => ⟨i,some v⟩
  | .call _ j => if q.commit then j else ⟨i,none⟩
  | .receive y n => if q.commit then (if q.bit then y else n) else ⟨i,none⟩

def poll (arms : List Arm) (q : Poll) (i : Nat) :=
  arms[i]?.map fun a => (a.offer,(a.resume i q).pc)

/-- The actual method returns progress and error even on a retry. -/
def step (arms : List Arm) (r : Branch.Reply) (i : Nat) : Option (Nat × Exit × Sequence.Observation) :=
  arms[i]?.map fun a =>
    let obs := match a with
      | .stop _ => ⟨0,.ok⟩
      | _ => r.observation
    (a.offer,a.resume i (Execution.input r),obs)

theorem poll_eq (g : Branch.Code) : poll (lower g) = target g := by
  funext q i
  rw [poll,target,EndpointTarget.fetch,lower,List.getElem?_map]
  rcases q with ⟨commit,bit⟩
  cases g[i]? with
  | none => rfl
  | some op => cases op <;> cases commit <;> cases bit <;> rfl

/-- A host-only event costs no call. Every poll, including a retry,
    performs exactly one matching call and returns the full observation. -/
inductive Calls (arms : List Arm) : Nat → List Event → Nat → Nat → Prop where
  | nil : Calls arms i [] i 0
  | host : Calls arms i es j n → Calls arms i (.host e :: es) j n
  | poll : step arms r i = some (actionTag a,d,r.observation) →
      Calls arms d.pc es j n → Calls arms i (.poll a r :: es) j (n+1)

variable {g : Branch.Code} {slots : Installed.Slots} {i j : Nat}

theorem attempt (move : Installed.next (table g) slots i (.poll a r) = some j) :
    step (lower g) r i = some (actionTag a,exit g j,r.observation) := by
  simp only [Installed.next,EndpointTarget.fetch] at move
  simp only [step,lower,List.getElem?_map]
  cases found : g[i]? with
  | none => simp [found] at move
  | some ins =>
    simp only [found,Option.map_some,Option.bind_eq_bind,Option.bind_some,guard,
      Bool.and_eq_true,beq_iff_eq] at move
    split at move
    · rename_i hit
      rw [← hit.2]
      cases move
      cases ins with
      | ret v => exact (Installed.distinct_tags v a hit.2).elim
      | action | receive =>
        cases commit : r.observation.control <;> cases bit : r.value <;>
          simp [Arm.offer,Arm.resume,exit,found,EndpointTarget.row,EndpointTarget.Row.next,
            Execution.input,commit,bit,actionTag]
    · contradiction

theorem exact_calls (run : Installed.drive (table g) slots i events = some j) :
    Calls (lower g) i events j (Execution.polls events).length := by
  induction events generalizing i with
  | nil => cases run; exact .nil
  | cons e es ih =>
    obtain ⟨k,first,rest⟩ := Option.bind_eq_some_iff.mp run
    cases e with
    | host => cases first; exact .host (ih rest)
    | poll => exact .poll (attempt first) (ih rest)

/-- The same arms supply the switch printer and this proof. -/
theorem implements (decoded : Text.read bytes = some (names,s)) (ok : check s g entries = true)
    (qs : List Poll) :
    ∃ ops next dst,
      (Text.read bytes).bind (fun (_,p) => run (source p) (.again p.start) qs) = some (ops,next) ∧
      run (poll (lower g)) 0 qs = some (ops,dst) ∧ fits g entries dst next = true ∧
      ops.length = qs.length := by
  rw [poll_eq]
  exact Text.implements decoded ok qs

end Koto.Role.Switch

namespace Koto.EndpointGo
open Role.Switch

/-- The same exit that controls the position update supplies the Boolean
    return. A blocked receive must not inspect its placeholder bit. -/
theorem reply (h : g[j]? = some (Branch.Instruction.ret v))
    (move : Installed.next (EndpointTarget.table g) slots i (.poll a r) = some j) :
    step (lower g) r i = some (EndpointTarget.actionTag a,⟨j,some v⟩,r.observation) := by
  rw [attempt move,exit,h]

def directCode (f : Sequence.Flat) : Branch.Code :=
  f.code.mapIdx (fun i a => .action a (i+1)) ++ [.ret f.value]

theorem direct_match (f : Sequence.Flat) :
    Branch.matchCode (directCode f) 0 (Branch.embed f.raise) = true := by
  suffices aux : ∀ (acts : List Sequence.Action) (i : Nat),
      (directCode f).drop i =
        acts.mapIdx (fun k a => .action a (i+k+1)) ++ [.ret f.value] →
      Branch.matchCode (directCode f) i (Branch.embed (Sequence.Flat.raise ⟨acts,f.value⟩)) = true by
    simpa [directCode] using aux f.code 0 (by simp [directCode])
  intro acts
  induction acts with
  | nil =>
    intro i h
    have atPC := congrArg List.head? h
    simp only [List.head?_drop,List.mapIdx_nil,List.nil_append,List.head?_cons] at atPC
    simp [Sequence.Flat.raise,Branch.embed,Branch.matchCode,atPC]
  | cons a rest ih =>
    intro i h
    rw [List.mapIdx_cons,List.cons_append] at h
    have atPC := congrArg List.head? h
    simp only [List.head?_drop,List.head?_cons,Nat.add_zero] at atPC
    have suffix := congrArg List.tail h
    simp only [List.tail_drop,List.tail_cons] at suffix
    simp only [Sequence.Flat.raise,List.foldr_cons,Branch.embed,Branch.matchCode,atPC,beq_self_eq_true,
      Bool.true_and]
    apply ih
    simpa [Nat.add_comm 1,Nat.add_assoc] using suffix

structure Binding where
  pkg : String
  machine : String
  host : String
  methods : Lean.Json
  resources : List String
  declarations : String

/-- The declaration string is the checked output of the host's Go formatter.
    Resolve the action keys in the original binding file independently. -/
def read (bytes : ByteArray) (names : List String) (declarations : ByteArray) : Option Binding := do
  let json ← (ReplayJSON.parse (← String.fromUTF8? bytes)).toOption
  let obj ← (ReplayJSON.record json).toOption
  let get := fun field => (obj.getObjValAs? String field).toOption
  let methods := (obj.getObjVal? "methods").toOption.getD .null
  return ⟨← get "package",← get "machine",← get "host",methods,names,← String.fromUTF8? declarations⟩

private def method (b : Binding) (a : Sequence.Action) : Option String := do
  let key ← match a with
    | .send .unit => some "send.unit"
    | .send (.bool _) => some "send.bool"
    | .recv .unit => some "recv.unit"
    | .recv .bool => some "recv.bool"
    | .close => some "close"
    | .release r => ("release." ++ ·) <$> b.resources[r.name]?
  (b.methods.getObjValAs? String key).toOption

private def returns (boolResult : Bool) (progress : String) (v : Option Sequence.Value) : String :=
  let bit := if boolResult then toString (v == some (.bool true)) ++ ", " else ""
  "return " ++ progress ++ ", " ++ bit ++ toString v.isSome ++ ", nil"

private def finish (result : Bool) (indent : String) (d : Exit) :=
  [indent ++ "s.position = " ++ toString d.pc,indent ++ returns result "progress" d.result]

private def body (b : Binding) (result : Bool) (arm : Arm) : Option (List String) := do
  if let .stop v := arm then return ["\t\t" ++ returns result "0" (some v)]
  let action := match arm with | .call a _ => a | _ => .recv .bool
  let lhs := match arm with
    | .receive .. => "value, "
    | .call (.recv .bool) _ => "_, "
    | _ => ""
  let arg := match action with | .send (.bool v) => toString v | _ => ""
  let call := "\t\t" ++ lhs ++ "progress, err := host." ++ (← method b action) ++ "(" ++ arg ++ ")"
  let wait := if result then "false, false" else "false"
  let first := [call,"\t\tif err != nil {","\t\t\treturn progress, " ++ wait ++ ", err","\t\t}"]
  match arm with
  | .stop _ => none
  | .call _ d => return first ++ finish result "\t\t" d
  | .receive y n =>
    return first ++ ["\t\tif value {"] ++ finish result "\t\t\t" y ++
      ["\t\t} else {"] ++ finish result "\t\t\t" n ++ ["\t\t}"]

/-- The direct printer folds the last stop into the switch default. Every
    reachable predecessor already carries that exact return in its exit. -/
def lines (b : Binding) (result direct : Bool) (arms : List Arm) : Option (List String) := do
  guard (arms.length ≤ 2^32)
  let (cases,last) ← if direct then do
      let some (.stop v) := arms.getLast? | none
      pure (arms.dropLast,v)
    else pure (arms,Sequence.Value.unit)
  let fields := if result then "result bool, " else ""
  let header := ["// Code generated by koto; DO NOT EDIT.", "", "package " ++ b.pkg, ""] ++
    (if b.declarations.isEmpty then [] else [b.declarations])
  let start := [
    "// " ++ b.machine ++ " owns one execution. Do not copy after use or poll concurrently.",
    "type " ++ b.machine ++ " struct{ position uint32 }", "",
    "// Step attempts one action. Results are valid only when done is true.",
    "func (s *" ++ b.machine ++ ") Step(host *" ++ b.host ++ ") (progress uint64, " ++
      fields ++ "done bool, err error) {", "\tswitch s.position {"]
  let blocks ← cases.zipIdx.mapM fun (a,i) => do
    return ("\tcase " ++ toString i ++ ":") :: (← body b result a)
  let ending := ["\t}","\t" ++ returns result "0" (some last),"}",""]
  return header ++ start ++ blocks.flatten ++ ending

/-- Keep the final empty line so joining the checked lines preserves the last newline. -/
def render (b : Binding) (result direct : Bool) (arms : List Arm) : Option ByteArray :=
  (lines b result direct arms).map fun parts => (String.intercalate "\n" parts).toUTF8

def accepts (binding : ByteArray) (names : List String) (decls : ByteArray)
    (result direct : Bool) (code : Branch.Code) (file : ByteArray) : Bool :=
  match (read binding names decls).bind (fun b => render b result direct (lower code)) with
  | some printed => decide (printed.data = file.data)
  | none => false

theorem calls (checked : accepts binding names decls result direct code file = true)
    (ran : Installed.drive (EndpointTarget.table code) slots i events = some j) :
    ∃ b arms, read binding names decls = some b ∧ render b result direct arms = some file ∧
      Calls arms i events j (Role.Execution.polls events).length := by
  unfold accepts at checked
  split at checked
  · rename_i printed h
    obtain ⟨b,hb,hr⟩ := Option.bind_eq_some_iff.mp h
    cases file
    cases printed
    simp at checked
    cases checked
    exact ⟨b,_,hb,hr,exact_calls ran⟩
  · contradiction

/-- The bound method also has a standalone reader. The host package
    and imported signatures are checked separately by the Go consumer. -/
def replay (source binding file : ByteArray) (code : Branch.Code) (args : List String) : IO UInt32 := do
  if let [image] := args then return ← EndpointImage.replay source code [image]
  let (path,keys,target) ← match args with
    | ["--check",path,keys,target] => pure (path,keys,target)
    | ["--check",path,image,keys,target] => do
      let _ ← EndpointImage.replay source code [image]
      pure (path,keys,target)
    | _ => throw <| IO.userError "usage: --check SOURCE [IMAGE] BINDING TARGET"
  EndpointImage.checkSource source path
  unless (← IO.FS.readBinFile keys) == binding do
    throw <| IO.userError "binding differs from the checked Go binding"
  unless (← IO.FS.readBinFile target) == file do
    throw <| IO.userError "target differs from the checked Go method"
  IO.println "verified source, binding and Go method"
  return 0

end Koto.EndpointGo
