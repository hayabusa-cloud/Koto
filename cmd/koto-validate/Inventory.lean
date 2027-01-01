import Proof.Audit
import Lean.Elab.Import
import Lean.Util.SCC

open Lean

-- Read example dependencies with the same header parser as the compiler.
private def exampleOrder : IO (List String) := do
  let mut graph : Std.HashMap String (List String) := {}
  for entry in ← System.FilePath.readDir "examples" do
    let path := entry.path
    unless path.extension == some "lean" do continue
    let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile path) path.toString
    if messages.hasErrors then
      throw <| IO.userError s!"invalid import header in {path}"
    graph := graph.insert path.fileStem.get! (imports.toList.map (·.module.toString))
  let dependencies := fun name => graph[name]!.filter graph.contains
  let components := SCC.scc graph.keys.mergeSort dependencies
  for component in components do
    match component with
    | [name] => unless (dependencies name).contains name do continue
    | _ => pure ()
    throw <| IO.userError s!"cyclic example imports: {component}"
  return components.flatten

-- The audit inspects imported declarations. Check its reach against the
-- distribution each time, even when Lake reuses the compiled audit.
run_elab do
  let modules := (← getEnv).header.moduleNames
  unless modules.contains `Proof do
    throwError "Proof.Audit does not import Proof"
  for path in ← System.FilePath.walkDir "Proof" do
    if path.extension == some "lean" then
      unless path.components.length == 2 do
        throwError "{path} is outside the embedded Proof/*.lean library"
      unless modules.contains (.str `Proof path.fileStem.get!) do
        throwError "Proof.Audit does not import {path}"
  IO.println (toJson (← exampleOrder)).compress
