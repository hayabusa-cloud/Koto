import Proof.UtilityBytes

/-- Inspect the import count and ordered call indices of each supplied module. -/
def main (paths : List String) : IO UInt32 := do
  if paths.isEmpty then throw <| IO.userError "supply at least one utility .wasm file"
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    IO.println (Lean.toJson (Koto.UtilityBytes.read bytes)).compress
  return 0
