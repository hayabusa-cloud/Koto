/-! The compiler reads the output after the replay process exits. Report
    buffered write errors while that process can still reject the result. -/
namespace Koto.Artifact

def writeAndFlush (file : IO.FS.Handle) (bytes : ByteArray) : IO Unit := do
  file.write bytes
  file.flush

/-- A saved certificate can be run without the compiler's private directory.
    Create the output exclusively so a link to any input, including one
    reached through a manifest, cannot replace it during replay. -/
def writeBytes (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  writeAndFlush (← IO.FS.Handle.mk path .writeNew) bytes

def writeText (path : System.FilePath) (text : String) : IO Unit :=
  writeBytes path text.toUTF8

end Koto.Artifact
