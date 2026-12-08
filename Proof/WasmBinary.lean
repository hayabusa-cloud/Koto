import Std

/-! Binary fields shared by the WebAssembly emitters. -/
namespace Koto.WasmBinary

def uleb (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else (128 + n % 128).toUInt8 :: uleb (n / 128)
termination_by n

def sized (bytes : List UInt8) := uleb bytes.length ++ bytes

def sectionBytes (id : UInt8) (payload : List UInt8) := id :: sized payload

def name (s : String) := sized s.toUTF8.data.toList

end Koto.WasmBinary
