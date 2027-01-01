import Proof.KernelConversion

/-! A worker may carry more private information than its interface exposes.
    Pull predicates back along decoding. In particular, no operation may
    branch on the extra fields or use them to select a recursive entry. -/
namespace Koto.Kernel

structure Layout (V U : Type) where
  encode : V → U
  decode : U → V
  roundtrip : ∀ x, decode (encode x) = x

namespace Layout
open Relational

variable {V U W : Type} (L : Layout V U)

def same (V : Type) : Layout V V := ⟨id,id,fun _ => rfl⟩
def relates (x : V) (y : U) := x = L.decode y
def sort (A : SortOf V) : SortOf U := fun v => A (L.decode v)

def image : Image V U :=
  ⟨L.relates,L.sort,by
    intro A y
    exact ⟨fun a => ⟨_,a,rfl⟩,by rintro ⟨_,a,rfl⟩; exact a⟩⟩

def port := L.image.port
def signature := L.image.signature
def conversion : Conversion V U := ⟨L.encode,L.decode⟩
def gate (g : Gate V W) : Gate U W :=
  ⟨g.extendsTo,fun w o a v => g.permits w o (L.decode a) (L.decode v)⟩

theorem gates (g : Gate V W) : Gates L.relates g (L.gate g) :=
  ⟨rfl,by rintro _ _ _ _ _ _ rfl rfl; rfl⟩

variable {I : Interface V} {g : Gate V W}

theorem valid (law : g.Valid I ambient) : (L.gate g).Valid (L.signature I) ambient :=
  L.image.valid (fun y => ⟨L.decode y,rfl⟩) (L.gates g) law

theorem has (h : Has Γ a A) (rel : Atoms L.relates a b) :
    Has (Γ.map L.sort) b (L.sort A) :=
  L.image.has h rel

theorem typed (h : Typed I Γ d s p A t) (rel : Terms L.relates p q) :
    Typed (L.signature I) (Γ.map L.sort) d s q (L.sort A) t :=
  L.image.typed h rel

theorem arm (h : Arm I A cut Z B Γ s c) (rel : Arms L.relates c e) :
    Arm (L.signature I) (L.sort A) cut (L.port Z) (L.port B) (Γ.map L.sort) s e :=
  L.image.arm h rel

/-- A cyclic entry still exposes the very same first transfer. -/
theorem offer (seen : Offer p a ks) (rel : Terms L.relates p q) :
    ∃ js, Offer q a js :=
  L.image.offer seen rel

theorem entry (h : Entry word s t p) (rel : Terms L.relates p q) :
    Entry word s t q :=
  L.image.entry h rel

theorem guarded {P : Program V} (h : Guarded word I P) (env : Programs L.relates P Q) :
    Guarded word (L.signature I) Q :=
  L.image.guarded h env

variable {X : Type} (M : Layout V X)

/-- Convert the values in a saved computation without running it. Old
    callbacks take arguments in the old layout, even after another move. -/
def convert (u : U) := M.encode (L.decode u)

theorem converts (r : L.relates x y) : M.relates x (L.convert M y) :=
  Eq.trans r (M.roundtrip _).symm

def between : Conversion U X := ⟨L.convert M,M.convert L⟩

theorem respects : (L.between M).Respects L.relates M.relates :=
  ⟨L.converts M,M.converts L⟩

def atom := (L.between M).atom
def term := (L.between M).term
def clause := (L.between M).clause
def stack := (L.between M).stack

theorem atoms (r : Atoms L.relates a b) : Atoms M.relates a (L.atom M b) :=
  (L.respects M).atoms r

theorem terms (r : Terms L.relates p q) : Terms M.relates p (L.term M q) :=
  (L.respects M).terms r

theorem arms (r : Arms L.relates c e) : Arms M.relates c (L.clause M e) :=
  (L.respects M).arms r

theorem frames (r : Frames L.relates ks js) : Frames M.relates ks (L.stack M js) :=
  (L.respects M).frames r

/-- Fresh entries are always compiled from the original program. -/
def program (P : Program V) := L.conversion.program P

theorem programs (P : Program V) : Programs L.relates P (L.program P) :=
  ((same V).respects L).programs (Programs.diagonal P)

theorem compile_guarded {P : Program V} (h : Guarded word I P) :
    Guarded word (L.signature I) (L.program P) := L.guarded h (L.programs P)

def decodeLabel (l : Label U W) := L.conversion.decodeLabel l

theorem history (ls : List (Label U W)) : History L.relates (ls.map L.decodeLabel) ls :=
  L.conversion.history (fun _ => rfl) ls

/-- A checked source is the only typing input. Target answers need not be
    canonical encodings. Both executions reject, or both residuals have
    typed frontiers with equal readouts, clocks and physical ledgers. -/
theorem sound {P : Program V} (check : Guarded word I P) (law : g.Valid I world)
    (ok : Safe I world slots loans initial Z ⟨.active p,t,h⟩) (ls : List (Label U W)) :
    let x : Node V W := ⟨.active p,t,h⟩
    let y : Node U W := ⟨.active ((same V).term L p),t,h⟩
    let hs := ls.map L.decodeLabel
    (execute P g loans x hs = none ∧ execute (L.program P) (L.gate g) loans y ls = none) ∨
    ∃ u v, Run P g loans x hs u ∧ Run (L.program P) (L.gate g) loans y ls v ∧
      Safe I world slots loans initial Z u ∧
      Safe (L.signature I) world slots loans initial (L.port Z) v ∧
      Frontier P g loans Z u ∧ Frontier (L.program P) (L.gate g) loans (L.port Z) v ∧
      read P id u = read (L.program P) L.decode v :=
  L.image.sound (out := id) (showU := L.decode)
    (L.programs P) (L.gates g) (fun _ _ r => r) check law ok
    ((same V).terms L (Relational.diagonal p)) (L.history ls)

end Layout
end Koto.Kernel
