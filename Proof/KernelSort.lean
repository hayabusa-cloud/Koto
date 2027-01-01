import Proof.KernelAdequacy

/-! Moving a type through a relation. An implementation can store less
    than the source provided each target operand has a source witness.
    A sort may use a simpler, extensionally equal implementation. -/
namespace Koto.Kernel

structure Image (V U : Type) where
  relates : V → U → Prop
  sort : SortOf V → SortOf U
  mem : ∀ A y, sort A y ↔ ∃ x, A x ∧ relates x y

namespace Image
open Relational
variable {V U W : Type} (L : Image V U) {I : Interface V} {g : Gate V W} {f : Gate U W}

def direct (R : V → U → Prop) : Image V U :=
  ⟨R,fun A y => ∃ x, A x ∧ R x y,fun _ _ => Iff.rfl⟩

def port (Z : Port V) : Port U := ⟨Z.effects,L.sort Z.result,Z.finish⟩

def signature (I : Interface V) : Interface U where
  input o := L.sort (I.input o)
  answer o := L.sort (I.answer o)
  fn i := let f := I.fn i
          ⟨L.sort f.input,f.start,f.effects,L.sort f.result,f.finish⟩
  region h := ⟨L.port (I.region h).inside,L.port (I.region h).outside⟩
  eval t := L.sort (I.eval t)
  reply a := L.sort (I.reply a)

theorem offer (seen : Offer p a ks) (rel : Terms L.relates p q) :
    ∃ js, Offer q a js := by
  induction seen generalizing q with
  | action => cases rel; exact ⟨_,.action⟩
  | bind _ ih =>
    cases rel with
    | bind r _ => obtain ⟨_,h⟩ := ih r; exact ⟨_,.bind h⟩
  | handle _ ih =>
    cases rel with
    | handle r => obtain ⟨_,h⟩ := ih r; exact ⟨_,.handle h⟩

theorem entry (h : Entry word s t p) (rel : Terms L.relates p q) :
    Entry word s t q := by
  cases h with
  | same => exact .same
  | turn first seen => obtain ⟨_,next⟩ := L.offer seen rel; exact .turn first next

end Image
end Koto.Kernel
