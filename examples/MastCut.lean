import Init

/-! A cut has two observers. The environment returns a single answer
to a region after seeing its report. Characterize both alphabets without
assuming a decoder, a monoid, or even finite inputs. -/
namespace Koto.MastCut

structure Task (X E Y O : Type) where
  away : X → E → O
  here : X → E → Y

variable {X E Y O U D : Type} (f : Task X E Y O) (u : X → U)

def Out := ∀ x x', u x = u x' → f.away x = f.away x'

def In (d : U → E → D) :=
  ∀ x e e', d (u x) e = d (u x) e' → f.here x e = f.here x e'

/-- A reply must distinguish the whole function on the fiber, even
if each particular input observes just one component of that function. -/
def residual (a : U) (e : E) (x : { t // u t = a }) := f.here x.val e

def Image (a : U) :=
  { v : { t // u t = a } → Y // ∃ e, residual f u a e = v }

def Capacity (D : Type) :=
  ∀ a : U, ∃ enc : Image f u a → D, Function.Injective enc

def Fits (D : Type) := Out f u ∧ Capacity f u D

theorem lower (d : U → E → D) (ok : In f u d) : Capacity f u D := by
  intro a
  refine ⟨fun v => d a v.property.choose,?_⟩
  intro p q h
  apply Subtype.ext
  rw [← p.property.choose_spec,← q.property.choose_spec]
  funext x
  exact ok x.val _ _ (by rw [x.property]; exact h)

theorem synth : Capacity f u D ↔ ∃ d : U → E → D, In f u d := by
  refine ⟨?_,fun ⟨d,h⟩ => lower f u d h⟩
  intro fits
  refine ⟨fun a e => (fits a).choose ⟨residual f u a e,e,rfl⟩,?_⟩
  intro x e e' h
  have eq := (fits (u x)).choose_spec h
  exact congrFun (congrArg Subtype.val eq) ⟨x,rfl⟩

/-- Factor through a key, with an explicit default for unreachable keys. -/
theorem factor {A B C : Type} (key : A → B) (val : A → C) (seed : A)
    (eq : ∀ a b, key a = key b → val a = val b) :
    ∃ h : B → C, ∀ a, h (key a) = val a := by
  classical
  let pick (b : B) := if m : ∃ a, key a = b then m.choose else seed
  refine ⟨fun b => val (pick b),fun a => eq _ _ ?_⟩
  have m : ∃ t, key t = key a := ⟨a,rfl⟩
  simp only [pick,dite_eq_left m]
  exact m.choose_spec

/-- More information going up may buy a smaller return alphabet. -/
theorem refineReply (seed : X) {V : Type} (v : X → V)
    (h : ∀ x y, v x = v y → u x = u y) (cap : Capacity f u D) :
    Capacity f v D := by
  obtain ⟨d,ok⟩ := (synth f u).mp cap
  obtain ⟨proj,inv⟩ := factor v u seed h
  apply lower f v (fun a => d (proj a))
  intro x e e' t
  exact ok x _ _ (by simpa only [inv] using t)

def Canonical (x : X) := f.away x

theorem principal (seed : X) :
    Out f u ↔ ∃ decode : U → E → O, ∀ x, decode (u x) = Canonical f x :=
  ⟨fun h => factor u f.away seed h, fun ⟨decode,ok⟩ x z eq =>
    (ok x).symm.trans ((congrArg decode eq).trans (ok z))⟩

/-- Reading one coordinate of an external vector. With no distinction
sent up, the reply recovers the entire vector. Sending the coordinate
itself makes a single scalar reply sufficient. -/
def lookup (I B : Type) : Task I (I → B) B Unit :=
  ⟨fun _ _ => (),fun i e => e i⟩

theorem vector {I B : Type} (d : Unit → (I → B) → D)
    (ok : In (lookup I B) (fun _ => ()) d) : Function.Injective (d ()) :=
  fun _ _ h => funext fun i => ok i _ _ h

theorem scalar (I B : Type) : Fits (lookup I B) id B :=
  ⟨fun _ _ _ => rfl,lower _ _ (fun i e => e i) (fun _ _ _ h => h)⟩

end Koto.MastCut
