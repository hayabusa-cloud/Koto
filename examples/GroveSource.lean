import GroveTables

namespace Koto.Grove

/-- A participant can name a world field, branch on a value and read the
late event. A field name has no endpoint, wire format or schedule. -/
inductive Term (I V Q : Type) : Type → Type 1 where
  | pure {Y} : Y → Term I V Q Y
  | field : I → Term I V Q V
  | event : Term I V Q Q
  | bind {A Y} : Term I V Q A → (A → Term I V Q Y) → Term I V Q Y

variable {I V Q Y X Z R A U D : Type}

def eval (q : Q) (w : I → V) : {Y : Type} → Term I V Q Y → Y
  | _, .pure y => y
  | _, .field i => w i
  | _, .event => q
  | _, .bind t k => eval q w (k (eval q w t))

def meaning (terms : I → Term I V Q Y) (q : Q) (w : I → V) :=
  fun i => eval q w (terms i)

/-- Addressing an arbitrary mixed product by world field names. -/
structure Layout (I V X : Type) where
  place : (I → V) → X
  world : X → (I → V)
  recover : ∀ w, world (place w) = w
  cover : ∀ x, place (world x) = x

def lowerTerm (input : Layout I V X) (output : Layout I Y Z) (terms : I → Term I V Q Y)
    (q : Q) (x : X) := output.place (meaning terms q (input.world x))

theorem localResult {p : Port X Z U D} {input : Layout I V X} {output : Layout I Y Z}
    {terms : I → Term I V Q Y} {k : Plan p Q}
    (ok : Works (lowerTerm input output terms) k) (q : Q) (w : I → V) :
    let x := input.place w
    output.world (p.play k.body x (k.reply (p.ask x) q)) = meaning terms q w := by
  simp only [ok q,lowerTerm,input.recover,output.recover]

/-- The exterior determines a compulsory quotient. Splitting it can reduce
the return alphabet. This constraint is on a whole block of inputs. -/
def signature (r : Q → X → R) (x : X) := fun q => r q x

def Block (r : Q → X → R) (g : Q → X → Y) (D : Type) (S : X → Prop) :=
  (∀ x y, S x → S y → signature r x = signature r y) ∧
  ∃ code : Q → D, ∀ x, S x → ∀ q t, code q = code t → g q x = g t x

theorem blocks [Inhabited R] [Inhabited Y] {a : X → U} {r : Q → X → R}
    {g : Q → X → Y} : Supports (leaf a Y D) r g ↔
      ∀ u, Block r g D (fun x => a x = u) := by
  rw [Supports,leafLaw]
  constructor
  · rintro ⟨⟨f,w⟩,e,h⟩ u
    constructor
    · intro x y hx hy
      exact funext fun q => (w q x).symm.trans
        ((congrArg (fun b => f b q) (hx.trans hy.symm)).trans (w q y))
    · exact ⟨e u,fun x hx q t eq => h x q t (hx.symm ▸ eq)⟩
  intro h
  obtain ⟨rep,w⟩ := sectionExists a
  refine ⟨⟨fun b q => ((rep b).map (r q)).getD default,fun q x => ?_⟩,
    ⟨fun b => (h b).2.choose,fun x => (h (a x)).2.choose_spec x rfl⟩⟩
  obtain ⟨y,k,v⟩ := w x
  change ((rep (a x)).map (r q)).getD default = _
  rw [k]
  exact congrFun ((h (a x)).1 y x v rfl) q

theorem least [Inhabited Y] {a : X → U} {r : Q → X → R} {g : Q → X → Y}
    (fit : Capacity (signature r) g D) (h : Supports (leaf a Y D) r g) :
    Supports (leaf (signature r) Y D) r g ∧ Recover (signature r) a := by
  obtain ⟨f,w⟩ := h.1
  exact ⟨⟨⟨fun b => b,fun _ _ => rfl⟩,leafLaw.mpr fit⟩,f,fun x => funext fun q => w q x⟩

/-- If the bid is allowed to index the return code, one Y suffices for
an arbitrary late table. Any bid-independent code must carry that table. -/
theorem conditional (X Y : Type) :
    Can (leaf (id : X → X) Y Y) (fun q : X → Y => q) ∧
    ∀ (enc : (X → Y) → D), Enough (fun _ : X => ()) (fun q : X → Y => q)
      (fun _ => enc) → ∀ q t, enc q = enc t → q = t :=
  ⟨⟨⟨fun x q => q x,fun _ y => y⟩,fun _ _ => rfl⟩,
    fun _ h q t eq => funext fun x => h x q t eq⟩

end Koto.Grove
