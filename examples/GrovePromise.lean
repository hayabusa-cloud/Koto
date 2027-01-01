import GroveReplace

namespace Koto.Grove
variable {X Y U D Q Z T A B C F : Type}

def Under (p : Port X Y U D) (admit : Q → X → Prop) (g : Q → X → Y) :=
  ∃ k : Plan p Q, ∀ q x, admit q x → p.play k.body x (k.reply (p.ask x) q) = g q x

/-- A single completion for the whole tree is both necessary and sufficient.
Independent completions for the children can be incompatible. -/
theorem completion [Inhabited B] [Inhabited F] {l : Port X Y A B} {r : Port Z T C F}
    {u : A → C → U} {a : Q → X × Z → Prop} {g : Q → X × Z → Y × T} :
    Under (join l r u D) a g ↔ ∃ h, (∀ q w, a q w → h q w = g q w) ∧
      Capacity (join l r u D).ask h D ∧ Cross l.ask r.ask h ∧
      Can l (west h) ∧ Can r (east h) := by
  constructor
  · rintro ⟨k,b⟩
    exact ⟨_,b,cut.mp ⟨k,fun _ _ => rfl⟩⟩
  rintro ⟨h,w,v⟩
  obtain ⟨k,e⟩ := cut.mpr v
  exact ⟨k,fun q x i => (e q x).trans (w q x i)⟩

/-- Arbitrary diagonal promises. The ideal child can ask the sibling for
its copy of the index. The actual fork sees only constant bids. -/
def blind (X Y B : Type) :=
  join (leaf (fun _ : X => ()) Y B) (leaf (fun _ : X => ()) Unit Unit)
    (fun _ _ => ()) (X → Y)

def want (q : X → Y) (w : X × X) := (q w.1,())

def diagonal (_ : X → Y) (w : X × X) := w.1 = w.2

theorem separate (X Y : Type) :
    Capacity (blind X Y Y).ask (want (Y := Y)) (X → Y) ∧
    Cross (fun _ : X => ()) (fun _ : X => ()) (want (Y := Y)) ∧
    Under (leaf (fun _ : X => ()) Y Y) (fun i x => x = i.2) (west want) ∧
    Can (leaf (fun _ : X => ()) Unit Unit) (east (want (Y := Y))) := by
  refine ⟨⟨fun _ q => q,fun x _ _ e => congrArg (fun q => want q x) e⟩,
    ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,
    ⟨⟨fun _ i => i.1 i.2,fun _ y => y⟩,?_⟩,⟨⟨fun _ _ => (),fun _ _ => ()⟩,fun _ _ => rfl⟩⟩
  rintro ⟨q,z⟩ x (h : x = z)
  subst x
  rfl

theorem diagonalLaw : Under (blind X Y B) diagonal want ↔
    ∃ enc : (X → Y) → B, ∃ dec : B → X → Y, ∀ q, dec (enc q) = q := by
  constructor
  · rintro ⟨k,w⟩
    exact ⟨fun q => (k.body.2.2 () () (k.reply () q)).1,fun b x => k.body.1 x b,
      fun q => funext fun x => congrArg Prod.fst (w q (x,x) rfl)⟩
  rintro ⟨enc,dec,v⟩
  refine ⟨⟨fun _ q => q,fun x b => dec b x,fun _ _ => (),fun _ _ q => (enc q,())⟩,?_⟩
  intro q x _
  simp only [blind,join,leaf,want,v]

/-- A fixed-point-free change at every coordinate defeats any alleged
decoder when commands themselves index the coordinates. -/
theorem diagonalGap (turn : Y → Y) (diff : ∀ y, turn y ≠ y) :
    ¬Under (blind Y Y Y) diagonal want := by
  intro h
  obtain ⟨e,d,v⟩ := diagonalLaw.mp h
  let q := fun y => turn (d y y)
  exact diff (d (e q) (e q)) (congrFun (v q) (e q)).symm

end Koto.Grove
