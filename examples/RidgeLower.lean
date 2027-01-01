import RidgeBasis

namespace Koto.Ridge
open Grove
variable {X I : Type} {s : System I} {k : I → Nat}

/-- Refinement can never split a fully occupied alphabet of the same size.
A split would allow every old label and one extra message to be named. -/
theorem tight {n : Nat} {f g : X → Fin n} (full : Function.Surjective f)
    (refine' : ∀ x y, g x = g y → f x = f y) (x y : X)
    (e : f x = f y) : g x = g y := by
  classical
  let pick (i : Fin n) := if i = f x then x else (full i).choose
  have back (i) : f (pick i) = i := by
    unfold pick
    split
    · exact (by assumption : i = f x).symm
    exact (full i).choose_spec
  have atX : pick (f x) = x := by simp [pick]
  apply Classical.byContradiction
  intro diff
  let assign : Option (Fin n) → Fin n := fun v => g ((v.map pick).getD y)
  have fresh (i) (h : g (pick i) = g y) : False := by
    have d : i = f x := (back i).symm.trans ((refine' _ _ h).trans e.symm)
    rw [d,atX] at h
    exact diff h
  apply extra (Braid.indices n) assign
  rintro (_|i) (_|j) eq
  · rfl
  · exact False.elim (fresh j eq.symm)
  · exact False.elim (fresh i eq)
  exact congrArg some ((back i).symm.trans ((refine' _ _ eq).trans (back j)))

theorem occupied {p : s.Rel} (ok : Works s (quota s k) p)
    (full : ∀ i, ∃ f : s.Val i → Fin (k i),
      Function.Surjective f ∧ ∀ x y, f x = f y ↔ p i x y) :
    Minimal s (quota s k) p := by
  refine ⟨ok,fun q w b i x y t => ?_⟩
  obtain ⟨f,sur,e⟩ := full i
  obtain ⟨g,d⟩ := (quotaLaw.mp w).2 i
  exact (d x y).mp (tight (g := g) sur
    (fun u v h => (e u v).mpr (b i u v ((d u v).mp h))) x y ((e x y).mpr t))

/-- Even constant applications can require large explicit families.
Anchors distinguish kernels in the proof. No request mentions an anchor. -/
def idle (k : I → Nat) (hidden : I → Type) : System I where
  Val i := Fin (k i) ⊕ hidden i
  test _ := demand (fun (_ : Unit) _ => ()) (fun _ _ => ()) Unit
  use _ _ _ := False

variable {hidden : I → Type}
abbrev Assignment (k : I → Nat) (hidden : I → Type) := ∀ i, hidden i → Fin (k i)

def encoding (f : Assignment k hidden) (i : I) : (idle k hidden).Val i → Fin (k i) :=
  Sum.elim id (f i)

def kernel (f : Assignment k hidden) : (idle k hidden).Rel :=
  fun i x y => encoding f i x = encoding f i y

theorem many (f : Assignment k hidden) :
    Minimal (idle k hidden) (quota _ k) (kernel f) := by
  apply occupied
  · apply quotaLaw.mpr
    refine ⟨⟨⟨fun _ => ⟨fun _ => rfl,Eq.symm,Eq.trans⟩,
      fun _ _ _ h => False.elim h⟩,?_⟩,fun i => ⟨encoding f i,fun _ _ => Iff.rfl⟩⟩
    exact fun _ _ => ⟨fun _ _ _ _ => rfl,fun _ => (),fun _ _ _ _ _ => rfl⟩
  exact fun i => ⟨encoding f i,fun x => ⟨Sum.inl x,rfl⟩,fun _ _ => Iff.rfl⟩

theorem distinct : Function.Injective (@kernel I k hidden) := by
  intro f g h
  funext i x
  have t : kernel f i (Sum.inl (f i x)) (Sum.inr x) := rfl
  rw [h] at t
  exact t

/-- An injection from all independent assignments into every sound,
contextually complete family. This counts distinct schemes, not bytes of
a symbolic description or calls to a solver for one fixed extension. -/
theorem lowerBound (family : (idle k hidden).Rel → Prop)
    (ok : ∀ p, family p → Works (idle k hidden) (quota _ k) p)
    (exact' : ∀ ban, (∃ p, Works (idle k hidden) (quota _ k) p ∧ Checks ban p) ↔
      ∃ p, family p ∧ Checks ban p) :
    ∃ embed : Assignment k hidden → {p // family p}, Function.Injective embed := by
  have keep := (essential family ok).mp exact'
  exact ⟨fun f => ⟨kernel f,keep _ (many f)⟩,
    fun _ _ e => distinct (congrArg Subtype.val e)⟩

end Koto.Ridge
