import FacetFrontier

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I H : Type} {tag : Bag T → Bag I} {view : Bag T → V}

def Sufficient (tag : Bag T → Bag I) (view : Bag T → V) (H : Type) :=
  ∃ extra : Bag T → Bag H, Merges extra ∧ Reads (augmented tag extra) view

theorem colorNecessary (m : Merges tag) (w : Sufficient tag view H) :
    Coloring tag view H := by
  obtain ⟨extra,j,h⟩ := w
  have cut (a : Critical tag view) : ∃ i, extra (one a.key) i ∧ ¬ extra a.past i := by
    apply Classical.byContradiction
    intro none
    apply a.changed
    refine (recover (overlay m j)).mp h _ a.finite _ ?_
    have same : extra a.past = extra (add a.past (one a.key)) := by
      rw [j,absorb]
      intro i u
      exact Classical.byContradiction (fun p => none ⟨i,u,p⟩)
    unfold augmented
    rw [a.silent,same]
  let color := fun a => Classical.choose (cut a)
  have witness (a) : extra (one a.key) (color a) ∧ ¬ extra a.past (color a) :=
    Classical.choose_spec (cut a)
  refine ⟨color,fun a b eq mem => (witness a).2 ?_⟩
  rw [eq]
  exact singletonTest j (fun t (e : t = b.key) => e.symm ▸ mem) _ (witness b).1

def keys (color : Critical tag view → H) : H → Bag T :=
  fun h t => ∃ a, color a = h ∧ t = a.key

theorem colored (m : Merges tag) {color : Critical tag view → H}
    (ok : ∀ a b, color a = color b → ¬ a.past b.key) :
    Reads (augmented tag (status (keys color))) view := by
  apply (recover (overlay m (fun _ _ => report))).mpr
  intro x h t eq
  apply Classical.byContradiction
  intro diff
  let a : Critical tag view :=
    ⟨x,t,h,funext fun i => congrFun eq (.inl i),diff⟩
  have e : status (keys color) x (color a) =
      status (keys color) (add x (one t)) (color a) := congrFun eq (.inr (color a))
  have pos : status (keys color) x (color a) :=
    e.symm ▸ (show status (keys color) (add x (one t)) (color a) from
      ⟨t,⟨a,rfl,rfl⟩,.inr rfl⟩)
  obtain ⟨_,⟨b,p,rfl⟩,u⟩ := pos
  exact ok a b p.symm u

/-- A normal form for arbitrary observations, including nonmonotone
answers and higher-order functions of future continuations. -/
theorem chromatic (m : Merges tag) : Sufficient tag view H ↔ Coloring tag view H := by
  refine ⟨colorNecessary m,?_⟩
  rintro ⟨c,h⟩
  exact ⟨status (keys c),fun _ _ => report,colored m h⟩

/-- One producer must remain usable at any one of many possible
future consumers. Each consumer can have its own return type. -/
def anticipates {W : Type} {R : W → Type} (tag : Bag T → Bag I)
    (query : (w : W) → Bag T → R w) (H : Type) :=
  ∃ extra : Bag T → Bag H, Merges extra ∧ ∀ w, Reads (augmented tag extra) (query w)

theorem many {W : Type} {R : W → Type} (query : (w : W) → Bag T → R w) (m : Merges tag) :
    anticipates tag query H ↔ Coloring tag (fun x w => query w x) H := by
  rw [← chromatic m]
  constructor
  · rintro ⟨extra,j,k⟩
    exact ⟨extra,j,fun p w => Classical.choose (k w) p,fun x a =>
      funext fun w => Classical.choose_spec (k w) x a⟩
  rintro ⟨extra,j,f,h⟩
  exact ⟨extra,j,fun w => ⟨fun p => f p w,fun x a => congrFun (h x a) w⟩⟩

end Koto.Facet
