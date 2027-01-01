import GroveInfer
import LoomCompact

/-! Local-to-global coarsening on arbitrary populations. No finite cover of
the observations, requests, participants or implementations is needed. -/
namespace Koto.Grove
variable {X Q R Y D I : Type}

def Finitary (t : Test X) := ∀ s : X → Prop,
  (∀ xs : List X, (∀ x ∈ xs, s x) → t.ok (fun x => x ∈ xs)) → t.ok s

/-- Each test of an encoder inspects two requests. Project a finite list of
such tests to its inputs and obtain one simultaneous finite witness. -/
theorem finiteCommands (r : Q → X → R) (g : Q → X → Y)
    (menu : Braid.Cover D) : Finitary (demand r g D) := by
  intro s sat
  constructor
  · intro x y a b
    have h := sat [x,y] (by simp [a,b])
    exact h.1 x y (by simp) (by simp)
  let test : Option (X × Q × Q) → (Q → D) → Prop
    | none,_ => True
    | some (x,q,t),e => s x → e q = e t → g q x = g t x
  have localTest : ∀ v, Loom.Local (test v) := by
    rintro (_|⟨x,q,t⟩)
    · exact ⟨[],fun _ _ _ _ => trivial⟩
    refine ⟨[q,t],fun a b eq h v k => h v ?_⟩
    rw [eq q (by simp),eq t (by simp),k]
  have h := Loom.compact test localTest (fun _ => menu.items)
    (fun _ => ⟨none,fun _ _ => menu.full _⟩)
  suffices ok : ∀ vs : List (Option (X × Q × Q)), ∃ e, ∀ v ∈ vs, test v e by
    obtain ⟨e,w⟩ := h.mpr ok
    exact ⟨e,fun x a q t => w (some (x,q,t)) a⟩
  classical
  intro vs
  let xs := (vs.filterMap (fun v => v.map Prod.fst)).filter (fun x => decide (s x))
  have sub : ∀ x ∈ xs, s x := by
    intro x a
    have v := (List.mem_filter.mp a).2
    exact of_decide_eq_true v
  obtain ⟨e,w⟩ := (sat xs sub).2
  refine ⟨e,?_⟩
  rintro (_|⟨x,q,t⟩) hx
  · trivial
  intro a
  exact w x (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨some (x,q,t),hx,rfl⟩,
    decide_eq_true a⟩) q t

namespace System
variable (s : System I)

/-- The upper bound must preserve *all* identifications of both schemes. -/
def Compatible := (∃ p, s.Legal p) ∧
  ∀ p q, s.Legal p → s.Legal q → ∃ u, s.Legal u ∧ s.Le p u ∧ s.Le q u

theorem collect (h : s.Compatible) (i : I) (x : s.Val i) (ys : List (s.Val i))
    (w : ∀ y ∈ ys, s.possible i x y) :
    ∃ p, s.Legal p ∧ ∀ y ∈ ys, p i x y := by
  induction ys with
  | nil =>
    obtain ⟨p,v⟩ := h.1
    exact ⟨p,v,by simp⟩
  | cons y ys ih =>
    obtain ⟨p,v,a⟩ := ih fun z t => w z (List.mem_cons_of_mem y t)
    obtain ⟨q,b,t⟩ := (s.exactPair i x y).mp (w y List.mem_cons_self)
    obtain ⟨u,c,l,r⟩ := h.2 p q v b
    refine ⟨u,c,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|g
    · exact r _ _ _ t
    exact l _ _ _ (a z g)

theorem directed (fin : ∀ i, Finitary (s.test i)) :
    (∃ p, s.Greatest p) ↔ s.Compatible := by
  constructor
  · rintro ⟨p,h,w⟩
    exact ⟨⟨p,h⟩,fun _ _ a b => ⟨p,h,w _ a,w _ b⟩⟩
  intro h
  apply s.principal.mpr
  refine ⟨⟨fun i => ⟨?_,?_,?_⟩,?_⟩,?_⟩
  · obtain ⟨p,c⟩ := h.1
    exact fun x => s.maximal c i x x ((c.1.eqv i).refl x)
  · intro x y a
    obtain ⟨p,c,w⟩ := (s.exactPair i x y).mp a
    exact s.maximal c i y x ((c.1.eqv i).symm w)
  · intro x y z a b
    obtain ⟨p,c,w⟩ := (s.exactPair i x y).mp a
    obtain ⟨q,d,v⟩ := (s.exactPair i y z).mp b
    obtain ⟨u,k,l,r⟩ := h.2 p q c d
    exact s.maximal k i x z ((k.1.eqv i).trans (l _ _ _ w) (r _ _ _ v))
  · intro i j f use x y a
    obtain ⟨p,c,w⟩ := (s.exactPair i x y).mp a
    exact s.maximal c j _ _ (c.1.lift i j f use x y w)
  intro i x
  apply fin i
  intro ys w
  obtain ⟨p,c,v⟩ := s.collect h i x ys w
  exact (s.test i).shrink (c.2 i x) v

end System
end Koto.Grove
