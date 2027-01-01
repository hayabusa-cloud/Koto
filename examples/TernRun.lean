import LoomCompact

/-! Local programs receive keys, never the global state. The same
installation name may be consulted again after any number of steps. -/
namespace Koto.Tern
variable {E K X V : Type}

structure Scope (E : Type) where
  tie : E → E → Prop
  law : Equivalence tie

def Respects (r : Scope E) (u : E → V) :=
  ∀ a b, r.tie a b → u a = u b

def Same (l : List E) (u v : E → V) := ∀ i ∈ l, u i = v i

def Consistent (r : Scope E) (l : List E) (u : E → V) :=
  ∀ a ∈ l, ∀ b ∈ l, r.tie a b → u a = u b

theorem extend (r : Scope E) (l : List E) (u : E → V) :
    Consistent r l u ↔ ∃ v, Respects r v ∧ Same l u v := by
  classical
  constructor
  · intro h
    let seen := fun a => ∃ b ∈ l, r.tie a b
    let pick := fun a => if t : seen a then t.choose else a
    -- Outside the sample use a class representative as well.
    let sel := fun (p : E → Prop) (h : ∃ b, p b) => Classical.choose h
    let rep := fun a => sel (r.tie a) ⟨a,r.law.refl a⟩
    have fixed (a b) (e : r.tie a b) : rep a = rep b := by
      have f : r.tie a = r.tie b := funext fun i => propext
        ⟨r.law.trans (r.law.symm e),r.law.trans e⟩
      unfold rep
      congr 1
    refine ⟨fun a => u (pick (rep a)),fun a b e => congrArg (fun t => u (pick t)) (fixed a b e),?_⟩
    intro a m
    have g : r.tie a (rep a) := Classical.choose_spec (show ∃ b, r.tie a b from ⟨a,r.law.refl a⟩)
    have v : seen (rep a) := ⟨a,m,r.law.symm g⟩
    simp only [pick,dite_eq_left v]
    exact h a m _ v.choose_spec.1 (r.law.trans g v.choose_spec.2)
  rintro ⟨v,c,h⟩ a i b j e
  exact (h a i).trans ((c a b e).trans (h b j).symm)

structure Machine (E K X : Type) where
  root : X → Prop
  step : X → E → K → Bool → X → Prop
  bad : X → Prop

namespace Machine
variable (m : Machine E K X)

inductive Path (f : E → K → Bool) : X → List E → Prop where
  | beginAt (x) (h : m.root x) : Path f x []
  | ask {x y l} (t : Path f x l) (e : E) (k : K)
      (h : m.step x e k (f e k) y) : Path f y (e::l)

def Safe (f : E → K → Bool) := ∀ x l, m.Path f x l → ¬m.bad x

def Allows (c : V → K → Bool) (r : Scope E) :=
  ∀ u, Respects r u → m.Safe (fun e => c (u e))

theorem replay {f g : E → K → Bool} {x l}
    (h : m.Path f x l) (eq : Same l f g) : m.Path g x l := by
  induction h with
  | beginAt x h => exact .beginAt x h
  | ask _ e k h ih =>
    apply Path.ask (ih fun i t => eq i (.tail _ t)) e k
    rw [← eq e List.mem_cons_self]
    exact h

theorem finiteFailure (c : V → K → Bool) (r : Scope E) (n : ¬m.Allows c r) :
    ∃ (u : E → V) (l : List E), Respects r u ∧
      ∀ q, Consistent q l u → ¬m.Allows c q := by
  classical
  unfold Allows Safe at n
  obtain ⟨u,g⟩ := Classical.not_forall.mp n
  obtain ⟨a,g⟩ := Classical.not_imp.mp g
  obtain ⟨x,b⟩ := Classical.not_forall.mp g
  obtain ⟨l,b⟩ := Classical.not_forall.mp b
  obtain ⟨p,d⟩ := Classical.not_imp.mp b
  refine ⟨u,l,a,?_⟩
  intro q t h
  obtain ⟨v,j,e⟩ := (extend q l u).mp t
  exact d (h v j x l (m.replay p (fun i k => congrArg c (e i k))))

end Machine
end Koto.Tern
