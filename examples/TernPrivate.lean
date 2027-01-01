import TernHide

namespace Koto.Tern
variable {E I V K X : Type}

noncomputable def separate (l : List E) (u : E → V) : List (E × E) := by
  classical
  exact (l.flatMap fun a => l.map fun b => (a,b)).filter fun p => decide (u p.1 ≠ u p.2)

theorem separation (l : List E) (u : E → V) (r : Scope E) :
    Apart r (separate l u) ↔ Consistent r l u := by
  classical
  constructor
  · intro h a i b j t
    exact Classical.byContradiction fun n =>
      h (a,b) (List.mem_filter.mpr ⟨List.mem_flatMap.mpr
        ⟨a,i,List.mem_map.mpr ⟨b,j,rfl⟩⟩,decide_eq_true n⟩) t
  intro h p v e
  obtain ⟨s,d⟩ := List.mem_filter.mp v
  obtain ⟨a,i,m⟩ := List.mem_flatMap.mp s
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp m
  exact of_decide_eq_true d (h a i b j e)

/-- Each local answer is a constant or one private Boolean table entry.
Sharing an entry between different calls expresses a uniform decision. -/
abbrev Form (I V K : Type) := V → K → Sum Bool I
def fill (a : Form I V K) (f : I → Bool) (v : V) (k : K) :=
  Sum.elim id f (a v k)

namespace Machine
variable (m : Machine E K X) (a : Form I V K)

theorem support (f : I → Bool) (u : E → V) {x l}
    (p : m.Path (fun e => fill a f (u e)) x l) :
    ∃ d, ∀ v g, Same l u v → Same d f g →
      m.Path (fun e => fill a g (v e)) x l := by
  induction p with
  | beginAt x h => exact ⟨[],fun _ _ _ _ => .beginAt x h⟩
  | ask _ e k h ih =>
    obtain ⟨d,s⟩ := ih
    let extra := Sum.elim (fun _ => d) (fun i => i::d) (a (u e) k)
    refine ⟨extra,?_⟩
    intro v g t w
    have eq : fill a f (u e) k = fill a g (v e) k ∧ Same d f g := by
      rw [← t _ List.mem_cons_self]
      unfold fill
      unfold extra at w
      cases b : a (u e) k with
      | inl => rw [b] at w; exact ⟨rfl,w⟩
      | inr i =>
        rw [b] at w
        exact ⟨w i List.mem_cons_self,fun j m => w j (.tail i m)⟩
    exact .ask (s v g (fun i j => t i (.tail _ j)) eq.2) e k (by rw [← eq.1]; exact h)

theorem refute : FiniteFailure (fun r f => m.Allows (fill a f) r) := by
  classical
  intro r f n
  obtain ⟨u,g⟩ := Classical.not_forall.mp n
  obtain ⟨ok,g⟩ := Classical.not_imp.mp g
  obtain ⟨x,t⟩ := Classical.not_forall.mp g
  obtain ⟨l,p⟩ := Classical.not_forall.mp t
  obtain ⟨h,b⟩ := Classical.not_imp.mp p
  obtain ⟨d,w⟩ := m.support a f u h
  refine ⟨separate l u,d,(separation l u r).mpr (fun i _ j _ => ok i j),?_⟩
  intro q c eq s y
  obtain ⟨v,z,j⟩ := (extend q l u).mp ((separation _ _ _).mp eq)
  exact b (y v z x l (w v c j s))

theorem project : Closed (fun r => ∃ f, m.Allows (fill a f) r) :=
  eliminate (m.refute a)

end Machine

def Synthesizes (V : Type) (P : Scope E → Prop) :=
  ∃ (I K X : Type) (m : Machine E K X) (a : Form I V K),
    ∀ r, (∃ f, m.Allows (fill a f) r) ↔ P r

theorem upper {P : Scope E → Prop} (h : Synthesizes V P) : Closed P := by
  obtain ⟨I,K,X,m,a,t⟩ := h
  rw [← show (fun r => ∃ f, m.Allows (fill a f) r) = P from
    funext fun r => propext (t r)]
  exact m.project a

end Koto.Tern
