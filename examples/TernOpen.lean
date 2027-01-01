import TernTwo

namespace Koto.Tern
open Braid
variable {E I J : Type}

/-- A context can preserve finite local answers and require pairs of
installations to remain independent. The hidden code stays private. -/
def Probe (P : Scope E → (I → Bool) → Prop) (l : List (E × E)) (d : List I)
    (f : I → Bool) :=
  ∃ q g, Apart q l ∧ Same d f g ∧ P q g

def Refines (P Q : Scope E → (I → Bool) → Prop) := ∀ r f, P r f → Q r f

theorem substitution {P Q : Scope E → (I → Bool) → Prop} (h : FiniteFailure Q) :
    Refines P Q ↔ ∀ l d f, Probe P l d f → Probe Q l d f := by
  constructor
  · rintro u _ _ _ ⟨q,g,a,s,t⟩
    exact ⟨q,g,a,s,u _ _ t⟩
  intro k r f p
  apply Classical.byContradiction
  intro n
  obtain ⟨l,d,b,u⟩ := h r f n
  obtain ⟨q,g,a,s,t⟩ := k l d f ⟨r,f,b,fun _ _ => rfl,p⟩
  exact u q g a s t

theorem link {A : Type} (P : A → Scope E → (I → Bool) → Prop)
    (h : ∀ a, FiniteFailure (P a)) : FiniteFailure (fun r f => ∀ a, P a r f) := by
  intro r f n
  obtain ⟨a,m⟩ := Classical.not_forall.mp n
  obtain ⟨l,d,u,v⟩ := h a r f m
  exact ⟨l,d,u,fun q g e t w => v q g e t (w a)⟩

theorem forget {P : Scope E → (Sum I J → Bool) → Prop} (h : FiniteFailure P) :
    FiniteFailure (fun r f => ∃ g, P r (Sum.elim f g)) := by
  apply hide (P := fun r f g => P r (Sum.elim f g))
  intro r f g z
  obtain ⟨l,d,t,k⟩ := h r _ z
  let left := Sum.elim (@some I) (fun _ : J => none)
  let right := Sum.elim (fun _ : I => none) (@some J)
  refine ⟨l,d.filterMap left,d.filterMap right,t,?_⟩
  intro q u v e a b
  apply k q _ e
  rintro (i|j) m
  · exact a i (List.mem_filterMap.mpr ⟨.inl i,m,rfl⟩)
  exact b j (List.mem_filterMap.mpr ⟨.inr j,m,rfl⟩)

/-- Two versions plus hidden table synthesis suffice at every width.
The same property can have no fixed presentation with n versions. -/
theorem gap (n : Nat) :
    Synthesizes Bool (@collision (Fin (n+1))) ∧
    ¬ Realizes (Fin n) (@collision (Fin (n+1))) := by
  refine ⟨(synthesis _).mpr ?_,(hierarchy n).2⟩
  intro r no
  obtain ⟨u,l,t,h⟩ := necessary (hierarchy n).1 r no
  exact ⟨separate l u,(separation _ _ _).mpr (fun i _ j _ => t i j),
    fun q z => h q ((separation _ _ _).mp z)⟩

theorem oneVersion {V : Type} [Subsingleton V] {P : Scope E → Prop}
    (p : Synthesizes V P) (r q : Scope E) : P r → P q := by
  obtain ⟨I,K,X,m,a,t⟩ := p
  intro h
  obtain ⟨f,u⟩ := (t r).mpr h
  exact (t q).mp ⟨f,fun v _ => u v (fun _ _ _ => Subsingleton.elim _ _)⟩

end Koto.Tern
