import TernGraph
import BraidTable

namespace Koto.Tern
variable {E V K S : Type}

/-- Versions can be chosen online. Only actual calls bind names. -/
def Coherent (r : Scope E) (l : List (E × V)) :=
  ∀ p ∈ l, ∀ q ∈ l, r.tie p.1 q.1 → p.2 = q.2

def Agrees (u : E → V) (l : List (E × V)) := ∀ p ∈ l, u p.1 = p.2

theorem completeLog [Nonempty V] (r : Scope E) (l : List (E × V)) :
    Coherent r l ↔ ∃ u, Respects r u ∧ Agrees u l := by
  classical
  constructor
  · intro h
    let used := fun i => ∃ v, (i,v) ∈ l
    let f := fun i => if t : used i then t.choose else Classical.choice ‹Nonempty V›
    have ok : Agrees f l := by
      rintro ⟨i,v⟩ m
      have t : used i := ⟨v,m⟩
      simp only [f,dite_eq_left t]
      exact h (i,_) t.choose_spec (i,v) m (r.law.refl i)
    have fixed : Consistent r (l.map Prod.fst) f := by
      intro i a j b e
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp a
      obtain ⟨q,n,rfl⟩ := List.mem_map.mp b
      exact (ok p m).trans ((h p m q n e).trans (ok q n).symm)
    obtain ⟨u,g,s⟩ := (extend _ _ _).mp fixed
    exact ⟨u,g,fun p m => (s _ (List.mem_map.mpr ⟨p,m,rfl⟩)).symm.trans (ok p m)⟩
  rintro ⟨u,g,s⟩ p m q n e
  exact (s p m).symm.trans ((g _ _ e).trans (s q n))

namespace Machine
variable (m : Machine E K S) (c : V → K → Bool)

inductive Live : S → List (E × V) → Prop where
  | start (x) (h : m.root x) : Live x []
  | call {x y l} (t : Live x l) (e : E) (v : V) (k : K)
      (a : m.step x e k (c v k) y) : Live y ((e,v)::l)

theorem static {x l} (h : m.Live c x l) (u : E → V) (g : Agrees u l) :
    m.Path (fun e => c (u e)) x (l.map Prod.fst) := by
  induction h with
  | start x t => exact .beginAt x t
  | call _ e v k a ih =>
    apply Path.ask (ih fun p m => g p (.tail _ m)) e k
    have eq : u e = v := g (e,v) List.mem_cons_self
    rw [eq]
    exact a

theorem dynamic (u : E → V) {x l} (h : m.Path (fun e => c (u e)) x l) :
    ∃ b, m.Live c x b ∧ Agrees u b := by
  induction h with
  | beginAt x t => exact ⟨[],.start x t,by simp [Agrees]⟩
  | ask _ e k a ih =>
    obtain ⟨b,p,g⟩ := ih
    refine ⟨_,.call p e (u e) k a,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    exact g j m

theorem online [Nonempty V] (r : Scope E) :
    m.Allows c r ↔ ∀ x l, m.Live c x l → Coherent r l → ¬m.bad x := by
  constructor
  · intro ok x l t h
    obtain ⟨u,a,b⟩ := (completeLog _ _).mp h
    exact ok u a x _ (m.static c t u b)
  intro ok u a x l h
  obtain ⟨b,g,p⟩ := m.dynamic c u h
  exact ok x b g ((completeLog _ _).mpr ⟨u,a,p⟩)

end Machine
end Koto.Tern
