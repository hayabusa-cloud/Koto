import TernRun

namespace Koto.Tern
variable {E V : Type}

/-- Negative information about an equivalence consists of separating
the finitely many consulted names whose chosen versions differ. -/
def Rejects (P : Scope E → Prop) (u : E → V) (l : List E) :=
  ∀ r, Consistent r l u → ¬P r

def Evidence (V : Type) (P : Scope E → Prop) :=
  ∀ r, ¬P r → ∃ (u : E → V) (l : List E), Respects r u ∧ Rejects P u l

def Realizes (V : Type) (P : Scope E → Prop) :=
  ∃ (K X : Type) (m : Machine E K X) (c : V → K → Bool), ∀ r, m.Allows c r ↔ P r

theorem necessary {P : Scope E → Prop} (h : Realizes V P) : Evidence V P := by
  obtain ⟨K,X,m,c,t⟩ := h
  intro r n
  obtain ⟨u,l,a,g⟩ := m.finiteFailure c r (fun k => n ((t r).mp k))
  exact ⟨u,l,a,fun q e f => g q e ((t q).mpr f)⟩

namespace Pattern
variable (P : Scope E → Prop)

abbrev State (E V : Type) := (E → V) × List E

/-- A test can proceed to its next observation only on a positive
response. Nothing in the machine reads the version selector. -/
inductive Step : State E V → E → V → Bool → State E V → Prop where
  | take (u : E → V) (i : E) (l : List E) : Step (u,i::l) i (u i) true (u,l)

def probe : Machine E V (State E V) where
  root x := Rejects P x.1 x.2
  step := Step
  bad x := x.2 = []

noncomputable def code (v k : V) : Bool := by
  classical
  exact decide (v = k)

theorem test (v k : V) : code v k = true ↔ v = k := by simp [code]

variable {u v : E → V} {l b : List E}

theorem history (t : (probe P).Path (fun i => code (v i)) (u,l) b) :
    Rejects P u (b ++ l) := by
  suffices ∀ (x : State E V) t, (probe P).Path (fun i => code (v i)) x t →
      Rejects P x.1 (t ++ x.2) by exact this _ _ t
  intro x t h
  induction h with
  | beginAt _ m => exact m
  | @ask x y a h e k m ih =>
    change Step x e k _ y at m
    generalize eq : code (v e) k = ans at m
    cases m
    intro r c
    apply ih r
    intro i p j q
    apply c i _ j _ <;> simp_all only [List.mem_append,List.mem_cons] <;> grind

theorem matchAll (t : (probe P).Path (fun i => code (v i)) (u,l) b) :
    Same b u v := by
  suffices ∀ (x : State E V) t, (probe P).Path (fun i => code (v i)) x t →
      Same t x.1 v by exact this _ _ t
  intro x t h
  induction h with
  | beginAt => simp [Same]
  | @ask x y a h e k m ih =>
    change Step x e k _ y at m
    generalize eq : code (v e) k = ans at m
    cases m
    intro i p
    rcases List.mem_cons.mp p with rfl|p
    · exact ((test _ _).mp eq).symm
    exact ih i p

theorem drain (t : (probe P).Path (fun i => code (v i)) (u,l) b) (g : Same l u v) :
    ∃ a, (probe P).Path (fun i => code (v i)) (u,[]) a := by
  induction l generalizing b with
  | nil => exact ⟨b,t⟩
  | cons i l ih =>
    apply ih (b := i::b) _ (fun j p => g j (.tail _ p))
    apply Machine.Path.ask t i (u i)
    rw [(test _ _).mpr (g _ List.mem_cons_self).symm]
    exact Step.take _ _ _

theorem sufficient (h : Evidence V P) : Realizes V P := by
  refine ⟨V,State E V,probe P,code,fun r => ⟨?_,?_⟩⟩
  · intro ok
    apply Classical.byContradiction
    intro n
    obtain ⟨u,l,g,t⟩ := h r n
    have z : (probe P).Path (fun i => code (u i)) (u,l) [] := .beginAt _ t
    obtain ⟨_,m⟩ := drain P z (fun _ _ => rfl)
    exact ok u g _ _ m rfl
  rintro a v g ⟨u,l⟩ b t n
  change l = [] at n
  subst l
  have k := history P t
  rw [List.append_nil] at k
  exact k r ((extend r b u).mpr ⟨v,g,matchAll P t⟩) a

end Pattern

theorem classification (V : Type) (P : Scope E → Prop) :
    Realizes V P ↔ Evidence V P := ⟨necessary,Pattern.sufficient P⟩

end Koto.Tern
