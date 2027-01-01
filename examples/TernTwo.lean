import TernPrivate

namespace Koto.Tern
variable {E K : Type}

namespace Script
abbrev Word (E K : Type) := List (E × K × Bool)

def run (f : E → K → Bool) (l : Word E K) :=
  ∀ p ∈ l, f p.1 p.2.1 = p.2.2

variable (start : Word E K → Prop)

def machine : Machine E K (Word E K) where
  root := start
  step x e k b y := x = (e,k,b)::y
  bad x := x = []

theorem correct (f : E → K → Bool) :
    (machine start).Safe f ↔ ∀ l, start l → ¬run f l := by
  constructor
  · intro ok l h r
    suffices ∀ w b, (machine start).Path f w b → run f w → False from
      this l [] (.beginAt _ h) r
    intro w
    induction w with
    | nil => exact fun b t _ => ok _ b t rfl
    | cons p l ih =>
      intro b t v
      obtain ⟨e,k,a⟩ := p
      have eq : f e k = a := v _ List.mem_cons_self
      exact ih (e::b) (.ask t e k (by rw [eq];rfl)) (fun p m => v p (.tail _ m))
  intro h w b t n
  have fail : ¬run f w := by
    clear n
    induction t with
    | beginAt x m => exact h x m
    | @ask x y l _ e k a ih =>
      change x = (e,k,f e k)::y at a
      rw [a] at ih
      intro v
      apply ih
      intro p m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      exact v p m
  change w = [] at n
  subst w
  exact fail (by simp [run])

end Script

namespace Two
open Script
abbrev Key (E : Type) := Option (E × E)

def form : Form (E × E) Bool (Key E) :=
  fun b k => match k with
  | none => .inl b
  | some p => .inr p

def skip (p : E × E) : E × Key E × Bool := (p.1,some p,false)
def compareAt (i j : E) : Word E (Key E) :=
  [(i,some (i,j),true),(i,none,false),(j,none,true)]

variable (P : Scope E → Prop)
inductive Test : Word E (Key E) → Prop where
  | clause (l : List (E × E)) (h : ∀ r, Apart r l → ¬P r) : Test (l.map skip)
  | pair (i j : E) : Test (compareAt i j)

theorem mark {r : Scope E} {f : E × E → Bool}
    (ok : (machine (Test P)).Allows (fill form f) r) (i j : E)
    (h : f (i,j) = true) : r.tie i j := by
  classical
  apply Classical.byContradiction
  intro n
  let u := fun e => decide (¬r.tie i e)
  have a : Respects r u := by
    intro x y e
    have eq : r.tie i x = r.tie i y := propext
      ⟨fun t => r.law.trans t e,fun t => r.law.trans t (r.law.symm e)⟩
    simp only [u,eq]
  apply (correct _ _).mp (ok u a) _ (.pair i j)
  simp [run,compareAt,fill,form,h,u,r.law.refl,n]

theorem lower (c : Closed P) : Synthesizes Bool P := by
  classical
  refine ⟨E × E,Key E,Word E (Key E),machine (Test P),form,fun r => ⟨?_,?_⟩⟩
  · rintro ⟨f,h⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨l,a,n⟩ := c r bad
    apply (correct _ _).mp (h (fun _ => false) (fun _ _ _ => rfl)) _ (.clause l n)
    intro p m
    obtain ⟨⟨i,j⟩,b,rfl⟩ := List.mem_map.mp m
    have no : f (i,j) ≠ true := fun t => a (i,j) b (mark P h i j t)
    exact Bool.eq_false_iff.mpr no
  intro ok
  let f : E × E → Bool := fun p => decide (r.tie p.1 p.2)
  refine ⟨f,fun u e => (correct _ _).mpr ?_⟩
  intro l h t
  cases h with
  | clause l h =>
    apply h r _ ok
    intro p m z
    have w : f p = false := t (skip p) (List.mem_map.mpr ⟨p,m,rfl⟩)
    simp [f,z] at w
  | pair i j =>
    have b : f (i,j) = true := t _ List.mem_cons_self
    have y : u i = false := t _ (.tail _ List.mem_cons_self)
    have z : u j = true := t _ (.tail _ (.tail _ List.mem_cons_self))
    have eq := e i j (of_decide_eq_true b)
    simp [y,z] at eq

end Two

theorem synthesis (P : Scope E → Prop) : Synthesizes Bool P ↔ Closed P :=
  ⟨upper,Two.lower P⟩

end Koto.Tern
