import TernEmit

/-! A quantitative interpolation between fixed answers and unrestricted
synthesis. Private Boolean cells select one of a family of contracts.
Only the local code has access to them. -/
namespace Koto.Tern
open Braid Script
variable {E I V : Type}

def Budget (I V : Type) (P : Scope E → Prop) :=
  ∃ (K X : Type) (m : Machine E K X) (a : Form I V K),
    ∀ r, (∃ f, m.Allows (fill a f) r) ↔ P r

def UnionOf (I V : Type) (P : Scope E → Prop) :=
  ∃ Q : (I → Bool) → Scope E → Prop,
    (∀ f, Realizes V (Q f)) ∧ ∀ r, (∃ f, Q f r) ↔ P r

theorem split {P : Scope E → Prop} (h : Budget I V P) : UnionOf I V P := by
  obtain ⟨K,X,m,a,g⟩ := h
  exact ⟨fun f => m.Allows (fill a f),fun f => ⟨K,X,m,_,fun _ => Iff.rfl⟩,g⟩

namespace Menu
variable (anchor : E) (cells : Cover I)
  (Q : (I → Bool) → Scope E → Prop)

noncomputable def ask : Form I V (Sum I V) := fun v k =>
  match k with
  | .inl i => .inr i
  | .inr w => .inl (Pattern.code v w)

def check (f : I → Bool) (u : E → V) (l : List E) : Word E (Sum I V) :=
  (cells.items.map fun i => (anchor,.inl i,f i)) ++
    (l.map fun e => (e,.inr (u e),true))

def start (w : Word E (Sum I V)) :=
  ∃ f u l, Rejects (Q f) u l ∧ w = check anchor cells f u l

theorem observe (f g : I → Bool) (u v : E → V) (l : List E) :
    run (fun e => fill ask f (v e)) (check anchor cells g u l) ↔ f = g ∧ Same l v u := by
  simp only [run,check,List.mem_append,List.mem_map]
  constructor
  · intro h
    refine ⟨funext fun i => h (anchor,.inl i,g i) (.inl ⟨i,cells.full i,rfl⟩),?_⟩
    intro e t
    exact (Pattern.test _ _).mp (h (e,.inr (u e),true) (.inr ⟨e,t,rfl⟩))
  rintro ⟨rfl,m⟩ p (⟨i,_,rfl⟩|⟨e,t,rfl⟩)
  · rfl
  exact (Pattern.test _ _).mpr (m _ t)

theorem merge (known : ∀ f, Realizes V (Q f)) (f : I → Bool) (r : Scope E) :
    (machine (start (V := V) anchor cells Q)).Allows (fill ask f) r ↔ Q f r := by
  classical
  constructor
  · intro ok
    apply Classical.byContradiction
    intro fail
    obtain ⟨u,l,t,b⟩ := necessary (known f) r fail
    exact (correct _ _).mp (ok u t) _ ⟨f,u,l,b,rfl⟩
      ((observe _ _ _ _ _ _ _).mpr ⟨rfl,fun _ _ => rfl⟩)
  intro good v h
  apply (correct _ _).mpr
  rintro _ ⟨g,u,l,b,rfl⟩ x
  obtain ⟨rfl,s⟩ := (observe _ _ _ _ _ _ _).mp x
  exact b r (fun i a j c t => (s _ a).symm.trans ((h i j t).trans (s _ c))) good

end Menu

theorem budget (anchor : E) (cells : Cover I) (V : Type) (P : Scope E → Prop) :
    Budget I V P ↔ UnionOf I V P := by
  refine ⟨split,?_⟩
  rintro ⟨Q,k,t⟩
  refine ⟨_,_,machine (Menu.start anchor cells Q),Menu.ask,fun r => ?_⟩
  simp only [Menu.merge anchor cells Q k,t]

/-- Every private table choice must admit a counterexample at the
discrete scope. Their joint code must distinguish every pair of names. -/
theorem capacity (h : Budget I V (@collision E)) :
    ∃ code : E → (I → Bool) → V, Function.Injective code := by
  classical
  obtain ⟨Q,k,t⟩ := split h
  have sep (f : I → Bool) : ¬Q f (kernel id) := by
    intro x
    obtain ⟨a,b,n,g⟩ := (t _).mp ⟨f,x⟩
    exact n g
  let u := fun f => (necessary (k f) _ (sep f)).choose
  let code := fun e f => u f e
  refine ⟨code,?_⟩
  intro i j same
  apply Classical.byContradiction
  intro ne
  obtain ⟨f,a⟩ := (t (kernel code)).mpr ⟨i,j,ne,same⟩
  obtain ⟨l,_,b⟩ := (necessary (k f) _ (sep f)).choose_spec
  exact b _ (fun _ _ _ _ eq => congrFun eq f) a

theorem attain (names : Cover E) (u : E → V) :
    Realizes V (fun r => ∃ i j, r.tie i j ∧ u i ≠ u j) := by
  apply (classification _ _).mpr
  intro r n
  refine ⟨u,names.items,fun i j t => ?_,?_⟩
  · exact Classical.byContradiction (fun a => n ⟨i,j,t,a⟩)
  rintro q same ⟨i,j,t,a⟩
  exact a (same i (names.full i) j (names.full j) t)

theorem tradeoff (anchor : E) (names : Cover E) (cells : Cover I) (V : Type) :
    Budget I V (@collision E) ↔ ∃ code : E → (I → Bool) → V, Function.Injective code := by
  refine ⟨capacity,?_⟩
  rintro ⟨code,inj⟩
  apply (budget anchor cells V _).mpr
  refine ⟨fun f r => ∃ i j, r.tie i j ∧ code i f ≠ code j f,
    fun _ => attain names _,fun r => ?_⟩
  constructor
  · rintro ⟨f,i,j,h,t⟩
    exact ⟨i,j,fun eq => t (congrArg (fun e => code e f) eq),h⟩
  rintro ⟨i,j,n,h⟩
  obtain ⟨f,a⟩ := Classical.not_forall.mp (fun t => n (inj (funext t)))
  exact ⟨f,i,j,h,a⟩

end Koto.Tern
