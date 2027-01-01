import LoomCompact

/-! A port carries a value about the same legal history as the other ports.
Public clocks are fixed. One choice of private messages serves every sink. -/
namespace Koto.Cairn

abbrev Pair (I W : Type) := I × W × W
abbrev Facts (I W : Type) := Pair I W → Prop
abbrev Stream (I W A : Type) := I → W → A
abbrev Code (E W D : Type) := E × W → D

variable {I W A B E D H O : Type}

def same (a : Stream I W A) : Facts I W := fun p => a p.1 p.2.1 = a p.1 p.2.2
def holds (p : Facts I W) (l : List (Pair I W)) := ∀ t ∈ l, p t
def ask (is : List I) (x y : W) : List (Pair I W) := is.map fun i => (i,x,y)

theorem asking {is : List I} {x y : W} {p : Facts I W} :
    holds p (ask is x y) ↔ ∀ i ∈ is, p (i,x,y) := by
  constructor
  · exact fun h i m => h _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  intro h t m
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
  exact h i u

structure Request (I E W : Type) where
  ports : List I
  wires : List E
  x : W
  y : W

structure Net (I E W D H O : Type) where
  level : E → Nat
  past : E → List E
  before : ∀ e a, a ∈ past e → level a < level e
  hear : E → List I
  sense : E → W → H
  menu : E → List D
  need : Request I E W → Prop
  expose : O → E

def EqualOn (c : Code E W D) (es : List E) (x y : W) :=
  ∀ e ∈ es, c (e,x) = c (e,y)

def out (n : Net I E W D H O) (c : Code E W D) : Stream O W D :=
  fun j w => c (n.expose j,w)

namespace Net

variable (n : Net I E W D H O)

def Local (p : Facts I W) (c : Code E W D) :=
  ∀ e x y, n.sense e x = n.sense e y → holds p (ask (n.hear e) x y) →
    EqualOn c (n.past e) x y → c (e,x) = c (e,y)

def Legal (p : Facts I W) (c : Code E W D) :=
  (∀ e x, c (e,x) ∈ n.menu e) ∧ n.Local p c ∧
  ∀ r, n.need r → holds p (ask r.ports r.x r.y) → ¬ EqualOn c r.wires r.x r.y

def Fits (p : Facts I W) (q : Facts O W) :=
  ∃ c, n.Legal p c ∧ ∀ t, q t → ¬same (out n c) t

def Runs (a : Stream I W A) := ∃ c, n.Legal (same a) c

theorem strengthen {p p' : Facts I W} {c : Code E W D}
    (le : ∀ t, p' t → p t) (h : n.Legal p c) : n.Legal p' c :=
  ⟨h.1,fun e x y b r => h.2.1 e x y b (fun t m => le t (r t m)),
    fun r b u => h.2.2 r b (fun t m => le t (u t m))⟩

theorem empty (a : Stream I W A) :
    n.Fits (same a) (fun _ => False) ↔ n.Runs a :=
  ⟨fun ⟨c,h,_⟩ => ⟨c,h⟩,fun ⟨c,h⟩ => ⟨c,h,fun _ z => False.elim z⟩⟩

end Net

/-- A local answer exists exactly when it is constant on every address.
Only unobserved addresses require the default value. -/
theorem factor [Inhabited B] (key : W → A) (f : W → B) :
    (∃ g : A → B, ∀ w, g (key w) = f w) ↔
      ∀ x y, key x = key y → f x = f y := by
  constructor
  · rintro ⟨g,h⟩ x y e
    rw [← h x,← h y,e]
  classical
  intro h
  refine ⟨fun a => if m : ∃ w, key w = a then f m.choose else default,fun w => ?_⟩
  dsimp
  have t : ∃ u, key u = key w := ⟨w,rfl⟩
  rw [dite_eq_left t]
  exact h _ _ t.choose_spec

def sees (a : Stream I W A) (c : Code E W D) (is : List I) (es : List E)
    (v : W → H) (x : W) :=
  (v x, (fun i : {i // i ∈ is} => a i x), (fun e : {e // e ∈ es} => c (e,x)))

theorem address {a : Stream I W A} {c : Code E W D} {is : List I} {es : List E}
    {v : W → H} {x y : W} :
    sees a c is es v x = sees a c is es v y ↔
      v x = v y ∧ holds (same a) (ask is x y) ∧ EqualOn c es x y := by
  simp only [sees,Prod.mk.injEq,asking]
  exact ⟨fun ⟨h,g,k⟩ => ⟨h,fun i m => congrFun g ⟨i,m⟩,fun e m => congrFun k ⟨e,m⟩⟩,
    fun ⟨h,g,k⟩ => ⟨h,funext fun i => g _ i.property,funext fun e => k _ e.property⟩⟩

theorem encoder [Inhabited D] (n : Net I E W D H O) (a : Stream I W A) (c : Code E W D) :
    n.Local (same a) c ↔ ∀ e, ∃ g : H × ({i // i ∈ n.hear e} → A) × ({t // t ∈ n.past e} → D) → D, ∀ x,
      g (sees a c (n.hear e) (n.past e) (n.sense e) x) = c (e,x) := by
  simp only [factor,address]
  exact ⟨fun h e x y m => h e x y m.1 m.2.1 m.2.2,
    fun h e x y v p k => h e x y ⟨v,p,k⟩⟩

end Koto.Cairn
