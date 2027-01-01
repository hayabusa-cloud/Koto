import Init

namespace Koto.Telltale

abbrev Rel (W : Type) := W → W → Prop
abbrev State (S W : Type) := S → Rel W

variable {S W V D : Type}

def kernel (f : W → V) : Rel W := fun x y => f x = f y

def refines (K L : State S W) := ∀ i x y, K i x y → L i x y

theorem refl (K : State S W) : refines K K := fun _ _ _ e => e

theorem compose {K L M : State S W} (a : refines K L) (b : refines L M) : refines K M :=
  fun i x y e => b i x y (a i x y e)

theorem antisymm {K L : State S W} (a : refines K L) (b : refines L K) : K = L :=
  funext fun i => funext fun x => funext fun y => propext ⟨a i x y,b i x y⟩

/-- Equal local memories and equalities required of a particular
publication generate two kinds of edges in the same undirected graph. -/
inductive Joined (a b : Rel W) : Rel W where
  | id (x) : Joined a b x x
  | localEq {x y} : a x y → Joined a b x y
  | hidden {x y} : b x y → Joined a b x y
  | rev {x y} : Joined a b x y → Joined a b y x
  | chain {x y z} : Joined a b x y → Joined a b y z → Joined a b x z

variable {a b c : Rel W} {x y : W}

theorem Joined.respects (h : Joined a b x y) {m : W → V}
    (localEq : ∀ u v, a u v → m u = m v)
    (hidden : ∀ u v, b u v → m u = m v) : m x = m y := by
  induction h with
  | id => rfl
  | localEq e => exact localEq _ _ e
  | hidden e => exact hidden _ _ e
  | rev _ ih => exact ih.symm
  | chain _ _ p q => exact p.trans q

theorem Joined.mono (h : Joined a b x y) (k : ∀ u v, a u v → c u v) : Joined c b x y := by
  induction h with
  | id => exact .id _
  | localEq e => exact .localEq (k _ _ e)
  | hidden e => exact .hidden e
  | rev _ ih => exact .rev ih
  | chain _ _ p q => exact .chain p q

theorem row : Joined a b x = Joined a b y ↔ Joined a b x y := by
  constructor
  · intro e
    exact (congrFun e y).mpr (.id _)
  intro h
  exact funext fun z => propext ⟨fun k => .chain (.rev h) k, fun k => .chain h k⟩

/-- The semantic condition for local computation has an actual decoder.
On an unreachable input the supplied default is immaterial. -/
theorem factor (f : W → D) (g : W → V) (fallback : V) :
    (∃ h : D → V, ∀ w, h (f w) = g w) ↔ ∀ u v, f u = f v → g u = g v := by
  classical
  constructor
  · rintro ⟨h,p⟩ u v e
    exact (p u).symm.trans ((congrArg h e).trans (p v))
  intro k
  refine ⟨fun x => if e : ∃ u, f u = x then g (Classical.choose e) else fallback,fun w => ?_⟩
  have e : ∃ u, f u = f w := ⟨w,rfl⟩
  simp only [dite_eq_left e]
  exact k _ _ (Classical.choose_spec e)

structure Link (S W : Type) where
  src : S
  dst : S
  guard : Rel W

abbrev Net (S W : Type) := Link S W → Prop

/-- The sender reads its old memory. A receiver may keep that memory,
learn a fresh input or restart. Both endpoints use a public schedule. -/
structure Phase (S W : Type) where
  net : Net S W
  keep : S → Prop
  fresh : State S W

def packet (K : State S W) (e : Link S W) := Joined (K e.src) e.guard

def advance (f : Phase S W) (K : State S W) : State S W :=
  fun i u v => f.fresh i u v ∧ (f.keep i → K i u v) ∧
    ∀ e, f.net e → e.dst = i → packet K e u v

theorem monotone {K L : State S W} (f : Phase S W) (h : refines K L) :
    refines (advance f K) (advance f L) := by
  rintro i u v ⟨a',b',k⟩
  exact ⟨a',fun e => h i u v (b' e),fun e t z => (k e t z).mono (h e.src)⟩

end Koto.Telltale
