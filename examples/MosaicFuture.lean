import MosaicHistory

/-! A context can depend on arbitrary events in its declared menu.
A single finite negative test witnesses every failure of inclusion. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

variable {menu : World E} {g : Test E} {gs : List (Test E)}

def Local (p : Order E) (menu : World E) (g : Test E) :=
  ∀ u v, p.Cut u → p.Cut v → (∀ i, menu i → (u i ↔ v i)) →
    (Accept u g ↔ Accept v g)

def Within (p : Order E) (menu : World E) (gs : List (Test E)) :=
  ∀ g, g ∈ gs → Local p menu g

def Under (menu u v : World E) := ∀ i, menu i → u i → v i

def Refines (p : Order E) (menu : World E) (s t : Basis E) :=
  ∀ x, x ∈ s → ∃ y, y ∈ t ∧ Under menu (cone p y) (cone p x)

def Tests (p : Order E) (menu : World E) (s t : Basis E) :=
  ∀ gs, Within p menu gs → May p s gs → May p t gs

def Same (p : Order E) (menu : World E) (s t : Basis E) :=
  Refines p menu s t ∧ Refines p menu t s

theorem Chain.hide (h : Chain p u gs) (c : p.Cut v) (e : Under menu v u)
    (k : Within p menu gs) : Chain p v gs := by
  induction h generalizing v with
  | done => exact .done
  | @more w z g tail a b d _ ih =>
    have closed := c.join a
    have l : Under menu (join v z) z :=
      fun i m t => t.elim (fun q => b _ (e _ m q)) id
    exact .more closed (fun _ t => .inl t)
      ((k g List.mem_cons_self z _ a closed
        (fun i m => ⟨fun t => .inr t,l i m⟩)).mp d)
      (ih closed l (fun _ m => k _ (List.mem_cons_of_mem _ m)))

theorem Refines.observes (r : Refines p menu s t) : Tests p menu s t := by
  intro gs k h
  obtain ⟨x,m,b⟩ := may_iff.mp h
  obtain ⟨y,n,e⟩ := r x m
  exact may_iff.mpr ⟨y,n,b.hide (closed p y) e k⟩

def absent : List E → Test E
  | [] => .ret true
  | i::xs => .probe i (.ret false) (absent xs)

theorem negativeTest : Accept w (absent x) ↔ Denies x w := by
  induction x with
  | nil => simp [absent,Accept,Denies]
  | cons j xs ih => simp [absent,Accept,negative,ih]

theorem localAbsence (m : ∀ i, i ∈ x → menu i) : Local p menu (absent x) := by
  intro u v _ _ e
  rw [negativeTest,negativeTest]
  exact ⟨fun d i h q => d i h ((e i (m i h)).mpr q),
    fun d i h q => d i h ((e i (m i h)).mp q)⟩

theorem misses {ws : List (World E)} (bad : ∀ w, w ∈ ws → ¬Under menu w u) :
    ∃ z : List E, (∀ i, i ∈ z → menu i) ∧ Denies z u ∧
      ∀ w, w ∈ ws → ¬ Denies z w := by
  induction ws with
  | nil => exact ⟨[],by simp,by simp [Denies],by simp⟩
  | cons a t ih =>
    obtain ⟨xs,m,d,k⟩ := ih fun y h => bad _ (List.mem_cons_of_mem _ h)
    have no := bad a List.mem_cons_self
    obtain ⟨i,h,b,e⟩ : ∃ i, menu i ∧ a i ∧ ¬ u i := by
      apply Classical.byContradiction
      exact fun r => no (fun i x y => Classical.byContradiction fun z => r ⟨i,x,y,z⟩)
    refine ⟨i::xs,?_,negative.mpr ⟨e,d⟩,?_⟩
    · intro j f
      rcases List.mem_cons.mp f with rfl|r
      · exact h
      exact m j r
    intro y f r
    rcases List.mem_cons.mp f with rfl|g
    · exact r i List.mem_cons_self b
    exact k y g (negative.mp r).2

theorem separate (bad : ∀ y, y ∈ t → ¬ Under menu (cone p y) u) :
    ∃ z : List E, (∀ i, i ∈ z → menu i) ∧ Denies z u ∧
      ∀ y, y ∈ t → ¬ Denies z (cone p y) := by
  have r : ∀ w, w ∈ t.map (cone p) → ¬ Under menu w u := by
    intro w m
    obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
    exact bad y d
  obtain ⟨z,a,d,h⟩ := misses r
  exact ⟨z,a,d,fun y k => h _ (List.mem_map.mpr ⟨y,k,rfl⟩)⟩

theorem diagnostic (h : ¬ Refines p menu s t) :
    ∃ xs : List E, (∀ i, i ∈ xs → menu i) ∧ May p s [absent xs] ∧ ¬ May p t [absent xs] := by
  obtain ⟨x,m,b⟩ : ∃ x, x ∈ s ∧ ∀ y, y ∈ t → ¬Under menu (cone p y) (cone p x) := by
    apply Classical.byContradiction
    exact fun k => h fun i r => Classical.byContradiction fun a =>
      k ⟨i,r,fun j e z => a ⟨j,e,z⟩⟩
  obtain ⟨xs,l,d,r⟩ := separate b
  refine ⟨xs,l,one.mpr ⟨_,closed p x,⟨_,m,generates p x⟩,negativeTest.mpr d⟩,?_⟩
  intro no
  obtain ⟨w,c,⟨y,n,a⟩,e⟩ := one.mp no
  exact r y n fun i k q => (negativeTest.mp e) i k (a.least c i q)

theorem fullAbstraction : Tests p menu s t ↔ Refines p menu s t := by
  refine ⟨?_,Refines.observes⟩
  intro h
  apply Classical.byContradiction
  intro b
  obtain ⟨xs,m,a,e⟩ := diagnostic b
  exact e (h _ (by intro g k; rw [List.mem_singleton.mp k]; exact localAbsence m) a)

theorem allEvents : Same p (fun _ => True) s t ↔ Equiv p s t := by
  have q (a b : Basis E) : Refines p (fun _ => True) a b ↔ Covers p a b := by
    simp [Refines,Under,Covers,singleton,Below]
  rw [Same,q,q,cover,cover]
  exact ⟨fun ⟨a,b⟩ w c => ⟨a w c,b w c⟩,
    fun h => ⟨fun w c => (h w c).mp,fun w c => (h w c).mpr⟩⟩

end Koto.Mosaic
