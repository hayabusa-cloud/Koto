import FacetDerive

namespace Koto.Facet
open Braid

/-! The receiver can see a context hidden from the producers. Legal
vectors may be correlated. The old observation may be an aggregate. -/
namespace Reach

variable {U T C X V : Type} {H : U → Type}
  {legal : C → Inputs U T → Prop} {old : Inputs U T → X}
  {view : C → Inputs U T → V}

abbrev Code (U T : Type) (H : U → Type) := (i : U) → Bag T → Bag (H i)
abbrev Pairs (U T : Type) := Inputs U T → Inputs U T → Prop

def words (send : Code U T H) (a : Inputs U T) := fun i => send i (a i).val

def Decodes (legal : C → Inputs U T → Prop) (old : Inputs U T → X)
    (view : C → Inputs U T → V) (send : Code U T H) :=
  ∃ read : C → X → ((i : U) → Bag (H i)) → V,
    ∀ c a, legal c a → read c (old a) (words send a) = view c a

def need (legal : C → Inputs U T → Prop) (old : Inputs U T → X)
    (view : C → Inputs U T → V) : Pairs U T :=
  fun a b => old a = old b ∧ ∃ c, legal c a ∧ legal c b ∧ view c a ≠ view c b

def Separates (p : Pairs U T) (send : Code U T H) :=
  ∀ a b, p a b → words send a ≠ words send b

theorem pairs {send : Code U T H} :
    Decodes legal old view send ↔ Separates (need legal old view) send := by
  classical
  constructor
  · rintro ⟨r,k⟩ a b ⟨eq,c,ha,hb,d⟩ e
    apply d
    rw [← k c a ha,← k c b hb,eq,e]
  intro sep
  let possible := fun c x y a => legal c a ∧ old a = x ∧ words send a = y
  let back := fun c x y => if h : ∃ a, possible c x y a then Classical.choose h
    else fun _ => ⟨empty,.nil⟩
  refine ⟨fun c x y => view c (back c x y),fun c a ha => ?_⟩
  have h : ∃ b, possible c (old a) (words send a) b := ⟨a,ha,rfl,rfl⟩
  have g : possible c (old a) (words send a) (back c (old a) (words send a)) := by
    simp only [back,dite_eq_left h]
    exact Classical.choose_spec h
  exact Classical.byContradiction (fun d => sep _ _ ⟨g.2.1,c,g.1,ha,d⟩ g.2.2)

/-- One bit may serve many comparisons. A mark records one token
that must light it, and an opposite batch that must leave it dark. -/
abbrev Marks (U T : Type) (H : U → Type) := (i : U) → H i → T → Bag T → Prop

def Apart (w : Marks U T H) := ∀ i h t x u y, w i h t x → w i h u y → ¬ y t

def Witness (w : Marks U T H) (a b : Inputs U T) :=
  ∃ i h t, (a i).val t ∧ w i h t (b i).val

def Covers (w : Marks U T H) (p : Pairs U T) :=
  ∀ a b, p a b → Witness w a b ∨ Witness w b a

def Feasible (p : Pairs U T) (H : U → Type) :=
  ∃ w : Marks U T H, Apart w ∧ Covers w p

variable {p : Pairs U T} {send : Code U T H} {w : Marks U T H}

/-- Even an encoder with some constant high bits must attribute any
change on a finite packet to a contributing singleton. -/
theorem origin {f : Bag T → Bag X} (m : Merges f) {a b : Bag T} {h : X}
    (finite : Batch a) (yes : f a h) (no : ¬ f b h) : ∃ t, a t ∧ f (one t) h := by
  induction finite with
  | nil => exact (no (singletonTest m (fun _ e => False.elim e) _ yes)).elim
  | push k t ih =>
    rw [m] at yes
    rcases yes with e|e
    · obtain ⟨u,l,r⟩ := ih e
      exact ⟨u,.inl l,r⟩
    exact ⟨t,.inr rfl,e⟩

def marks (send : Code U T H) : Marks U T H :=
  fun i h t x => send i (one t) h ∧ ¬ send i x h

theorem necessity (m : ∀ i, Merges (send i)) (s : Separates p send) :
    Apart (marks send) ∧ Covers (marks send) p := by
  constructor
  · rintro i h t x u y ⟨l,_⟩ ⟨_,r⟩ e
    exact r (singletonTest (m i) (fun _ (k : _ = t) => k.symm ▸ e) _ l)
  have same (a b : Inputs U T) (n : ¬ Witness (marks send) a b) (i) :
      part (words send a i) (words send b i) := by
    intro h l
    apply Classical.byContradiction
    intro r
    obtain ⟨t,e,k⟩ := origin (m i) (a i).property l (b:=(b i).val) r
    exact n ⟨i,h,t,e,k,r⟩
  intro a b e
  apply Classical.byContradiction
  intro n
  apply s a b e
  exact funext fun i => funext fun h => propext
    ⟨same a b (fun k => n (.inl k)) i h,same b a (fun k => n (.inr k)) i h⟩

def realize (w : Marks U T H) : Code U T H := fun i => status (fun h t => ∃ x, w i h t x)

theorem sound (k : Apart w) (r : Covers w p) : Separates p (realize w) := by
  have different (a b) (e : Witness w a b) : words (realize w) a ≠ words (realize w) b := by
    obtain ⟨i,h,t,l,z⟩ := e
    intro eq
    have yes : words (realize w) a i h := ⟨t,⟨_,z⟩,l⟩
    rw [eq] at yes
    obtain ⟨u,⟨x,g⟩,r⟩ := yes
    exact k i h u x t _ g z r
  intro a b e
  exact (r a b e).elim (different a b) (fun h => Ne.symm (different b a h))

theorem allocation :
    (∃ send : Code U T H, (∀ i, Merges (send i)) ∧ Decodes legal old view send) ↔
      Feasible (need legal old view) H := by
  constructor
  · rintro ⟨send,m,r⟩
    exact ⟨marks send,necessity m (pairs.mp r)⟩
  rintro ⟨w,k,r⟩
  exact ⟨realize w,fun _ _ _ => report,pairs.mpr (sound k r)⟩

/-- Either client may be selected after transmission. The witnesses
for the two clients must be compatible across the entire union. -/
theorem sharing {D Y W : Type} {ok : D → Inputs U T → Prop}
    {prev : Inputs U T → Y} {ask : D → Inputs U T → W} :
    (∃ send : Code U T H, (∀ i, Merges (send i)) ∧
      Decodes legal old view send ∧ Decodes ok prev ask send) ↔
    Feasible (fun a b => need legal old view a b ∨ need ok prev ask a b) H := by
  constructor
  · rintro ⟨send,m,r,s⟩
    refine ⟨marks send,necessity m ?_⟩
    intro a b h
    exact h.elim (pairs.mp r a b) (pairs.mp s a b)
  rintro ⟨w,k,r⟩
  exact ⟨realize w,fun _ _ _ => report,
    pairs.mpr (fun a b e => sound k r a b (.inl e)),
    pairs.mpr (fun a b e => sound k r a b (.inr e))⟩

variable {Q E S A R : Type} {M : World S A V} {G : Graph Q E} {s : S} {row : Q → S}
  {P : Labels E A V} {seen : Q → Bag R}

/-- Only compare batches when both are possible in the same receiving
context. That context may determine the action and future receipts. -/
theorem architecture (a : Model M s G P row) (g : Grows G seen)
    (interpret : (U → Bag T) → Bag R) (op : C → A) (answer : C → V) (later : C → Bag R) :
    (∃ send : Code U T H, (∀ i, Merges (send i)) ∧ Decodes legal old
      (fun c x => requests M s G P seen interpret op answer (fun i => (x i).val) c (later c)) send) ↔
    Feasible (need legal old
      (fun c x => tests M G P row seen interpret op answer (fun i => (x i).val) c (later c))) H := by
  have e : requests M s G P seen interpret op answer =
      tests M G P row seen interpret op answer := by
    funext packets c more
    exact propext (exactWait a g)
  rw [e,allocation]

end Reach
end Koto.Facet
