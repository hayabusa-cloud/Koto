import WeirRepair

/-! A handoff sees an old role's report and the new role's local
side information. Pending sets may differ across compatible histories.
The lower bound quantifies over arbitrary local decoders. -/
namespace Koto.WeirReport
open WeirWindow WeirRepair RippleWidth

variable {H S O : Type} (send : H → S) (view : H → O) (pins : H → List Pin)

def Conflict (s t : S) :=
  ∃ h g x y, send h = s ∧ send g = t ∧ view h = view g ∧
    x ∈ pins h ∧ y ∈ pins g ∧ ¬ Twin x y

def Colors (limit : Nat) (tag : S → Nat) :=
  (∀ s, tag s < limit) ∧ ∀ s t, Conflict send view pins s t → tag s ≠ tag t

variable (lo : Code) (k n q : Nat)

def Implements (tag : S → Nat) (bind : O → Nat → Code) :=
  ∀ h, Works lo k n q (pins h) (bind (view h) (tag (send h)))

theorem separate (locked : ∀ h x, x ∈ pins h → Locks lo k n q x)
    {tag bind} (good : Implements send view pins lo k n q tag bind)
    (s t : S) (bad : Conflict send view pins s t) : tag s ≠ tag t := by
  obtain ⟨h,g,x,y,rfl,rfl,v,hx,hy,apart⟩ := bad
  intro same
  obtain ⟨ok,_,keep⟩ := good h
  have a := keep _ hx
  have b := (good g).2.2 _ hy
  rw [← v,← same] at b
  apply apart
  unfold Twin
  rw [← a,← b]
  exact ⟨congrArg _,distinct _ _ _ _ _ ok _ _ (locked _ _ hx) (locked _ _ hy)⟩

def grid (n q : Nat) :=
  (List.range n).flatMap fun i => (List.range q).map fun j => (i,j)

theorem listed (x : Pin) (h : Locks lo k n q x) : x ∈ grid n q := by
  exact List.mem_flatMap.mpr ⟨x.1,List.mem_range.mpr h.1.2,
    List.mem_map.mpr ⟨x.2,List.mem_range.mpr h.2.2,rfl⟩⟩

/-- Only the space of possible cell bindings must be finite. -/
theorem compile (locked : ∀ h x, x ∈ pins h → Locks lo k n q x)
    (room : tail lo n k ≤ q) (tag : S → Nat)
    (color : ∀ s t, Conflict send view pins s t → tag s ≠ tag t) :
    ∃ bind, Implements send view pins lo k n q tag bind ∧
      ∀ v i, AllWindows lo k n (bind v i) := by
  classical
  let possible := fun v i (x : Pin) => ∃ h, view h = v ∧ tag (send h) = i ∧ x ∈ pins h
  let pool := fun v i => (grid n q).filter (fun x => decide (possible v i x))
  have mem (v i x) : x ∈ pool v i ↔ possible v i x := by
    simp only [pool,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨w,_,_,m⟩ := h
    exact listed lo k n q x (locked w x m)
  have safe (v i x) (m : x ∈ pool v i) : Locks lo k n q x := by
    obtain ⟨w,_,_,u⟩ := (mem _ _ _).mp m
    exact locked w x u
  have compat (v i) : Agree (pool v i) := by
    intro x hx y hy
    obtain ⟨h,u,a,m⟩ := (mem _ _ _).mp hx
    obtain ⟨g,w,b,r⟩ := (mem _ _ _).mp hy
    exact Classical.byContradiction fun bad =>
      color _ _ ⟨h,g,x,y,rfl,rfl,u.trans w.symm,m,r,bad⟩ (a.trans b.symm)
  have ready := fun v i => construct lo k n q _ (safe v i) room (compat v i)
  refine ⟨fun v i => rebuild lo k n (pool v i),?_,fun v i => (ready v i).2⟩
  intro h
  obtain ⟨u,b,c⟩ := (ready (view h) (tag (send h))).1
  exact ⟨u,b,fun x m => c x ((mem _ _ _).mpr ⟨h,rfl,rfl,m⟩)⟩

theorem spectrum [Nonempty H] (valid : ∀ i, lo i ≤ i)
    (locked : ∀ h x, x ∈ pins h → Locks lo k n q x) (limit : Nat) :
    (∃ tag bind, (∀ s, tag s < limit) ∧ Implements send view pins lo k n q tag bind) ↔
    tail lo n k ≤ q ∧ ∃ tag, Colors send view pins limit tag := by
  constructor
  · rintro ⟨tag,bind,small,good⟩
    obtain ⟨h⟩ := ‹Nonempty H›
    exact ⟨necessary lo valid (good h).1 (fits (good h).2.1),tag,small,
      separate send view pins lo k n q locked good⟩
  rintro ⟨room,tag,small,ok⟩
  obtain ⟨bind,good,_⟩ := compile send view pins lo k n q locked room tag ok
  exact ⟨tag,bind,small,good⟩

end Koto.WeirReport
