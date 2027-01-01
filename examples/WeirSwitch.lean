import WeirLaw

/-! Exact offline synthesis with a bounded one-way alphabet. The
presented history need only expose a key for its residual behavior.
Search is exponential, outside the effective execution. -/
namespace Koto.WeirSwitch
open WeirLaw WeirRepair WeirWindow RippleWidth
variable {H S O X Y R : Type} [DecidableEq S]

def tables (L : Nat) : List S → List (S → Nat)
  | [] => if L = 0 then [] else [fun _ => 0]
  | s::ss => ((tables L ss).flatMap fun f =>
      (List.range L).map fun j t => if s = t then j else f t)

theorem small (L : Nat) (ss : List S) (f : S → Nat) (mem : f ∈ tables L ss) :
    ∀ s, f s < L := by
  induction ss generalizing f with
  | nil =>
    rw [tables] at mem
    split at mem
    · contradiction
    next ne => obtain rfl := List.mem_singleton.mp mem; intro; dsimp; omega
  | cons s ss ih =>
    rw [tables] at mem
    obtain ⟨g,m,u⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp u
    intro t
    dsimp only
    split
    · exact List.mem_range.mp b
    exact ih _ m t

theorem represent (L : Nat) (ss : List S) (f : S → Nat) (pos : 0 < L)
    (bound : ∀ s, f s < L) :
    ∃ g ∈ tables L ss, ∀ s ∈ ss, g s = f s := by
  induction ss with
  | nil => exact ⟨fun _ => 0,by simp [tables,Nat.ne_of_gt pos],by simp⟩
  | cons s ss ih =>
    obtain ⟨g,m,h⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,m,List.mem_map.mpr
      ⟨f s,List.mem_range.mpr (bound _),rfl⟩⟩,?_⟩
    intro t u
    split
    next e => rw [e]
    next e => exact h _ ((List.mem_cons.mp u).resolve_left (Ne.symm e))

variable (send : H → S) (view : H → O) (pins : H → List Pin) (act : H → X → Y)
  [DecidableEq O] [DecidableEq R] (key : H → R) (hs : List H)

def passes (f : S → Nat) : Bool :=
  hs.all fun h => hs.all fun g =>
    if view h = view g ∧ f (send h) = f (send g) then
      decide (key h = key g) && (pins h).all fun x =>
        (pins g).all fun y => decide (x.1 = y.1 ↔ x.2 = y.2)
    else true

omit [DecidableEq S] in
theorem checked (f : S → Nat) :
    passes send view pins key hs f ↔
      ∀ h ∈ hs, ∀ g ∈ hs, view h = view g → f (send h) = f (send g) →
        key h = key g ∧ ∀ x ∈ pins h, ∀ y ∈ pins g, Twin x y := by
  simp only [passes,List.all_eq_true]
  constructor
  · intro test h m g l v a
    have p := test h m g l
    simpa only [ite_eq_left (And.intro v a),Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,Twin] using p
  intro pass h m g l
  split
  next ok =>
    simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Twin] using
      pass h m g l ok.1 ok.2
  rfl

omit [DecidableEq S] in
theorem sound (cover : Covers send view pins act hs)
    (exactKey : ∀ h g, key h = key g ↔ ∀ x, act h x = act g x)
    (f : S → Nat) (pass : passes send view pins key hs f) :
    Proper send view pins act f := by
  have pair (h g) (v : view h = view g) (same : f (send h) = f (send g)) :
      (∀ x, act h x = act g x) ∧ ∀ x ∈ pins h, ∀ y ∈ pins g, Twin x y := by
    obtain ⟨a,m,u,s,i,b⟩ := cover h
    obtain ⟨c,l,w,t,j,d⟩ := cover g
    obtain ⟨eq,ok⟩ := (checked send view pins key hs f).mp pass a m c l
      (by rw [u,w,v]) (by rw [s,t,same])
    exact ⟨fun x => (b x).symm.trans (((exactKey a c).mp eq x).trans (d x)),
      fun x p y q => ok x (i x p) y (j y q)⟩
  intro s t bad same
  rcases bad with ⟨h,g,x,y,rfl,rfl,v,u,w,ne⟩|⟨h,g,x,rfl,rfl,v,ne⟩
  · exact ne ((pair h g v same).2 _ u _ w)
  exact ne ((pair h g v same).1 x)

def search (lo : Code) (k n q L : Nat) :=
  if tail lo n k ≤ q then
    (tables L (hs.map send).eraseDups).find? (passes send view pins key hs)
  else none

variable (lo : Code) (k n q L : Nat)

theorem output (cover : Covers send view pins act hs)
    (exactKey : ∀ h g, key h = key g ↔ ∀ x, act h x = act g x)
    (locked : ∀ h x, x ∈ pins h → Locks lo k n q x)
    (fallback : X → Y) {f}
    (hit : search send view pins key hs lo k n q L = some f) :
    let d := build send view pins act lo k n f hs fallback
    (∀ s, f s < L) ∧ Correct send view pins act lo k n q f d ∧
      ∀ v j, AllWindows lo k n (d v j).1 := by
  unfold search at hit
  split at hit
  next room =>
    have ok := sound send view pins act key hs cover exactKey f (List.find?_some hit)
    exact ⟨small _ _ _ (List.mem_of_find?_eq_some hit),
      synthesize send view pins act lo k n q f hs cover fallback locked room ok⟩
  contradiction

theorem complete [Nonempty H] (valid : ∀ r, lo r ≤ r)
    (exactKey : ∀ h g, key h = key g ↔ ∀ x, act h x = act g x)
    (locked : ∀ h x, x ∈ pins h → Locks lo k n q x)
    (f : S → Nat) (bound : ∀ s, f s < L)
    {d} (works : Correct send view pins act lo k n q f d) :
    (search send view pins key hs lo k n q L).isSome := by
  obtain ⟨h⟩ := ‹Nonempty H›
  obtain ⟨room,ok⟩ := lower send view pins act lo k n q f valid locked works
  rw [search,ite_eq_left room,List.find?_isSome]
  obtain ⟨g,m,a⟩ := represent L (hs.map send).eraseDups f
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (bound (send h))) bound
  refine ⟨g,m,(checked _ _ _ _ _ _).mpr ?_⟩
  intro u b v c eq same
  have agree (w) (p : w ∈ hs) := a (send w) (List.mem_eraseDups.mpr (List.mem_map_of_mem p))
  rw [agree u b,agree v c] at same
  refine ⟨(exactKey _ _).mpr ?_,?_⟩
  · intro x
    exact Classical.byContradiction fun ne =>
      ok _ _ (.inr ⟨u,v,x,rfl,rfl,eq,ne⟩) same
  intro x hx y hy
  exact Classical.byContradiction fun ne =>
    ok _ _ (.inl ⟨u,v,x,y,rfl,rfl,eq,hx,hy,ne⟩) same

end Koto.WeirSwitch
