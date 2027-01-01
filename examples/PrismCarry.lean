import PrismLive

/-! Information at a movable read boundary. Assume no stored copy of
the old conversation at the receiver. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

variable {raw : Nat → World E} {ask : Nat → E} {n : Nat}
    {T C : Type} {menu ban other : World E}

/-- The actual final response agrees with evaluation at the greatest
compatible cut. The induction reconstructs the source run, including
the number of pulls, from the time-indexed control path. -/
theorem linear {M : Machine E Prop Y} {state : Nat → M.State} {answer : Nat → Prop}
    (path : ∀ t, t < n → ∃ k, M.step (state t) = .ask (ask t) k ∧ state (t+1) = k (answer t))
    (agree : ∀ t, t < n → answer t = w (ask t))
    {y : Y} (stop : M.step (state n) = .done y) :
    ∃ xs, Run M w (state 0) xs y ∧ xs.length = n := by
  suffices ∀ d t, t+d = n → ∃ xs, Run M w (state t) xs y ∧ xs.length = d from
    this n 0 (Nat.zero_add _)
  intro d
  induction d with
  | zero =>
    intro t e
    rw [Nat.add_zero] at e
    exact ⟨[],.done (e.symm ▸ stop),rfl⟩
  | succ d ih =>
    intro t e
    obtain ⟨xs,r,l⟩ := ih (t+1) (by omega)
    have lt : t < n := by omega
    obtain ⟨k,h,b⟩ := path t lt
    rw [b,agree t lt] at r
    exact ⟨_::xs,.ask h r,by simp [l]⟩

theorem response {M : Machine E Prop Y} (g : Growing p raw)
    (correct : Correct p.Cut id f M) (state : Nat → M.State) (init : state 0 = M.start)
    (ask : Nat → E) (path : ∀ t, t < n → ∃ k, M.step (state t) = .ask (ask t) k ∧
      state (t+1) = k (now p raw ask t (ask t))) {y : Y}
    (stop : M.step (state n) = .done y) : y = f (now p raw ask n) := by
  obtain ⟨_,r,_⟩ := linear (w:=now p raw ask n) path
    (fun t h => propext (stable g ask (Nat.le_of_lt h))) stop
  rw [init] at r
  obtain ⟨_,c⟩ := correct _ (nowCut g ask n)
  exact (Run.replay (a:=id) (w:=now p raw ask n) (v:=now p raw ask n) r c (fun _ _ => rfl)).2

def remember (p : Order E) (ban : World E) (i : E) (answer : Prop) : World E :=
  fun j => ban j ∨ (¬ answer ∧ p.rel i j)

theorem update (p : Order E) (raw : Nat → World E) (ask : Nat → E) (n : Nat) :
    remember p (Denied p raw ask n) (ask n) (now p raw ask n (ask n)) =
      Denied p raw ask (n+1) := by
  funext i
  exact propext advance.symm

def Same (menu ban other : World E) := ∀ i, menu i → (ban i ↔ other i)

theorem Same.step (h : Same menu ban other) (t : menu i) (w : World E) (p : Order E) :
    window w ban i = window w other i ∧
    Same menu (remember p ban i (window w ban i)) (remember p other i (window w other i)) := by
  have e := propext (h i t)
  exact ⟨by simp [window,e],fun j m => by simp only [remember,window,e,h j m]⟩

def ready (menu : World E) (hist : T → World E) (label : T → C) :=
  ∃ decode : C → World E, ∀ t, Same menu (hist t) (decode (label t))

/-- Exact test of any handoff encoding. Context is an arbitrary family
of histories. A future client may test any address in the declared menu
and may wait until all events have occurred. -/
theorem handoff (p : Order E) (menu : World E) (hist : T → World E) (label : T → C) :
    ready menu hist label ↔
      ∀ t s, label t = label s → ∀ w, p.Cut w → ∀ i, menu i →
        window w (hist t) i = window w (hist s) i := by
  constructor
  · rintro ⟨dec,h⟩ t s e w _ i b
    have a : hist t i ↔ hist s i := (h t i b).trans (by rw [e]; exact (h s i b).symm)
    exact propext (and_congr_right (fun _ => not_congr a))
  · intro h
    refine ⟨fun c i => ∃ s, label s = c ∧ hist s i,?_⟩
    intro t i m
    refine ⟨fun b => ⟨t,rfl,b⟩,?_⟩
    rintro ⟨s,e,b⟩
    have a := h s t e (fun _ => True) (fun _ _ _ x => x) i m
    apply Classical.byContradiction
    intro no
    have v : window (fun _ => True) (hist s) i := Eq.mpr a ⟨trivial,no⟩
    exact v.2 b

theorem noMessage (p : Order E) (menu : World E) (hist : T → World E) :
    ready menu hist (fun _ => ()) ↔ ∀ t s, Same menu (hist t) (hist s) := by
  constructor
  · rintro ⟨_,h⟩ t s j b
    exact (h t j b).trans (h s j b).symm
  · intro h
    rw [handoff p]
    intro t s _ w _ i b
    exact ((h t s).step b w p).1

/-- With public prior bounds u and v, determine exactly when the fresh
reply can vary. An implementation can bypass every constant query. -/
theorem fresh (a : p.Cut u) (b : p.Cut v) (le : u ⊑ₚ v) :
    (∃ x y, p.Cut x ∧ p.Cut y ∧ u ⊑ₚ x ∧ x ⊑ₚ v ∧ u ⊑ₚ y ∧ y ⊑ₚ v ∧
      window x ban i ≠ window y ban i) ↔ ¬ u i ∧ v i ∧ ¬ ban i := by
  constructor
  · rintro ⟨x,y,_,_,l,r,l',r',d⟩
    refine ⟨fun m => d (by simp [window,l _ m,l' _ m]),?_,fun e => d (by simp [window,e])⟩
    apply Classical.byContradiction
    intro no
    exact d (by simp [window,show ¬ x i from fun h => no (r _ h),
      show ¬ y i from fun h => no (r' _ h)])
  · rintro ⟨l,r,d⟩
    exact ⟨u,v,a,b,fun _ t => t,le,le,fun _ t => t,by simp [window,l,r,d]⟩

end Koto.Prism
