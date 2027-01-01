import LookoutTable

/-! A greedy decider and a controller with arbitrary history-dependent
tie-breaking. One successful order licenses all later orders. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

variable {worlds us : List W} {order : List I} {n : Nat}

theorem finiteInfo (full : ∀ j, j ∈ order) (s : Separable P a f) : Local P a f := by
  intro x p
  refine ⟨order,?_⟩
  intro u q e
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,_,b,c,t,r,d⟩ := s (fun w => w = x ∨ w = u) (by
    rintro w (rfl|rfl) <;> assumption) ⟨x,u,.inl rfl,.inr rfl,ne⟩
  have eq (z : W) (h : z = x ∨ z = u) : a x j = a z j :=
    h.elim (fun k => k ▸ rfl) (fun k => k.symm ▸ e j (full j))
  exact d ((eq b t).symm.trans (eq c r))

variable [DecidableEq R]

def replies (us : List W) (a : W → I → R) (i : I) :=
  (us.map (fun u => a u i)).eraseDups

theorem reply {r : R} : r ∈ replies us a i ↔ ∃ u, u ∈ us ∧ a u i = r := by
  simp [replies]

theorem smaller (h : Varies (· ∈ us) (fun u => a u i)) (r : R) :
    (narrow us a i r).length < us.length := by
  obtain ⟨u,v,b,c,d⟩ := h
  unfold narrow
  apply List.length_filter_lt_length_iff_exists.mpr
  by_cases e : a u i = r
  · exact ⟨v,c,by simp [show a v i ≠ r from fun t => d (e.trans t.symm)]⟩
  · exact ⟨u,b,by simp [e]⟩

variable [DecidableEq I] [DecidableEq Y]

def checkTree (worlds : List W) (order : List I) (a : W → I → R) (f : W → Y) :
    Nat → List W → Bool
  | 0, us => us.isEmpty
  | n+1, us => match inspect worlds order a f us with
    | none => us.isEmpty
    | some (.inl _) => true
    | some (.inr i) =>
        (replies us a i).all fun r => checkTree worlds order a f n (narrow us a i r)

theorem accepted (full : ∀ j, j ∈ order) (ok : checkTree worlds order a f n us = true) :
    Good worlds a f us := by
  induction n generalizing us with
  | zero =>
    simp [checkTree] at ok
    subst us
    rintro D sub ⟨u,_,b,_,_⟩
    exact (List.not_mem_nil (sub u b)).elim
  | succ n ih =>
    rw [checkTree] at ok
    split at ok
    next =>
      simp at ok
      subst us
      rintro D sub ⟨u,_,b,_,_⟩
      exact (List.not_mem_nil (sub u b)).elim
    next y h =>
      have law : ∀ u, u ∈ us → y = f u := inspectSound full h
      rintro D sub ⟨u,v,b,c,d⟩
      exact (d ((law _ (sub _ b)).symm.trans (law _ (sub _ c)))).elim
    next i h =>
      refine descend (i:=i) (inspectSound full h) ?_
      intro u b
      exact ih (List.all_eq_true.mp ok (a u i) (reply.mpr ⟨u,b,rfl⟩))

theorem complete (full : ∀ j, j ∈ order) (good : Good worlds a f us)
    (le : us.length ≤ n) : checkTree worlds order a f n us = true := by
  induction n generalizing us with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    simp [h,checkTree]
  | succ n ih =>
    by_cases e : us = []
    · simp [checkTree,e,inspect]
    obtain ⟨d,h⟩ := inspectTotal full e good
    rw [checkTree,h]
    cases d with
    | inl => rfl
    | inr i =>
      apply List.all_eq_true.mpr
      intro r _
      have b : Split (· ∈ worlds) a f (· ∈ us) i := inspectSound full h
      exact ih (fun D sub => good D fun u t => (memNarrow.mp (sub u t)).1)
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller b.2 r) le))

theorem decideBest (full : ∀ j, j ∈ order) (y : Y) :
    checkTree worlds order a f worlds.length worlds = true ↔
      ∃ m, Best (· ∈ worlds) a f m := by
  rw [← derivation y]
  exact ⟨fun ok => ⟨finiteInfo full (accepted full ok),accepted full ok⟩,
    fun h => complete full h.2 (Nat.le_refl _)⟩

abbrev Candidates (worlds : List W) := { us : List W // us ⊆ worlds }

def build (worlds : List W) (a : W → I → R) (f : W → Y) (y : Y)
    (schedule : Candidates worlds → List I) : Controller W I R Y (Candidates worlds) where
  start := ⟨worlds,fun _ h => h⟩
  pool q u := u ∈ q.val
  decide q := (inspect worlds (schedule q) a f q.val).getD (.inl y)
  learn q i r := ⟨narrow q.val a i r,fun _ t => q.property (memNarrow.mp t).1⟩

theorem install (full : ∀ j, j ∈ order) (y : Y)
    (ok : checkTree worlds order a f worlds.length worlds = true)
    (schedule : Candidates worlds → List I) (covers : ∀ q i, i ∈ schedule q) :
    Best (· ∈ worlds) a f (build worlds a f y schedule).emit := by
  have sep : Separable (· ∈ worlds) a f := accepted full ok
  apply Exact.best
  apply Implements.exact _ (finiteInfo full sep)
  refine ⟨fun _ b => b,fun q _ b => q.property b,?_,fun _ _ _ _ => memNarrow⟩
  intro q u b
  have g : Good worlds a f q.val := fun D sub => sep D fun _ t => q.property (sub _ t)
  obtain ⟨d,h⟩ := inspectTotal (covers q) (List.ne_nil_of_mem b) g
  change Law _ _ _ _ ((inspect worlds (schedule q) a f q.val).getD (.inl y))
  rw [h]
  exact inspectSound (covers q) h

end Koto.Lookout
