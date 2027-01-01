import MosaicLanguage

/-! How many actual explanations must survive? Witnesses can be infinite
cuts. Each must be the endpoint of an accepted history. This representation
is stricter than an arbitrary symbolic data structure. -/
namespace Koto.Mosaic

open Prism

variable {E Y : Type} {p : Order E} {u v w : World E} {i j : E}
  {x y z : List E} {s t : List (List E)}

variable {menu : World E} {past future : List (Test E)} {ws : List (World E)}

/-- Exact endpoint, before upward closure. -/
inductive EndAt (p : Order E) (s : Basis E) : List (Test E) → World E → Prop
  | initial {w : World E} (c : p.Cut w) (a : Allows s w) : EndAt p s [] w
  | snoc {u w : World E} {past : List (Test E)} {g : Test E} (r : EndAt p s past u) (c : p.Cut w) (e : u ⊑ₚ w)
      (ok : Accept w g) : EndAt p s (past ++ [g]) w

/-- A finite list of commitments from which all allowed futures are possible. -/
def Complete (p : Order E) (menu : World E) (s : Basis E) (past : List (Test E))
    (ws : List (World E)) :=
  (∀ w, w ∈ ws → EndAt p s past w) ∧
    ∀ gs, Within p menu gs → May p s (past ++ gs) → ∃ w, w ∈ ws ∧ Chain p w gs

theorem EndAt.closed (h : EndAt p s past w) : p.Cut w := by
  cases h with
  | initial c _ => exact c
  | snoc _ c _ _ => exact c

variable [DecidableRel p.rel]

theorem EndAt.sound (h : EndAt p s past w) : Allows (run p s past) w := by
  induction h with
  | initial _ a => exact a
  | snoc _ c e ok ih =>
    rw [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (step_iff c).mpr ⟨_,c,ih.more e,ok,fun _ q => q⟩

theorem EndAt.extend (h : EndAt p s past w) (r : Chain p w future) :
    May p s (past ++ future) :=
  factor.mpr ⟨w,h.closed,h.sound,r⟩

/-- Every minimal representative really occurred in some explanation.
No approximation by an unattained lower bound is needed. -/
theorem endpoints (m : x ∈ run p s past) : EndAt p s past (cone p x) := by
  suffices aux : ∀ (gs hs : List (Test E)) (t : Basis E),
      (∀ y, y ∈ t → EndAt p s hs (cone p y)) →
      x ∈ run p t gs → EndAt p s (hs ++ gs) (cone p x) by
    simpa using aux past [] s (fun y h =>
      .initial (closed p y) ⟨y,h,generates p y⟩) m
  intro gs
  induction gs with
  | nil =>
    intro hs t a b
    rw [List.append_nil]
    exact a x b
  | cons g gs ih =>
    intro hs t a b
    rw [← List.singleton_append,← List.append_assoc]
    apply ih (hs ++ [g]) (step p t g) _ b
    intro y h
    have k := closed p y
    obtain ⟨w,c,⟨z,d,q⟩,ok,le⟩ :=
      (step_iff (s:=t) (g:=g) k).mp ⟨y,h,generates p y⟩
    obtain ⟨v,e,f⟩ := (step_iff (s:=t) (g:=g) c).mpr
      ⟨w,c,⟨z,d,q⟩,ok,fun _ j => j⟩
    have eq : v = y := (irredundant p _).unique e h (f.more le)
    subst v
    have same : w = cone p y :=
      funext fun i => propext ⟨le i,f.least c i⟩
    subst w
    exact .snoc (a z d) k (q.least k) ok

theorem Complete.covers (h : Complete p menu s past ws) (m : x ∈ run p s past) :
    ∃ w, w ∈ ws ∧ Under menu w (cone p x) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,l,d,k⟩ := misses (ws:=ws) (menu:=menu) (u:=cone p x)
    (fun w a b => bad ⟨w,a,b⟩)
  have q : May p (run p s past) [absent z] :=
    one.mpr ⟨_,closed p x,⟨_,m,generates p x⟩,negativeTest.mpr d⟩
  obtain ⟨w,e,r⟩ := h.2 [absent z]
    (by intro g a; rw [List.mem_singleton.mp a]; exact localAbsence l) (factor.mpr q)
  cases r with
  | more _ a ok _ => exact k w e fun i b t => negativeTest.mp ok i b (a i t)

theorem completeOf (h : ∀ w, w ∈ ws → EndAt p s past w)
    (a : ∀ x, x ∈ run p s past → ∃ w, w ∈ ws ∧ Under menu w (cone p x)) :
    Complete p menu s past ws := by
  refine ⟨h,?_⟩
  intro gs l r
  obtain ⟨x,d,k⟩ := may_iff.mp (factor.mp r)
  obtain ⟨w,e,b⟩ := a x d
  exact ⟨w,e,k.hide (h w e).closed b l⟩

/-- Even a list of arbitrary, possibly infinite, worlds must include
each minimal endpoint when every event may still be observed. -/
theorem compulsory (a : Thin p s) (h : Complete p (fun _ => True) s past ws) :
    (run p s past).map (cone p) ⊆ ws := by
  intro u m
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
  obtain ⟨w,d,b⟩ := h.covers e
  have r := h.1 w d
  obtain ⟨y,f,k⟩ := r.sound
  have le : w ⊑ₚ cone p x := fun i => b i trivial
  have eq := (normalized a).unique f e (k.more le)
  subst y
  have same : cone p x = w := funext fun i => propext ⟨k.least r.closed i,le i⟩
  rw [same]
  exact d

theorem allWitnesses (p : Order E) [DecidableRel p.rel] (s : Basis E) (past : List (Test E)) :
    Complete p (fun _ => True) s past ((run p s past).map (cone p)) := by
  apply completeOf
  · intro w m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact endpoints a
  exact fun x m => ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,fun _ _ q => q⟩

theorem witnessExplosion (n : Nat) {worlds : List (World Token)}
    (h : Complete (discrete Token) (fun _ => True) (start Token) (questions n) worlds) :
    2^n ≤ worlds.length := by
  have thin : Thin (discrete Token) (start Token) := .cons (by simp) .nil
  have a := (normalized thin).distinct.length_le_of_subset (compulsory thin h)
  simpa only [List.length_map,(exponential n).1] using a

variable {xs : List E}

/-- Selecting a supporting cone under each actual endpoint loses no
continuations. This reduces the concrete lower bound to the symbolic one. -/
theorem witnessBound (h : Complete p (menuOf xs) s past ws) :
    (project p xs (run p s past)).length ≤ ws.length := by
  classical
  let support := fun w => if d : w ∈ ws then Classical.choose (h.1 w d).sound else []
  have spec (w) (d : w ∈ ws) : support w ∈ run p s past ∧ cone p (support w) ⊑ₚ w := by
    have r := h.1 w d
    have a := Classical.choose_spec r.sound
    dsimp [support]
    rw [dite_eq_left d]
    exact ⟨a.1,a.2.least r.closed⟩
  have e : Same p (menuOf xs) (run p s past) (ws.map support) := by
    constructor
    · intro x m
      obtain ⟨w,d,b⟩ := h.covers m
      exact ⟨_,List.mem_map.mpr ⟨w,d,rfl⟩,fun i k u => b i k ((spec _ d).2 i u)⟩
    intro x m
    obtain ⟨w,d,rfl⟩ := List.mem_map.mp m
    exact ⟨_,(spec _ d).1,fun _ _ u => u⟩
  simpa using smallest (same_iff.mp e)

/-- Lift projected states to genuine endpoints satisfying a further invariant. -/
theorem selectEndpoints (xs : List E) (P : World E → Prop)
    (pick : ∀ x, x ∈ run p s past →
      ∃ w, EndAt p s past w ∧ P w ∧ Under (menuOf xs) w (cone p x)) :
    ∃ ws, Complete p (menuOf xs) s past ws ∧
      ws.length = (project p xs (run p s past)).length ∧ ∀ w, w ∈ ws → P w := by
  classical
  let src := run p s past
  let small := project p xs src
  have e : Same p (menuOf xs) src small := shrink _ _ _
  have avail (x) (d : x ∈ small) :
      ∃ w, EndAt p s past w ∧ P w ∧ Under (menuOf xs) w (cone p x) := by
    obtain ⟨y,a,b⟩ := e.2 x d
    obtain ⟨w,k,f,l⟩ := pick y a
    exact ⟨w,k,f,fun i m q => b i m (l i m q)⟩
  let lift := fun x => if d : x ∈ small then Classical.choose (avail x d) else fun _ => False
  have spec (x) (d : x ∈ small) : EndAt p s past (lift x) ∧ P (lift x) ∧
      Under (menuOf xs) (lift x) (cone p x) := by
    dsimp [lift]
    rw [dite_eq_left d]
    exact Classical.choose_spec (avail x d)
  refine ⟨small.map lift,completeOf ?_ ?_,List.length_map _,?_⟩
  · intro w m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact (spec x a).1
  · intro x m
    obtain ⟨y,a,b⟩ := e.1 x m
    exact ⟨_,List.mem_map.mpr ⟨y,a,rfl⟩,fun i k u => b i k ((spec y a).2.2 i k u)⟩
  intro w m
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
  exact (spec x a).2.1

theorem witnessMinimum (p : Order E) [DecidableRel p.rel] (xs : List E)
    (s : Basis E) (past : List (Test E)) :
    ∃ ws, Complete p (menuOf xs) s past ws ∧
      ws.length = (project p xs (run p s past)).length := by
  obtain ⟨ws,h,d,_⟩ := selectEndpoints (p:=p) (s:=s) (past:=past) xs (fun _ => True)
    fun _ m => ⟨_,endpoints m,trivial,fun _ _ q => q⟩
  exact ⟨ws,h,d⟩

/-- Online attainment. Any complete set of actual endpoints can branch
and prune to a minimum for the next menu. No earlier choice is reopened. -/
theorem Complete.advance {g : Test E} (h : Complete p menu s past ws)
    (k : Local p menu g) (sub : menuOf xs ⊑ₚ menu) :
    ∃ next, Complete p (menuOf xs) s (past ++ [g]) next ∧
      next.length = (project p xs (run p s (past ++ [g]))).length ∧
      ∀ v, v ∈ next → Accept v g ∧ ∃ w, w ∈ ws ∧ w ⊑ₚ v := by
  apply selectEndpoints
  intro x m
  have a : x ∈ step p (run p s past) g := by simpa [run] using m
  obtain ⟨u,c,⟨y,d,f⟩,ok,b⟩ :=
    (step_iff (s:=run p s past) (g:=g) (closed p x)).mp ⟨x,a,generates p x⟩
  obtain ⟨w,l,q⟩ := h.covers d
  have r := h.1 w l
  have z := c.join r.closed
  have less : Under menu (join u w) u :=
    fun i j v => v.elim id (fun t => f.least c i (q i j t))
  have valid : Accept (join u w) g :=
    (k u _ c z fun i j => ⟨fun t => .inl t,less i j⟩).mp ok
  have grows : w ⊑ₚ join u w := fun _ t => .inr t
  exact ⟨_,.snoc r z grows valid,⟨valid,w,l,grows⟩,fun i j t => b i (less i (sub i j) t)⟩

/-- Rejection advances the interface alone. It can only prune. -/
theorem Complete.prune (h : Complete p menu s past ws) (sub : menuOf xs ⊑ₚ menu) :
    ∃ next, Complete p (menuOf xs) s past next ∧
      next.length = (project p xs (run p s past)).length ∧ next ⊆ ws := by
  obtain ⟨next,a,b,c⟩ := selectEndpoints (p:=p) (s:=s) (past:=past) xs (fun w => w ∈ ws)
    (fun _ m => by
      obtain ⟨w,d,q⟩ := h.covers m
      exact ⟨w,h.1 _ d,d,fun i k => q i (sub i k)⟩)
  exact ⟨next,a,b,fun _ d => c _ d⟩

theorem commitIff {g : Test E} :
    Horn p g ↔ ∀ x : Support E, ∃ ws, Complete p (fun _ => True) [x] [g] ws ∧
      ws.length ≤ 1 := by
  rw [oneCut]
  constructor
  · intro h x
    exact ⟨_,allWitnesses p [x] [g],by rw [List.length_map]; exact h x⟩
  intro h x
  obtain ⟨ws,d,k⟩ := h x
  have thin : Thin p [x] := .cons (by simp) .nil
  have a := (normalized thin).distinct.length_le_of_subset (compulsory thin d)
  rw [List.length_map] at a
  exact Nat.le_trans a k

end Koto.Mosaic
