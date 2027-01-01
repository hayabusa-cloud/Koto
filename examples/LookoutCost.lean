import LookoutCore

/-! Compare actual executions, including every invocation of a probe.
The comparison set includes infinite-state machines and repeated reads. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

inductive Move (I R Y S : Type) where
  | done (y : Y)
  | ask (i : I) (k : R → S)

structure Machine (I R Y : Type) where
  State : Type
  start : State
  step : State → Move I R Y State

variable {m : Machine I R Y} {s : m.State} {y z : Y}

inductive Run (m : Machine I R Y) (r : I → R) : m.State → List I → Y → Prop
  | done {s : m.State} {y : Y} (h : m.step s = .done y) : Run m r s [] y
  | ask {s : m.State} {i : I} {k : R → m.State} {xs : List I} {y : Y} (h : m.step s = .ask i k) (tail : Run m r (k (r i)) xs y) :
      Run m r s (i :: xs) y

theorem Run.replay (r : Run m (a w) s xs y) (t : Run m (a v) s ys z)
    (e : Agree a w v xs) : xs = ys ∧ y = z := by
  induction r generalizing ys with
  | done h =>
    cases t with
    | done k => rw [h] at k; cases k; exact ⟨rfl,rfl⟩
    | ask k _ => rw [h] at k; contradiction
  | @ask s i k xs y h _ ih =>
    cases t with
    | done b => rw [h] at b; contradiction
    | ask b u =>
      rw [h] at b
      cases b
      rw [← e i (by simp)] at u
      obtain ⟨b,c⟩ := ih u fun j t => e j (List.mem_cons_of_mem _ t)
      exact ⟨congrArg _ b,c⟩

def Correct (P : W → Prop) (a : W → I → R) (f : W → Y) (m : Machine I R Y) :=
  ∀ w, P w → ∃ xs, Run m (a w) m.start xs (f w)

theorem Run.cert (r : Run m (a w) m.start xs (f w)) (h : Correct P a f m) :
    Cert P a f w xs := by
  intro v pv e
  obtain ⟨_,b⟩ := h v pv
  exact (r.replay b e).2

theorem Correct.localInfo (h : Correct P a f m) : Local P a f := by
  intro u p
  obtain ⟨l,r⟩ := h u p
  exact ⟨l,r.cert h⟩

def cost (price : I → Nat) (xs : List I) := (xs.map price).sum

theorem cheaper (p : I → Nat) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    cost p xs ≤ cost p ys := by
  classical
  unfold cost
  induction xs generalizing ys with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have m : i ∈ ys := sub (by simp)
    rw [((List.perm_cons_erase m).map p).sum_nat]
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add_left (ih d ?_) _
    intro j t
    exact (List.mem_erase_of_ne (fun eq : j = i => n (eq ▸ t))).mpr (sub (List.mem_cons_of_mem _ t))

def Best (P : W → Prop) (a : W → I → R) (f : W → Y) (m : Machine I R Y) :=
  Correct P a f m ∧ ∀ w, P w → ∀ xs, Run m (a w) m.start xs (f w) →
    ∀ n, Correct P a f n → ∀ ys, Run n (a w) n.start ys (f w) →
      ∀ p : I → Nat, cost p xs ≤ cost p ys

def Exact (P : W → Prop) (a : W → I → R) (f : W → Y) (m : Machine I R Y) :=
  ∀ w, P w → ∃ xs, Run m (a w) m.start xs (f w) ∧ xs.Nodup ∧
    ∀ i, i ∈ xs → Need P a f w i

theorem Exact.best (ex : Exact P a f m) : Best P a f m := by
  refine ⟨fun u p => (ex u p).imp (fun _ h => h.1),?_⟩
  intro u p l r n c t e price
  obtain ⟨q,b,nd,inc⟩ := ex u p
  obtain ⟨rfl,_⟩ := r.replay b (fun _ _ => rfl)
  exact cheaper price nd (fun i h => inc i h t (e.cert c))

section
variable [DecidableEq R]

/-- Test the finite evidence for a particular world. Fall back to the
original machine as soon as a reply does not match. -/
def shortcut (m : Machine I R Y) (a : W → I → R) (w : W) (y : Y) (xs : List I) :
    Machine I R Y where
  State := List I ⊕ m.State
  start := .inl xs
  step
    | .inl [] => .done y
    | .inl (i :: is) => .ask i fun r =>
        if a w i = r then .inl is else .inr m.start
    | .inr q => match m.step q with
      | .done z => .done z
      | .ask i k => .ask i fun r => .inr (k r)

theorem fallback (r : Run m (a v) s ys z) :
    Run (shortcut m a w y xs) (a v) (Sum.inr s) ys z := by
  induction r with
  | done h => exact .done (by simp [shortcut,h])
  | @ask _ _ k _ _ h _ ih => exact .ask (k:=fun r => Sum.inr (k r)) (by simp [shortcut,h]) ih

theorem matchRun (m : Machine I R Y) (a : W → I → R) (w : W) (y : Y) (xs : List I) :
    Run (shortcut m a w y xs) (a w) (Sum.inl xs) xs y := by
  suffices ∀ s, Run (shortcut m a w y xs) (a w) (Sum.inl s) s y from this xs
  intro s
  induction s with
  | nil => exact .done rfl
  | cons i s ih =>
    refine .ask (k:=fun r => if a w i = r then Sum.inl s else Sum.inr m.start) rfl ?_
    simpa using ih

theorem shortcutCorrect (h : Correct P a f m) (c : Cert P a f w xs) :
    Correct P a f (shortcut m a w (f w) xs) := by
  intro v pv
  suffices ∀ s, (Agree a w v s → f w = f v) →
      ∃ l, Run (shortcut m a w (f w) xs) (a v) (Sum.inl s) l (f v) from this xs (c v pv)
  intro s
  induction s with
  | nil =>
    intro eq
    have e := eq (by simp [Agree])
    exact ⟨[],.done (by simp [shortcut,e])⟩
  | cons i s ih =>
    intro eq
    suffices ∃ l, Run (shortcut m a w (f w) xs) (a v)
        (if a w i = a v i then Sum.inl s else Sum.inr m.start) l (f v) by
      obtain ⟨l,t⟩ := this
      exact ⟨i::l,.ask (k:=fun r => if a w i = r then Sum.inl s else Sum.inr m.start) rfl t⟩
    by_cases b : a w i = a v i
    · simp only [b, ↓reduceIte]
      apply ih
      intro t
      apply eq
      intro j mem
      rcases List.mem_cons.mp mem with rfl | r
      · exact b
      · exact t _ r
    · simp only [b, ↓reduceIte]
      obtain ⟨l,r⟩ := h v pv
      exact ⟨l,fallback r⟩
end

theorem shortUnique (h : ∀ ys, xs ⊆ ys → xs.length ≤ ys.length) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro m
      have e := h l (by simp [m])
      exact Nat.not_succ_le_self _ e
    · intro ys sub
      exact Nat.le_of_succ_le_succ (h (i::ys) (List.cons_subset_cons i sub))

theorem chargeZero (p : I → Nat) :
    cost p xs = 0 ↔ ∀ i, i ∈ xs → p i = 0 := by
  induction xs with
  | nil => simp [cost]
  | cons i xs ih =>
    rw [show cost p (i::xs) = p i + cost p xs from rfl, Nat.add_eq_zero_iff, ih]
    simp

theorem unitCost : cost (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [show cost (fun _ => 1) (i::xs) = 1 + cost (fun _ => 1) xs from rfl,ih,Nat.add_comm]
    rfl

theorem least : Best P a f m ↔ Exact P a f m := by
  classical
  refine ⟨?_,Exact.best⟩
  intro h u pu
  obtain ⟨l,r⟩ := h.1 u pu
  have bound (t : List I) (c : Cert P a f u t) (p : I → Nat) : cost p l ≤ cost p t :=
    h.2 u pu l r _ (shortcutCorrect h.1 c) t (matchRun m a u (f u) t) p
  refine ⟨l,r,shortUnique ?_,?_⟩
  · intro t sub
    simpa only [unitCost] using bound t ((r.cert h.1).more sub) (fun _ => 1)
  · intro j b t c
    apply Classical.byContradiction
    intro n
    let p (k : I) := if k = j then 1 else 0
    have z : cost p t = 0 := (chargeZero p).mpr fun k m =>
      by simp [p, show k ≠ j from fun e => n (e ▸ m)]
    have e := (chargeZero p).mp (Nat.eq_zero_of_le_zero (z ▸ bound t c p)) j b
    simp [p] at e

end Koto.Lookout
