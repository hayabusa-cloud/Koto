import PrismReceipt

/-! Answer each question using the greatest consistent part of the latest
world. Negative answers forbid their successors. True answers persist by
monotonicity. Even an unbounded interaction has a single cut witness. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

variable {raw : Nat → World E} {ask : Nat → E} {n m : Nat}

def Growing (p : Order E) (raw : Nat → World E) :=
  (∀ n, p.Cut (raw n)) ∧ ∀ n m, n ≤ m → raw n ⊑ₚ raw m

def Denied (p : Order E) (raw : Nat → World E) (ask : Nat → E) (n : Nat) : World E :=
  fun j => ∃ k, k < n ∧ ¬ raw k (ask k) ∧ p.rel (ask k) j

def window (w ban : World E) : World E := fun i => w i ∧ ¬ ban i

def now (p : Order E) (raw : Nat → World E) (ask : Nat → E) (n : Nat) :=
  window (raw n) (Denied p raw ask n)

def limit (p : Order E) (raw : Nat → World E) (ask : Nat → E) : World E :=
  fun i => ∃ n, now p raw ask n i

def Upward (p : Order E) (ban : World E) :=
  ∀ ⦃i j⦄, p.rel i j → ban i → ban j

theorem Denied.upward (p : Order E) (raw : Nat → World E) (ask : Nat → E) (n : Nat) :
    Upward p (Denied p raw ask n) := by
  rintro _ _ r ⟨k,b,d,e⟩
  exact ⟨k,b,d,p.trans e r⟩

theorem visible (c : p.Cut w) (b : Upward p v) : p.Cut (window w v) :=
  fun _ _ r t => ⟨c r t.1,fun h => t.2 (b r h)⟩

theorem nowCut (g : Growing p raw) (ask : Nat → E) (n : Nat) :
    p.Cut (now p raw ask n) := visible (g.1 n) (Denied.upward ..)

/-- At a negative reply, adding all consequences of the event to the
exclusions leaves the present view unchanged. No prior answer is lost. -/
theorem advance : Denied p raw ask (n+1) i ↔ Denied p raw ask n i ∨
    (¬ now p raw ask n (ask n) ∧ p.rel (ask n) i) := by
  constructor
  · rintro ⟨k,b,d,e⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with h|rfl
    · exact .inl ⟨k,h,d,e⟩
    · exact .inr ⟨fun t => d t.1,e⟩
  · rintro (⟨k,b,d,e⟩|⟨b,d⟩)
    · exact ⟨k,Nat.lt_succ_of_lt b,d,e⟩
    by_cases r : raw n (ask n)
    · have h : Denied p raw ask n (ask n) := Classical.byContradiction fun ne => b ⟨r,ne⟩
      obtain ⟨k,t,x,e⟩ := Denied.upward p raw ask n d h
      exact ⟨k,Nat.lt_succ_of_lt t,x,e⟩
    · exact ⟨n,Nat.lt_succ_self _,r,d⟩

theorem grow (g : Growing p raw) (ask : Nat → E) (le : n ≤ m) :
    now p raw ask n ⊑ₚ now p raw ask m := by
  intro i b
  refine ⟨g.2 _ _ le i b.1,?_⟩
  rintro ⟨k,t,d,e⟩
  rcases Nat.lt_or_ge k n with r | r
  · exact b.2 ⟨k,r,d,e⟩
  exact d (g.1 k e (g.2 _ _ r i b.1))

theorem stable (g : Growing p raw) (ask : Nat → E) (le : n ≤ m) :
    now p raw ask n (ask n) ↔ now p raw ask m (ask n) := by
  refine ⟨grow g ask le _,?_⟩
  intro t
  rcases Nat.eq_or_lt_of_le le with rfl|h
  · exact t
  exact Classical.byContradiction fun no => t.2
    (show Denied p raw ask m (ask n) from by
      obtain ⟨k,b,d,e⟩ := (advance (p:=p) (raw:=raw) (ask:=ask) (n:=n)).mpr
        (Or.inr ⟨no,p.refl _⟩)
      exact ⟨k,Nat.lt_of_lt_of_le b h,d,e⟩)

def Prefix (p : Order E) (raw : Nat → World E) (ask : Nat → E) (n : Nat) (v : World E) :=
  ∀ k, k < n → (now p raw ask k (ask k) ↔ v (ask k))

theorem greatest (g : Growing p raw) (ask : Nat → E) (n : Nat) :
    p.Cut (now p raw ask n) ∧ raw 0 ⊑ₚ now p raw ask n ∧ now p raw ask n ⊑ₚ raw n ∧
    Prefix p raw ask n (now p raw ask n) ∧
    ∀ v, p.Cut v → v ⊑ₚ raw n → Prefix p raw ask n v → v ⊑ₚ now p raw ask n := by
  refine ⟨nowCut g _ _,?_,fun _ t => t.1,fun k b => stable g _ (Nat.le_of_lt b),?_⟩
  · intro i b
    exact grow g ask (Nat.zero_le n) i ⟨b,by simp [Denied]⟩
  · intro z c sub h i m
    refine ⟨sub _ m,?_⟩
    rintro ⟨k,t,d,e⟩
    exact d ((h k t).mpr (c e m)).1

theorem completeStream (g : Growing p raw) (ask : Nat → E) :
    p.Cut (limit p raw ask) ∧
      ∀ k, now p raw ask k (ask k) = limit p raw ask (ask k) := by
  constructor
  · rintro _ _ r ⟨n,t⟩
    exact ⟨n,nowCut g _ _ r t⟩
  · intro k
    apply propext
    refine ⟨fun t => ⟨k,t⟩,?_⟩
    rintro ⟨n,t⟩
    rcases Nat.le_total k n with le|le
    · exact (stable g ask le).mpr t
    · exact grow g ask le _ t

theorem replayInfinite {M : Machine E Prop Y} {state : Nat → M.State}
    {answer : Nat → Prop} (path : ∀ n, ∃ k, M.step (state n) = .ask (ask n) k ∧
      state (n+1) = k (answer n))
    (consistent : ∀ n, answer n = w (ask n)) {y : Y}
    (run : Run M w (state n) xs y) : False := by
  induction xs generalizing n with
  | nil =>
    obtain ⟨k,e,_⟩ := path n
    cases run with
    | done h => rw [h] at e; contradiction
  | cons i xs ih =>
    obtain ⟨k,e,b⟩ := path n
    cases run with
    | ask h t =>
      rw [h] at e
      cases e
      apply ih (n:=n+1)
      rwa [b,consistent]

/-- No infinite sequence of completed queries, even if the source has no
given uniform query bound. This assumes the environment returns each bit. -/
theorem noDivergence (g : Growing p raw) {M : Machine E Prop Y}
    (h : Correct p.Cut id f M) (state : Nat → M.State) (start : state 0 = M.start)
    (ask : Nat → E) (path : ∀ n, ∃ k, M.step (state n) = .ask (ask n) k ∧
      state (n+1) = k (now p raw ask n (ask n))) : False := by
  obtain ⟨c,e⟩ := completeStream g ask
  obtain ⟨xs,r⟩ := h _ c
  rw [← start] at r
  exact replayInfinite path e r

end Koto.Prism
