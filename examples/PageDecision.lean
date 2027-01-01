import PageGuard

/-! Finite evidence for a request and finite tests for a complete decision. -/
namespace Koto.PageDecision
open Gybe (Page slots)
open PageGuard
open scoped Classical

variable {A I : Type} {w : Nat} {g : Page A w → Prop}

/-- A detectable cover of the pages of bounded width has a finite subcover.
At a page containing exactly the addresses already required, take one
certificate. Any extension that escapes it must add a probed address. -/
theorem cover (G : I → Page A w → Prop) (test : ∀ i, Detect (G i))
    (all : ∀ p, ∃ i, G i p) : ∃ is : List I, ∀ p, ∃ i ∈ is, G i p := by
  have go (n : Nat) (xs : List A) (nd : xs.Nodup) (bound : w < xs.length + n) :
      ∃ is : List I, ∀ p : Page A w, xs ⊆ p.val → ∃ i ∈ is, G i p := by
    induction n generalizing xs with
    | zero =>
      refine ⟨[],fun p sub => ?_⟩
      have size := Tether.Allocation.size nd sub
      have width := p.property
      omega
    | succ n ih =>
      by_cases room : xs.length ≤ w
      · let p : Page A w := ⟨xs,room⟩
        obtain ⟨i,h⟩ := all p
        obtain ⟨ys,force⟩ := test i p h
        have next (a : A) : ∃ js : List I, a ∉ xs →
            ∀ q : Page A w, a :: xs ⊆ q.val → ∃ j ∈ js, G j q := by
          by_cases seen : a ∈ xs
          · exact ⟨[],fun fresh => False.elim (fresh seen)⟩
          obtain ⟨js,ok⟩ := ih (a :: xs) (List.nodup_cons.mpr ⟨seen,nd⟩)
            (by simp only [List.length_cons]; omega)
          exact ⟨js,fun _ => ok⟩
        refine ⟨i :: ys.flatMap (fun a => (next a).choose),fun q sub => ?_⟩
        by_cases agree : Agree ys p q
        · exact ⟨i,.head _,force q agree⟩
        obtain ⟨a,m,fresh,hit⟩ : ∃ a ∈ ys, a ∉ xs ∧ a ∈ q.val := by
          apply Classical.byContradiction
          intro no
          exact agree fun a m => ⟨fun h => sub h,fun h =>
            Classical.byContradiction fun fresh => no ⟨a,m,fresh,h⟩⟩
        obtain ⟨j,mem,gj⟩ := (next a).choose_spec fresh q (List.cons_subset.mpr ⟨hit,sub⟩)
        exact ⟨j,.tail _ (List.mem_flatMap.mpr ⟨a,m,mem⟩),gj⟩
      exact ih xs nd (by omega)
  obtain ⟨is,ok⟩ := go (w+1) [] (by simp) (by simp)
  exact ⟨is,fun p => ok p (by simp)⟩

/-- A failed challenge has finite evidence. If every page fails, finitely
many challenges already rule out every page. -/
theorem sufficient (detect : Detect g) : Robust g := by
  intro ctx finiteOK
  apply Classical.byContradiction
  intro none
  let bad (c : Challenge A) (p : Page A w) := ctx c ∧ ¬ obligation g p c
  have small (c) : Detect (bad c) := by
    rintro p ⟨mem,fail⟩
    cases c with
    | force a =>
      exact ⟨[a],fun q eq => ⟨mem,fun ok => fail ((eq a (by simp)).mpr ok)⟩⟩
    | watch a b =>
      exact ⟨[a,b],fun q eq => ⟨mem,fun ok => fail fun h =>
        (eq b (by simp)).mpr (ok ((eq a (by simp)).mp h))⟩⟩
    | fire b =>
      have yes : g p := Classical.byContradiction fun no => fail fun h => False.elim (no h)
      obtain ⟨xs,force⟩ := detect p yes
      exact ⟨b :: xs,fun q eq => ⟨mem,fun ok => fail fun _ =>
        (eq b (.head _)).mpr (ok (force q fun a m => eq a (.tail _ m)))⟩⟩
  have every (p) : ∃ c, bad c p := by
    apply Classical.byContradiction
    intro no
    exact none ⟨p,fun c mem => Classical.byContradiction fun fail => no ⟨c,mem,fail⟩⟩
  obtain ⟨cs,hit⟩ := cover bad small every
  obtain ⟨p,ok⟩ := finiteOK cs
  obtain ⟨c,m,mem,fail⟩ := hit p
  exact fail (ok c m mem)

theorem robust (ext : Extensional g) : Robust g ↔ Detect g :=
  ⟨necessary ext,sufficient⟩

/-- The two answers can use different certificates at every page.
Together they admit one finite disjunction of signed words. -/
theorem formula : (Detect g ∧ Detect (fun p => ¬ g p)) ↔
    ∃ f : Formula A, ∀ p, g p ↔ holds f p := by
  constructor
  · rintro ⟨pos,neg⟩
    obtain ⟨yes,accept⟩ := (normal g).mp pos
    obtain ⟨no,reject⟩ := (normal _).mp neg
    let witness (u : Word A) (p : Page A w) := (yes u ∨ no u) ∧ Matches u p
    have small (u) : Detect (witness u) := by
      rintro p ⟨arm,m⟩
      exact ⟨u.map Prod.fst,fun q eq => ⟨arm,(transfer eq).mp m⟩⟩
    have every (p) : ∃ u, witness u p := by
      by_cases on : g p
      · obtain ⟨u,h,m⟩ := (accept p).mp on
        exact ⟨u,.inl h,m⟩
      obtain ⟨u,h,m⟩ := (reject p).mp on
      exact ⟨u,.inr h,m⟩
    obtain ⟨us,hit⟩ := cover witness small every
    refine ⟨us.filter (fun u => decide (yes u)),fun p => ⟨fun hp => ?_,?_⟩⟩
    · obtain ⟨u,mem,arm,m⟩ := hit p
      have y := arm.resolve_right (fun n => (reject p).mpr ⟨u,n,m⟩ hp)
      exact ⟨u,List.mem_filter.mpr ⟨mem,decide_eq_true y⟩,m⟩
    rintro ⟨u,mem,m⟩
    exact (accept p).mpr ⟨u,of_decide_eq_true (List.mem_filter.mp mem).2,m⟩
  rintro ⟨f,same⟩
  have stable {p q} (eq : Agree (support f) p q) : g p ↔ g q :=
    (same p).trans ((unchanged eq).trans (same q).symm)
  exact ⟨fun _ h => ⟨support f,fun _ eq => (stable eq).mp h⟩,
    fun _ h => ⟨support f,fun _ eq k => h ((stable eq).mpr k)⟩⟩

theorem branch (ext : Extensional g) :
    (Robust g ∧ Robust (fun p => ¬ g p)) ↔ ∃ f : Formula A, ∀ p, g p ↔ holds f p := by
  have other : Extensional (fun p => ¬ g p) :=
    fun p q eq hn hq => hn (ext q p (fun a => (eq a).symm) hq)
  exact (and_congr (robust ext) (robust other)).trans formula

end Koto.PageDecision
