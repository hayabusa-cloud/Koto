import BraidTable

/-! The left owner may relocate once after a public request. The
other owner must remain available. Place both before the request and
choose the destination afterwards. -/
namespace Koto.Braid
variable {D F X : Type}

def choose (price : X → Nat) (fallback : X) : List X → X
  | [] => fallback
  | x::xs =>
    let best := choose price fallback xs
    if price x ≤ price best then x else best

theorem choice (price : X → Nat) (fallback : X) (xs : List X) :
    choose price fallback xs ∈ fallback::xs ∧
      ∀ a, a ∈ fallback::xs → price (choose price fallback xs) ≤ price a := by
  induction xs with
  | nil => simp [choose]
  | cons x xs ih =>
    have rest : choose price fallback xs ∈ fallback::x::xs := by
      rcases List.mem_cons.mp ih.1 with h|h
      · rw [h]; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have cover (a) (m : a ∈ fallback::x::xs) : a = x ∨ a ∈ fallback::xs := by
      simp at m ⊢
      exact by rcases m with h|h|h <;> simp [h]
    rw [choose]
    split
    next e =>
      refine ⟨by simp,fun a m => ?_⟩
      rcases cover a m with rfl|p
      · exact Nat.le_refl _
      exact Nat.le_trans e (ih.2 _ p)
    next e =>
      refine ⟨rest,fun a m => ?_⟩
      rcases cover a m with rfl|p
      · omega
      exact ih.2 _ p

def peak (price : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => max (price x) (peak price xs)

theorem peakBound (price : X → Nat) (xs : List X) (c : Nat) :
    peak price xs ≤ c ↔ ∀ a, a ∈ xs → price a ≤ c := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp [peak,Nat.max_le,ih]

structure Market (D F : Type) where
  sites : Cover D
  requests : Cover F
  seed : D × D
  apart : seed.1 ≠ seed.2
  opening : D × D → Nat
  closing : D × D → F → D → Nat

namespace Market
variable [DecidableEq D] (m : Market D F)

def settle (p : D × D) (f : F) :=
  choose (m.closing p f) p.1 (m.sites.items.filter fun t => decide (t ≠ p.2))

def value (p : D × D) :=
  m.opening p + peak (fun f => m.closing p f (m.settle p f)) m.requests.items

def place :=
  choose m.value m.seed ((cross m.sites m.sites).items.filter fun p => decide (p.1 ≠ p.2))

def Pays (p : D × D) (g : F → D) (c : Nat) :=
  p.1 ≠ p.2 ∧ ∀ f, g f ≠ p.2 ∧ m.opening p + m.closing p f (g f) ≤ c

theorem stayClear {p : D × D} (sep : p.1 ≠ p.2) (f : F) :
    m.settle p f ≠ p.2 ∧ ∀ d, d ≠ p.2 → m.closing p f (m.settle p f) ≤ m.closing p f d := by
  have h := choice (m.closing p f) p.1 (m.sites.items.filter fun t => decide (t ≠ p.2))
  constructor
  · rcases List.mem_cons.mp h.1 with e|d
    · exact fun w => sep (e.symm.trans w)
    exact of_decide_eq_true (List.mem_filter.mp d).2
  exact fun d e => h.2 d (List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨m.sites.full d,decide_eq_true e⟩))

theorem separated : m.place.1 ≠ m.place.2 := by
  have h := (choice m.value m.seed
    ((cross m.sites m.sites).items.filter fun p => decide (p.1 ≠ p.2))).1
  rcases List.mem_cons.mp h with e|p
  · change m.place = m.seed at e
    rw [e]
    exact m.apart
  exact of_decide_eq_true (List.mem_filter.mp p).2

theorem guaranteed : m.Pays m.place (m.settle m.place) (m.value m.place) := by
  refine ⟨m.separated,fun f => ⟨(m.stayClear m.separated f).1,?_⟩⟩
  apply Nat.add_le_add_left
  exact (peakBound (fun f => m.closing m.place f (m.settle m.place f)) _ _).mp (Nat.le_refl _) f (m.requests.full f)

theorem optimal [Nonempty F] {c : Nat} :
    (∃ p g, m.Pays p g c) ↔ m.value m.place ≤ c := by
  constructor
  · rintro ⟨p,g,sep,all⟩
    have le : m.value m.place ≤ m.value p :=
      (choice m.value m.seed ((cross m.sites m.sites).items.filter fun q =>
        decide (q.1 ≠ q.2))).2 p (List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨(cross m.sites m.sites).full _,decide_eq_true sep⟩))
    apply Nat.le_trans le
    have openLe : m.opening p ≤ c := by
      obtain ⟨f⟩ := ‹Nonempty F›
      exact Nat.le_trans (Nat.le_add_right _ _) (all f).2
    unfold value
    suffices peak (fun f => m.closing p f (m.settle p f)) m.requests.items ≤ c-m.opening p by omega
    apply (peakBound _ _ _).mpr
    intro f _
    have e := (m.stayClear sep f).2 _ (all f).1
    have z := (all f).2
    omega
  intro le
  exact ⟨_,_,m.separated,fun f => ⟨(m.guaranteed.2 f).1,Nat.le_trans (m.guaranteed.2 f).2 le⟩⟩

end Market

end Koto.Braid
