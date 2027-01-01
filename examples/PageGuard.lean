import Proof.Mist

/-! The previous placement can change the legal continuations. A guard
sees membership, including negative answers. An enablement must have
a finite certificate at the page where it holds. -/
namespace Koto.PageGuard
open Gybe (Page slots)
open Mist (Forest State Step)
open scoped Classical

variable {A X I : Type} {w n : Nat}

def Agree (xs : List A) (p q : Page A w) :=
  ∀ a ∈ xs, slots w p a ↔ slots w q a

def Detect (g : Page A w → Prop) :=
  ∀ p, g p → ∃ xs, ∀ q, Agree xs p q → g q

theorem both {g h : Page A w → Prop} (a : Detect g) (b : Detect h) :
    Detect (fun p => g p ∧ h p) := by
  rintro p ⟨l,r⟩
  obtain ⟨xs,e⟩ := a _ l
  obtain ⟨ys,f⟩ := b _ r
  exact ⟨xs ++ ys,fun q eq => ⟨e q fun _ m => eq _ (List.mem_append_left _ m),
    f q fun _ m => eq _ (List.mem_append_right _ m)⟩⟩

theorem any {g : I → Page A w → Prop} (h : ∀ i, Detect (g i)) :
    Detect (fun p => ∃ i, g i p) := by
  rintro p ⟨i,b⟩
  obtain ⟨xs,e⟩ := h i _ b
  exact ⟨xs,fun q eq => ⟨i,e q eq⟩⟩

/-- A word is a conjunction of signed address probes. -/
abbrev Word (A : Type) := List (A × Bool)

def Matches (u : Word A) (p : Page A w) :=
  ∀ b ∈ u, slots w p b.1 ↔ b.2 = true

theorem transfer {p q : Page A w} {u : Word A}
    (eq : Agree (u.map Prod.fst) p q) : Matches u p ↔ Matches u q := by
  have one (b) (h : b ∈ u) := eq b.1 (List.mem_map.mpr ⟨b,h,rfl⟩)
  exact ⟨fun a b h => (one b h).symm.trans (a b h),
    fun a b h => (one b h).trans (a b h)⟩

theorem normal (g : Page A w → Prop) :
    Detect g ↔ ∃ accept : Word A → Prop, ∀ p, g p ↔ ∃ u, accept u ∧ Matches u p := by
  constructor
  · intro h
    refine ⟨fun u => ∀ q, Matches u q → g q, fun p => ⟨fun yes => ?_,?_⟩⟩
    · obtain ⟨xs,ok⟩ := h _ yes
      let u := xs.map fun a => (a,decide (slots w p a))
      refine ⟨u,fun q m => ok _ (fun a e => ?_),?_⟩
      · exact (decide_eq_true_iff.symm.trans (m _ (List.mem_map.mpr ⟨a,e,rfl⟩)).symm)
      intro b m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      exact decide_eq_true_iff.symm
    rintro ⟨u,ok,m⟩
    exact ok p m
  rintro ⟨accept,h⟩ p yes
  obtain ⟨u,a,m⟩ := (h _).mp yes
  exact ⟨u.map Prod.fst,fun q e => (h q).mpr ⟨u,a,(transfer e).mp m⟩⟩

/-- Finite disjunction. The search compiler must retain the tested
addresses even when they never occur as service requests. -/
abbrev Formula (A : Type) := List (Word A)

def holds (f : Formula A) (p : Page A w) := ∃ u ∈ f, Matches u p

instance [DecidableEq A] (f : Formula A) (p : Page A w) : Decidable (holds f p) := by
  unfold holds Matches Gybe.slots
  infer_instance

def support (f : Formula A) := f.flatMap (List.map Prod.fst)

theorem unchanged {p q : Page A w} {f : Formula A} (h : Agree (support f) p q) :
    holds f p ↔ holds f q := by
  have atWord (u) (m : u ∈ f) : Matches u p ↔ Matches u q :=
    transfer fun _ e => h _ (List.mem_flatMap.mpr ⟨u,m,e⟩)
  exact ⟨fun ⟨u,m,b⟩ => ⟨u,m,(atWord u m).mp b⟩,fun ⟨u,m,b⟩ => ⟨u,m,(atWord u m).mpr b⟩⟩

theorem finite (f : Formula A) : Detect (holds (w := w) f) :=
  fun _ m => ⟨support f,fun _ eq => (unchanged eq).mp m⟩

/-- Test a candidate guard in parallel with unconditional requests and
requests enabled by a single positive answer. There is one page, free
initial placement and no remaining replacements. -/
inductive Challenge (A : Type)
  | force (a : A)
  | watch (a b : A)
  | fire (b : A)

def obligation (g : Page A w → Prop) (p : Page A w) : Challenge A → Prop
  | .force a => slots w p a
  | .watch a b => slots w p a → slots w p b
  | .fire b => g p → slots w p b

def Robust (g : Page A w → Prop) :=
  ∀ context : Challenge A → Prop,
    (∀ xs : List (Challenge A), ∃ p, ∀ i ∈ xs, context i → obligation g p i) →
    ∃ p, ∀ i, context i → obligation g p i

def primary (i : Challenge A) : A := match i with
  | .force a | .watch a _ | .fire a => a

def Extensional (g : Page A w → Prop) :=
  ∀ p q, (∀ a, slots w p a ↔ slots w q a) → g p → g q

/-- If a guard can appear in every such context without losing the
finite sample property, every enablement has a finite certificate.
The context cannot directly test page equality or require absence. -/
theorem necessary {g : Page A w → Prop} (ext : Extensional g) (safe : Robust g) : Detect g := by
  intro p yes
  by_cases full : ∃ d : Page A w, ∀ a, slots w d a
  · obtain ⟨d,h⟩ := full
    exact ⟨d.val,fun q eq => ext p q (fun a => eq a (h a)) yes⟩
  let ctx : Challenge A → Prop
    | .force a => slots w p a
    | .watch a _ => ¬ slots w p a
    | .fire _ => True
  apply Classical.byContradiction
  intro no
  have every (xs : List (Challenge A)) : ∃ q, ∀ i ∈ xs, ctx i → obligation g q i := by
    obtain ⟨q,eq,off⟩ : ∃ q, Agree (xs.map primary) p q ∧ ¬ g q := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨_,fun q e => Classical.byContradiction fun b => bad ⟨q,e,b⟩⟩
    refine ⟨q,fun i m => ?_⟩
    have h := eq (primary i) (List.mem_map.mpr ⟨i,m,rfl⟩)
    cases i with
    | force a => exact h.mp
    | watch a b => exact fun f v => False.elim (f (h.mpr v))
    | fire b => exact fun _ e => False.elim (off e)
  obtain ⟨q,ok⟩ := safe ctx every
  have eq (a) : slots w p a ↔ slots w q a :=
    ⟨ok (.force a),fun h => Classical.byContradiction fun miss =>
      full ⟨q,fun b => ok (.watch a b) miss h⟩⟩
  exact full ⟨q,fun b => ok (.fire b) trivial (ext p q eq yes)⟩

theorem emptyFails {A : Type} (fresh : ∀ xs : List A, ∃ a, a ∉ xs) :
    ¬ Robust (fun p : Page A (w+1) => ∀ a, ¬ slots (w+1) p a) := by
  intro ok
  have ext : Extensional (fun p : Page A (w+1) => ∀ a, ¬ slots (w+1) p a) :=
    fun _ _ eq h a m => h a ((eq a).mpr m)
  obtain ⟨xs,test⟩ := necessary ext ok ⟨[],Nat.zero_le _⟩ (by simp [slots])
  obtain ⟨a,off⟩ := fresh xs
  have same : Agree xs (⟨[],Nat.zero_le _⟩ : Page A (w+1)) ⟨[a],by simp⟩ := by
    intro b m
    have diff : b ≠ a := by rintro rfl; contradiction
    simp [slots,diff]
  exact test _ same a (.head _)

/-- A finite world description can describe unbounded interactions.
Histories are potential events, before the response table is chosen. -/
abbrev Guards (X A : Type) (w : Nat) := X → Page A w → Prop
abbrev Route (X A : Type) (w : Nat) := Option X → State A w

variable (D : Forest X A) (g : Guards X A w)

/-- The candidate event tests the incoming page. It may never inspect
its own response. A disabled event has no live descendants. -/
def live (r : Route X A w) (x : X) : Prop :=
  g x (r (D.prev x)).2 ∧ match _e : D.prev x with
    | none => True
    | some y => live r y
termination_by D.rank x
decreasing_by exact D.before x y _e

def duty (r : Route X A w) (x : X) :=
  live D g r x → Step (D.ask x) (r (D.prev x)) (r (some x))

def responds (obs : X → I) (f : Route I A w) : Route X A w :=
  fun i => f (i.map obs)

def Plays (o : X → I) (n : Nat) (f : Route I A w) :=
  (f none).1 = n ∧ ∀ x, duty D g (responds o f) x

/-- A decision for every observation, without requiring unused branches
to satisfy a transition. All chosen steps may spend on hits. -/
def Reachable (o : X → I) (n : Nat) :=
  ∃ r : Route X A w, (r none).1 = n ∧
    (∀ x y, live D g r x → live D g r y → o x = o y → r (some x) = r (some y)) ∧
    ∀ x, duty D g r x

theorem previous {r : Route X A w} {x y} (h : live D g r x) (e : D.prev x = some y) :
    live D g r y := by
  rw [live] at h
  have h' := h.2
  rw [e] at h'
  exact h'

theorem credit {r : Route X A w} (start : (r none).1 = n)
    (ok : ∀ x, duty D g r x) (x : X) (h : live D g r x) :
    (r (some x)).1 ≤ n := by
  have before : (r (D.prev x)).1 ≤ n := by
    cases e : D.prev x with
    | none => exact Nat.le_of_eq start
    | some y =>
      have := D.before _ _ e
      exact credit start ok y (previous D g h e)
  rcases (ok x h).2 with eq|cost
  · exact eq ▸ before
  omega
termination_by D.rank x

/-- Replacing all unused responses can neither create a new outcome nor
lose an original outcome. The proof works by induction on the *input*
history, before any play of either policy has been fixed. -/
theorem unchangedLive {r s : Route X A w} (init : s none = r none)
    (matchLive : ∀ x, live D g r x → s (some x) = r (some x)) (x : X) :
    (live D g s x ↔ live D g r x) ∧ (live D g r x → s (D.prev x) = r (D.prev x)) := by
  unfold live
  cases e : D.prev x with
  | none => simp [init]
  | some y =>
    have := D.before _ _ e
    have ih := unchangedLive init matchLive y
    by_cases onPath : live D g r y
    · simp [ih.1,onPath,matchLive y onPath]
    simp [ih.1,onPath]
termination_by D.rank x

/-- The ordinary local response table is complete for strategies uniform
only on their own outcomes. The bounded credit on unused entries is free. -/
theorem implement (o : X → I) :
    Reachable D g o n ↔ ∃ f, Plays D g o n f ∧ ∀ i, (f i).1 ≤ n := by
  constructor
  · rintro ⟨r,start,same,ok⟩
    let has (i : Option I) := ∃ x, live D g r x ∧ some (o x) = i
    let f (i) := if h : has i then r (some h.choose) else r none
    have init : f none = r none := by
      have no : ¬ has none := by simp [has]
      exact dite_eq_right no
    have agrees (x) (h : live D g r x) : responds o f (some x) = r (some x) := by
      have e : has (some (o x)) := ⟨x,h,rfl⟩
      change f (some (o x)) = _
      unfold f
      rw [dite_eq_left e]
      exact same _ _ e.choose_spec.1 h (Option.some.inj e.choose_spec.2)
    refine ⟨f,⟨by rw [init,start],?_⟩,?_⟩
    · intro x e
      have m := unchangedLive D g (s := responds o f) init agrees x
      have h := m.1.mp e
      rw [agrees x h,m.2 h]
      exact ok _ h
    intro i
    unfold f
    split
    next h => exact credit D g start ok _ h.choose_spec.1
    exact Nat.le_of_eq start
  rintro ⟨f,⟨start,ok⟩,_⟩
  exact ⟨responds o f,start,fun x y _ _ e => by simp [responds,e],ok⟩

/-- Dropping guards recovers the earlier semantic contract. -/
theorem conservative (o : X → I) :
    Reachable (w := w) D (fun _ _ => True) o n ↔ Mist.Policy D o w n := by
  have all (r : Route X A w) (x : X) : live D (fun _ _ => True) r x := by
    induction x using WellFounded.induction (measure D.rank).wf with
    | h x ih =>
      rw [live]
      refine ⟨trivial,?_⟩
      cases e : D.prev x with
      | none => trivial
      | some y => exact ih y (D.before x y e)
  constructor
  · rintro ⟨r,start,same,ok⟩
    exact ⟨r,start,fun x y => same x y (all r x) (all r y),fun x => ok x (all r x)⟩
  rintro ⟨r,start,same,ok⟩
  exact ⟨r,start,fun x y _ _ => same x y,fun x _ => ok x⟩

end Koto.PageGuard
