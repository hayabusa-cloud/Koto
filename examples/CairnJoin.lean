import CairnSharp

namespace Koto.Cairn

variable {I W A E D H O J F B T K : Type}

abbrev Spec (I O W : Type) := Facts I W → Facts O W → Prop

/-- Existentially eliminate a boundary. At the left it is an upper bound
on collisions. At the right it is information the reader must live without. -/
def link (P : Spec I O W) (Q : Spec O J W) : Spec I J W :=
  fun p q => ∃ m, P p (fun t => ¬m t) ∧ Q m q

theorem assoc (P : Spec I O W) (Q : Spec O J W) (R : Spec J K W) :
    link (link P Q) R = link P (link Q R) := by
  funext p q
  apply propext
  exact ⟨fun ⟨v,⟨u,a,b⟩,c⟩ => ⟨u,a,v,b,c⟩,fun ⟨u,a,v,b,c⟩ => ⟨v,⟨u,a,b⟩,c⟩⟩

theorem replace {P P' : Spec I O W} {Q Q' : Spec O J W}
    (l : ∀ p q, P p q → P' p q) (r : ∀ p q, Q p q → Q' p q) :
    ∀ p q, link P Q p q → link P' Q' p q :=
  fun _ _ ⟨m,u,v⟩ => ⟨m,l _ _ u,r _ _ v⟩

variable (n : Net I E W D H O) (k : Net O F W B T J)

theorem connected (p : Facts I W) (q : Facts J W) :
    link n.Fits k.Fits p q ↔
      ∃ c, n.Legal p c ∧ k.Fits (same (out n c)) q := by
  constructor
  · rintro ⟨m,⟨c,h,g⟩,d,t,w⟩
    have le : ∀ a, same (out n c) a → m a :=
      fun a e => Classical.byContradiction fun miss => g a miss e
    exact ⟨c,h,d,k.strengthen le t,w⟩
  rintro ⟨c,h,g⟩
  exact ⟨same (out n c),⟨c,h,fun _ a => a⟩,g⟩

/-- Simultaneous use of one producer by two consumers. Both readers see
the same published values, even if they only need disjoint subsets. -/
theorem share (l : Net O K W A H I) (p : Facts I W) (q : Facts J W) (r : Facts I W) :
    (∃ m, n.Fits p (fun t => ¬m t) ∧ k.Fits m q ∧ l.Fits m r) ↔
    ∃ c, n.Legal p c ∧ k.Fits (same (out n c)) q ∧ l.Fits (same (out n c)) r := by
  constructor
  · rintro ⟨m,⟨c,h,g⟩,⟨d,t,w⟩,e,u,v⟩
    have le : ∀ a, same (out n c) a → m a :=
      fun a eq => Classical.byContradiction fun miss => g a miss eq
    exact ⟨c,h,⟨d,k.strengthen le t,w⟩,e,l.strengthen le u,v⟩
  rintro ⟨c,h,g⟩
  exact ⟨same (out n c),⟨c,h,fun _ a => a⟩,g⟩

def finer (a : Stream O W A) (b : Stream O W B) :=
  ∀ t, same a t → same b t

theorem adapter [Inhabited B] {a : Stream O W A} {b : Stream O W B} :
    finer a b ↔ ∀ o, ∃ g : A → B, ∀ w, g (a o w) = b o w := by
  simp only [factor]
  exact ⟨fun h o x y => h (o,x,y),fun h t => h t.1 _ _⟩

variable (m : Net I F W B T O)

def Sim (p : Facts I W) := ∀ c, n.Legal p c →
  ∃ d, m.Legal p d ∧ finer (out m d) (out n c)

def serve (p : Facts I W) (l : List (Pair O W)) :=
  ∃ c, n.Legal p c ∧ ∀ t ∈ l, ¬same (out n c) t

/-- Finite observations suffice to demand a single replacement that
can reconstruct each port of one old code at every history. -/
theorem simultaneous (p : Facts I W) :
    Sim n m p ↔ ∀ l, serve n p l → serve m p l := by
  constructor
  · rintro h l ⟨c,g,k⟩
    obtain ⟨d,v,w⟩ := h c g
    exact ⟨d,v,fun t u eq => k t u (w t eq)⟩
  classical
  intro h c g
  have fit : m.Fits p (fun t => ¬ same (out n c) t) := by
    apply m.finite.mpr
    intro xs ys
    let zs := ys.filter (fun t => decide (¬same (out n c) t))
    obtain ⟨d,u,v⟩ := h zs ⟨c,g,fun _ a => of_decide_eq_true (List.mem_filter.mp a).2⟩
    exact ⟨d,m.strengthen (fun _ w => w.2) u,fun t a =>
      v t (List.mem_filter.mpr ⟨a.1,decide_eq_true a.2⟩)⟩
  obtain ⟨d,u,v⟩ := fit
  exact ⟨d,u,fun t a => Classical.byContradiction fun f => v t f a⟩

/-- Concrete downstream tests contain no internal offers. -/
def probe (l : List (Pair O W)) : Net O Empty W Bool Unit Empty where
  level := Empty.elim
  past := Empty.elim
  before e := e.elim
  hear := Empty.elim
  sense := Empty.elim
  menu := Empty.elim
  need r := ∃ t ∈ l, r = ⟨[t.1],[],t.2.1,t.2.2⟩
  expose := Empty.elim

theorem observe (l : List (Pair O W)) (p : Facts I W) :
    link n.Fits (probe l).Fits p (fun _ => False) ↔ serve n p l := by
  rw [connected]
  constructor
  · rintro ⟨c,h,d,⟨_,_,g⟩,_⟩
    exact ⟨c,h,fun t a b => g _ ⟨t,a,rfl⟩
      (asking.mpr (by simp [b])) (by simp [EqualOn])⟩
  rintro ⟨c,h,g⟩
  refine ⟨c,h,(Net.empty _ _).mpr ⟨fun _ => false,fun e => e.elim,fun e => e.elim,?_⟩⟩
  rintro _ ⟨t,a,rfl⟩ z _
  exact g t a (asking.mp z _ List.mem_cons_self)

/-- Full abstraction against compiled continuations under the fixed
observation convention. Literal packet bytes are not observable here. -/
theorem contextual (p : Facts I W) :
    Sim n m p ↔ ∀ (U V X Y : Type) (k : Net O U W V X Y) q,
      link n.Fits k.Fits p q → link m.Fits k.Fits p q := by
  constructor
  · intro h U V X Y k q u
    obtain ⟨c,g,d,v,t⟩ := (connected _ _ _ _).mp u
    obtain ⟨e,a,b⟩ := h c g
    exact (connected _ _ _ _).mpr ⟨e,a,d,k.strengthen b v,t⟩
  intro h
  apply (simultaneous _ _ _).mpr
  exact fun l u => (observe _ l p).mp (h _ _ _ _ (probe l) _ ((observe _ l p).mpr u))

end Koto.Cairn
