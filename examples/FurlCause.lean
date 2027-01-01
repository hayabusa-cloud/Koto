import FurlCompiler

/-! Project an arbitrary dependency network, including hidden work and
other sessions. The two causal predicates suffice even for necessity.
A local counterexample has a witness in the surrounding network. -/
namespace Koto.FurlCause
open FurlFlow FurlHead RippleCut

variable {E P : Type} {dep : Edge E}

def Forces (dep : Edge E) (a b : E) := ∀ s, Closed dep s → s b → s a

structure Boundary (dep : Edge E) where
  emit : Nat → E
  take : Nat → E
  post : ∀ i, Forces dep (emit i) (take i)
  serial : ∀ i j, i ≤ j → Forces dep (take i) (take j)
  drain : ∀ i j, i < j → ¬ Forces dep (emit j) (take i)

variable (b : Boundary dep)

def project : Flow where
  issued i j := i < j ∧ Forces dep (b.emit i) (b.emit j)
  paid i j := i < j ∧ Forces dep (b.take i) (b.emit j)
  back := And.left
  post := fun {i _} h => ⟨h.1,fun s a t => b.post i s a (h.2 s a t)⟩
  trans := fun u v => ⟨Nat.lt_trans u.1 v.1,fun s a t => u.2 s a (v.2 s a t)⟩
  carry := fun u v => ⟨Nat.lt_trans u.1 v.1,fun s a t => u.2 s a (v.2 s a t)⟩
  past := fun {i j _} l v => ⟨Nat.lt_of_le_of_lt l v.1,
    fun s a t => b.serial i j l s a (v.2 s a t)⟩

def atFront (s : Seen E) (i : Nat) :=
  Closed dep s ∧ ∀ j, s (b.take j) ↔ j < i

theorem restrict {s i} (a : atFront b s i) :
    Legal (project b) ⟨s ∘ b.emit,i⟩ :=
  ⟨fun j h => b.post j _ a.1 ((a.2 j).mpr h),
   fun _ _ m h => h.2 _ a.1 m,fun j _ m h => (a.2 j).mp (h.2 _ a.1 m)⟩

def cone (i j : Nat) : Seen E :=
  fun e => Forces dep e (b.emit j) ∨ ∃ k, k < i ∧ Forces dep e (b.take k)

theorem lift {i j} (lt : i < j) (no : ¬ (project b).paid i j) :
    atFront b (cone b i j) i ∧ cone b i j (b.emit j) ∧
    (cone b i j (b.emit i) → (project b).issued i j) := by
  refine ⟨⟨?_,?_⟩,.inl (fun _ _ => id),?_⟩
  · rintro x y (m|⟨k,l,m⟩) e
    · exact .inl (fun s a t => a _ _ (m s a t) e)
    exact .inr ⟨k,l,fun s a t => a _ _ (m s a t) e⟩
  · intro k
    constructor
    · rintro (e|⟨n,l,e⟩)
      · exact Nat.lt_of_not_ge fun ge => no ⟨lt,fun s a t => b.serial _ _ ge s a (e s a t)⟩
      exact Nat.lt_of_not_ge fun ge => b.drain n k (by omega) (fun s a t => b.post _ s a (e s a t))
    exact fun l => .inr ⟨k,l,fun _ _ => id⟩
  rintro (e|⟨k,l,e⟩)
  · exact ⟨lt,e⟩
  exact False.elim (b.drain k i l e)

theorem exact (p : Nat → P) (w : Nat → P → Prop) :
    Protected (project b) p w ↔
      ∀ s i j, atFront b s i → i < j → s (b.emit j) → w i (p j) →
        s (b.emit i) ∧ p i = p j := by
  constructor
  · intro h s i j a l m watch
    exact active _ _ _ h _ (restrict b a) j ⟨m,Nat.le_of_lt l⟩ watch
  intro ok i j lt watch
  by_cases a : (project b).paid i j
  · exact .inl a
  obtain ⟨f,e,k⟩ := lift b lt a
  obtain ⟨d,u⟩ := ok _ _ _ f lt e watch
  exact .inr ⟨k d,u⟩

theorem replay {i j} (lt : i < j) (no : ¬ (project b).paid i j)
    (rank : E → Nat) (down : ∀ a e, dep a e → rank a < rank e)
    (pool : List E) (finite : ∀ a, cone b i j a → a ∈ pool) :
    ∃ l, Steps dep RippleCut.empty l (cone b i j) :=
  complete (xs := pool) rank down (lift b lt no).1.1
    (fun _ h => False.elim h) (fun a m _ => finite a m)

end Koto.FurlCause
