import ShuttleFeedback

/-! A second entity consumes the first entity's reply in the same
turn. Its interface has inputs which can never arise at this cut.
Using all inputs to compare its endpoints can lose permissions. -/
namespace Koto.Shuttle
open Braid
variable {S T A V B : Type}
variable {M : World S A V} {P : World T (A × V) B}
  {s r : S} {x y : T} {a b : A} {u v : List A} {L N : Language A}

def feed (M : World S A V) (P : World T (A × V) B) : World (S × T) A (V × B) where
  answer p a := (M.answer p.1 a,P.answer p.2 (a,M.answer p.1 a))
  next p a := (M.next p.1 a,P.next p.2 (a,M.answer p.1 a))

theorem feedAnswer (p : S × T) (a : A) :
    (feed M P).answer p a = (M.answer p.1 a,P.answer p.2 (a,M.answer p.1 a)) := rfl

theorem feedNext (p : S × T) (a : A) :
    (feed M P).next p a = (M.next p.1 a,P.next p.2 (a,M.answer p.1 a)) := rfl

def wire (M : World S A V) : S → List A → List (A × V)
  | _,[] => []
  | s,a::u => (a,M.answer s a) :: wire M (M.next s a) u

theorem annotated (h : replies M s u = replies M r u) : wire M s u = wire M r u := by
  induction u generalizing s r with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨h,k⟩ := List.cons.inj h
    simp only [wire,h,ih k]

theorem linkedReach (M : World S A V) (P : World T (A × V) B) (s : S) (x : T) (u : List A) :
    reach (feed M P) (s,x) u = (reach M s u,reach P x (wire M s u)) := by
  induction u generalizing s x with
  | nil => rfl
  | cons a u ih => exact ih _ _

theorem linkedReplies :
    replies (feed M P) (s,x) u = replies (feed M P) (r,y) u ↔
    replies M s u = replies M r u ∧ replies P x (wire M s u) = replies P y (wire M s u) := by
  induction u generalizing s x r y with
  | nil => exact iff_of_true rfl ⟨rfl,rfl⟩
  | cons a u ih =>
    simp only [replies,wire,feedAnswer,feedNext,List.cons.injEq,Prod.mk.injEq]
    rw [ih]
    constructor
    · rintro ⟨⟨e,k⟩,l,h⟩
      rw [← e] at k h
      exact ⟨⟨e,l⟩,k,h⟩
    rintro ⟨⟨e,l⟩,k,h⟩
    rw [← e]
    exact ⟨⟨rfl,k⟩,l,h⟩

/-- The continuation language is indexed by the *post*-turn
producer. Compare clients only on the streams it can emit. -/
def Under (M : World S A V) (P : World T (A × V) B) (s : S) (x y : T) :=
  ∀ u, replies P x (wire M s u) = replies P y (wire M s u)

theorem linkedSame :
    Same (feed M P) (s,x) (r,y) ↔ Same M s r ∧ Under M P s x y :=
  ⟨fun e => ⟨fun u => (linkedReplies.mp (e u)).1,fun u => (linkedReplies.mp (e u)).2⟩,
    fun h u => linkedReplies.mpr ⟨h.1 u,h.2 u⟩⟩

def downstream (M : World S A V) (P : World T (A × V) B) (s : S) (x : T) (b : A) (u : List A) :=
  let t := (b,M.answer s b)
  let z := wire M s u
  replies P x z = replies P (P.next x t) z ∧
  P.answer (reach P x z) t = P.answer x t ∧
  Under M P (M.next (reach M s u) b) (P.next (reach P x z) t) (reach P (P.next x t) z)

theorem linkedSlide :
    Slide (feed M P) (s,x) b u ↔ Slide M s b u ∧ downstream M P s x b u := by
  change (replies (feed M P) (s,x) u = replies (feed M P)
      (M.next s b,P.next x (b,M.answer s b)) u ∧
    (feed M P).answer (reach (feed M P) (s,x) u) b = _ ∧
    Same (feed M P) ((feed M P).next (reach (feed M P) (s,x) u) b)
      (reach (feed M P) (M.next s b,P.next x (b,M.answer s b)) u)) ↔ _
  rw [linkedReplies,linkedReach,linkedReach]
  simp only [feedAnswer,feedNext,Prod.mk.injEq]
  rw [linkedSame]
  constructor
  · rintro ⟨⟨e,k⟩,⟨f,h⟩,g,m⟩
    rw [f] at h
    rw [f,← annotated e] at m
    exact ⟨⟨e,f,g⟩,k,h,m⟩
  rintro ⟨⟨e,f,g⟩,k,h,m⟩
  rw [f,← annotated e]
  exact ⟨⟨e,k⟩,⟨rfl,h⟩,g,m⟩

def obligations (M : World S A V) (P : World T (A × V) B) (L : Language A) :
    S → T → List A → Prop
  | _,_,[] => True
  | s,x,b::v => (∀ u, L u → downstream M P s x b u) ∧
      obligations M P L (M.next s b) (P.next x (b,M.answer s b)) v

theorem linkedGrant :
    Local (feed M P) L (s,x) v ↔ Local M L s v ∧ obligations M P L s x v := by
  induction v generalizing s x with
  | nil => exact iff_of_true trivial ⟨trivial,trivial⟩
  | cons b v ih =>
    rw [Local,Local,obligations]
    change (_ ∧ Local (feed M P) L (M.next s b,P.next x (b,M.answer s b)) v) ↔ _
    rw [ih]
    exact ⟨fun h => ⟨⟨fun u m => (linkedSlide.mp (h.1 u m)).1,h.2.1⟩,
      fun u m => (linkedSlide.mp (h.1 u m)).2,h.2.2⟩,
      fun h => ⟨fun u m => linkedSlide.mpr ⟨h.1.1 u m,h.2.1 u m⟩,h.1.2,h.2.2⟩⟩

theorem linkedReserve :
    reserve (feed M P) L N (s,x) v ↔
      reserve M L N s v ∧ obligations M P (blocks L N) s x v :=
  linkedGrant

/-- After conditioning on the producer, even a stateful consumer's
replies may be independent of its private state. -/
def Passive (M : World S A V) (P : World T (A × V) B) :=
  ∀ s a x y, P.answer x (a,M.answer s a) = P.answer y (a,M.answer s a)

theorem confined (h : Passive M P) (s : S) (x y : T) : Under M P s x y := by
  intro u
  induction u generalizing s x y with
  | nil => rfl
  | cons a u ih =>
    simp only [wire,replies,List.cons.injEq]
    exact ⟨h s a x y,ih _ _ _⟩

theorem passiveGrant (h : Passive M P) :
    reserve (feed M P) L N (s,x) v ↔ reserve M L N s v := by
  rw [linkedReserve]
  refine ⟨And.left,fun m => ⟨m,?_⟩⟩
  clear m
  induction v generalizing s x with
  | nil => trivial
  | cons a v ih =>
    exact ⟨fun u _ => ⟨confined h s _ _ u,h s a _ _,confined h _ _ _⟩,ih⟩

/-- The consumer records the latest action and reveals it only
when a predicate on its input pair holds. -/
def latest (probe : A × V → Bool) : World A (A × V) (Option A) where
  answer x e := if probe e then some x else none
  next _ e := e.1

theorem strictLink (probe : A × V → Bool) (cold : ∀ s a, probe (a,M.answer s a) = false)
    (hot : ∃ e, probe e = true) (ne : a ≠ b) (p : Slide M s b [a]) (i : A) :
    Slide (feed M (latest probe)) (s,i) b [a] ∧
    ¬ Slide (latest probe) i (b,M.answer s b) (wire M s [a]) := by
  have h : Passive M (latest probe) := fun r c x y => by simp [latest,cold]
  refine ⟨linkedSlide.mpr ⟨p,confined h s _ _ _,h s b _ _,confined h _ _ _⟩,?_⟩
  rintro ⟨_,_,e⟩
  obtain ⟨z,j⟩ := hot
  have d := e.answer z
  simp [latest,wire,reach,j] at d
  exact ne d.symm

end Koto.Shuttle
