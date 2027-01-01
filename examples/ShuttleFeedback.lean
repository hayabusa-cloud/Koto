import ShuttleAmend

namespace Koto.Shuttle
open Braid
variable {S A V : Type} {M : World S A V} {s q x y t : S} {a b : A}
variable {L N K H : Language A} {u v w z : List A}

variable {X : Type} {tag : S → X}

def common (M : World S A V) (y : S) (L K : Language A) (tag : S → X) (m : X) : Language A :=
  fun z => ∀ u, L u → tag (reach M y u) = m → Local M K (reach M y u) z

/-- Exact control feedback lets the controller admit precisely the
same programs as if it knew the private old history. -/
def Informs (M : World S A V) (y : S) (L K : Language A) (tag : S → X) :=
  ∃ issue : X → Language A, ∀ u, L u →
    issue (tag (reach M y u)) = dual M (reach M y u) K

theorem control (tag : S → X) :
    Informs M y L K tag ↔
    ∀ u v, L u → L v → tag (reach M y u) = tag (reach M y v) →
      dual M (reach M y u) K = dual M (reach M y v) K := by
  constructor
  · rintro ⟨f,h⟩ u v l r e
    rw [← h _ l,← h _ r,e]
  intro h
  refine ⟨common M y L K tag,fun u l => ?_⟩
  funext z
  apply propext
  exact ⟨fun m => m _ l rfl,fun m v r e => Eq.mp (congrFun (h u v l r e.symm) z) m⟩

def monitor (M : World S A V) (g : Gate S A) : World (Option S) A Bool where
  answer
    | none,_ => false
    | some q,a => g q a
  next
    | none,_ => none
    | some q,a => if g q a then some (M.next q a) else none

variable {g : Gate S A}

def Tests (M : World S A V) (K : Language A) (g : Gate S A) :=
  ∀ x a, g x a = true ↔ Permit M K x a

theorem accepted (h : Tests M K g) :
    replies (monitor M g) (some s) u = List.replicate u.length true ↔ Local M K s u := by
  induction u generalizing s with
  | nil => exact iff_of_true rfl trivial
  | cons a u ih =>
    rw [Local,replies,List.length_cons,List.replicate_succ,List.cons.injEq]
    change g s a = true ∧ replies _ (if g s a then some (M.next s a) else none) _ = _ ↔ _
    by_cases p : g s a = true
    · rw [ite_eq_left p,ih,h]
    simp [p,← h s a]

theorem controlView (h : Tests M K g) :
    Same (monitor M g) (some s) (some t) ↔ dual M s K = dual M t K := by
  constructor
  · intro eq
    funext u
    apply propext
    exact (accepted h).symm.trans (by rw [eq u]; exact accepted h)
  intro e u
  induction u generalizing s t with
  | nil => rfl
  | cons a u ih =>
    have eq : g s a = g t a := by
      apply Bool.eq_iff_iff.mpr
      rw [h,h]
      have b : Local M K s [a] = Local M K t [a] := congrFun e _
      simpa [Local] using iff_of_eq b
    rw [replies,replies]
    simp only [monitor,eq,List.cons.injEq,true_and]
    split
    next yes =>
      apply ih
      funext v
      have m := (h t a).mp yes
      have l := (h s a).mp (eq.trans yes)
      have b : Local M K s (a::v) = Local M K t (a::v) := congrFun e _
      simpa only [dual,Local,l,m,true_and] using b
    rfl

def withSink (d : Cover S) : Cover (Option S) :=
  ⟨none::d.items.map some,by
    intro x
    cases x with
    | none => exact List.mem_cons_self
    | some s => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,d.full s,rfl⟩)⟩

variable [BEq S] [LawfulBEq S] {d : Cover S} {alpha : Cover A}

def tell (M : World S A V) (g : Gate S A) (d : Cover S) (alpha : Cover A) (s : S) :=
  normalize (monitor M g) (withSink d) alpha (some s)

theorem leastFeedback (h : Tests M K g) :
    tell M g d alpha s = tell M g d alpha t ↔ dual M s K = dual M t K :=
  minimal.trans (controlView h)

theorem effective (h : Tests M K g) : Informs M y L K (tell M g d alpha) :=
  (control _).mpr (fun _ _ _ _ e => (leastFeedback h).mp e)

end Koto.Shuttle
