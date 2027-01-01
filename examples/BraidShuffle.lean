import BraidWorld

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

/-- All serial interleavings of two ordered streams. Replies are
attributed to their callers, even if both use the same operation. -/
inductive Mix (M : World S A V) :
    S → List A → List A → List V → List V → S → Prop
  | done (s : S) : Mix M s [] [] [] [] s
  | left {s t : S} {u v : List A} {x y : List V} (a : A) : Mix M (M.next s a) u v x y t →
      Mix M s (a::u) v (M.answer s a::x) y t
  | right {s t : S} {u v : List A} {x y : List V} (b : A) : Mix M (M.next s b) u v x y t →
      Mix M s u (b::v) x (M.answer s b::y) t

variable {x y : List V}

theorem Mix.reverse (h : Mix M s u v x y t) : Mix M s v u y x t := by
  induction h with
  | done => exact .done _
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

theorem Mix.move (h : Mix M s u v x y t) (e : Same M s q) :
    ∃ r, Mix M q u v x y r ∧ Same M t r := by
  induction h generalizing q with
  | done => exact ⟨_,.done _,e⟩
  | left a _ ih =>
    obtain ⟨r,h,g⟩ := ih (e.next a)
    rw [e.answer a]
    exact ⟨r,.left _ h,g⟩
  | right a _ ih =>
    obtain ⟨r,h,g⟩ := ih (e.next a)
    rw [e.answer a]
    exact ⟨r,.right _ h,g⟩

theorem before (w : List A) (h : Mix M (reach M s w) u v x y t) :
    Mix M s (w ++ u) v (replies M s w ++ x) y t := by
  induction w generalizing s with
  | nil => exact h
  | cons a w ih => exact .left a (ih h)

theorem leftRun (M : World S A V) (s : S) (u : List A) :
    Mix M s u [] (replies M s u) [] (reach M s u) := by
  simpa using before u (Mix.done (M:=M) (reach M s u))

theorem noRight (h : Mix M s u [] x y t) :
    x = replies M s u ∧ y = [] ∧ t = reach M s u := by
  induction u generalizing s x with
  | nil => cases h; exact ⟨rfl,rfl,rfl⟩
  | cons a u ih =>
    cases h with
    | left _ d =>
      obtain ⟨e,k,f⟩ := ih d
      exact ⟨congrArg (List.cons _) e,k,f⟩

-- Factor at the first right request. The left word before it can be empty.
theorem firstRight (h : Mix M s u (b::v) x y t) :
    ∃ p z l r, u = p ++ z ∧ x = replies M s p ++ l ∧
      y = M.answer (reach M s p) b :: r ∧ Mix M (M.next (reach M s p) b) z v l r t := by
  induction u generalizing s x with
  | nil =>
    cases h with
    | right _ d => exact ⟨[],[],_,_,rfl,rfl,rfl,d⟩
  | cons a u ih =>
    cases h with
    | right _ d => exact ⟨[],_,_,_,rfl,rfl,rfl,d⟩
    | left _ d =>
      obtain ⟨p,z,l,r,e,f,g,k⟩ := ih d
      exact ⟨a::p,z,l,r,congrArg (List.cons a) e,congrArg (List.cons _) f,g,k⟩

/-- The join target is the right branch followed by the left one.
Every serialized answer must already have been possible in isolation. -/
def Apart (M : World S A V) (s : S) (L : Language A) (v : List A) :=
  ∀ u, L u → ∀ x y t, Mix M s u v x y t →
    x = replies M s u ∧ y = replies M s v ∧ Same M t (reach M (reach M s v) u)

def Compatible (M : World S A V) (s : S) (L R : Language A) :=
  ∀ v, R v → Apart M s L v

theorem Local.apart (h : Local M L s v) (closed : Prefixes L) : Apart M s L v := by
  induction v generalizing s with
  | nil =>
    intro u _ x y t run
    obtain ⟨e,k,rfl⟩ := noRight run
    exact ⟨e,k,Same.refl _ _⟩
  | cons b v ih =>
    intro u hu x y t run
    obtain ⟨p,z,l,r,rfl,rfl,rfl,k⟩ := firstRight run
    obtain ⟨ans,first,sw⟩ := h.1 p (closed _ _ hu)
    obtain ⟨r',d,e⟩ := k.move sw
    obtain ⟨f,g,j⟩ := ih h.2 _ hu _ _ _ (before p d)
    exact ⟨(congrArg (· ++ l) ans).trans (f.trans (h.1 _ hu).1.symm),
      by rw [first,g]; rfl,e.trans j⟩

theorem serial (M : World S A V) (s : S) (u v : List A) :
    Mix M s u v (replies M s u) (replies M (reach M s u) v) (reach M (reach M s u) v) := by
  simpa using before u (leftRun M (reach M s u) v).reverse

theorem Apart.exchange (h : Apart M s L v) (m : L u) :
    Same M (reach M (reach M s u) v) (reach M (reach M s v) u) :=
  (h _ m _ _ _ (serial M s u v)).2.2

theorem Apart.pass (h : Apart M s L [b]) : Permit M L s b := by
  intro u m
  have l := (h _ m _ _ _ (serial M s [b] u).reverse).1
  have r := (h _ m _ _ _ (serial M s u [b])).2.1
  exact ⟨l.symm,(List.cons.inj r).1,h.exchange m⟩

theorem Apart.tail (h : Apart M s L (b::v)) (p : Permit M L s b) :
    Apart M (M.next s b) L v := by
  intro u m x y t d
  obtain ⟨i,j,k⟩ := h u m _ _ _ (.right b d)
  exact ⟨i.trans (p u m).1,(List.cons.inj j).2,k⟩

theorem inevitable (c : Prefixes R) (h : Compatible M s L R) (m : R v) :
    Local M L s v := by
  induction v generalizing s R with
  | nil => trivial
  | cons b v ih =>
    have p := (h [b] (c [b] v m)).pass
    exact ⟨p,ih (R:=fun w => R (b::w)) (fun x y => c (b::x) y)
      (fun x z => (h _ z).tail p) m⟩

theorem greatest (cl : Prefixes L) (cr : Prefixes R) :
    Compatible M s L R ↔ ∀ v, R v → Local M L s v :=
  ⟨fun h _ => inevitable cr h,fun f _ m => (f _ m).apart cl⟩

theorem Compatible.flip (h : Compatible M s L R) : Compatible M s R L := by
  intro u m v z x y r w
  obtain ⟨f,g,k⟩ := h _ z _ m _ _ _ w.reverse
  exact ⟨g,f,k.trans ((h _ z).exchange m).symm⟩

end Koto.Braid
