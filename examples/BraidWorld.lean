import Init

/-! Local operations are total and may return rejection as a value.
Two states agree exactly when every later client receives the same
sequence of answers. No finite-state hypothesis is used here. -/
namespace Koto.Braid
variable {S A V : Type}

structure World (S A V : Type) where
  answer : S → A → V
  next : S → A → S

def replies (M : World S A V) : S → List A → List V
  | _,[] => []
  | s,a::u => M.answer s a :: replies M (M.next s a) u

def reach (M : World S A V) : S → List A → S
  | s,[] => s
  | s,a::u => reach M (M.next s a) u

def Same (M : World S A V) (s t : S) := ∀ u, replies M s u = replies M t u

variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}

theorem reachAppend (M : World S A V) (s : S) (u v : List A) :
    reach M s (u ++ v) = reach M (reach M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem repliesAppend (M : World S A V) (s : S) (u v : List A) :
    replies M s (u ++ v) = replies M s u ++ replies M (reach M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons _ _ ih => simp [replies,reach,ih]

theorem Same.refl (M : World S A V) (s : S) : Same M s s := fun _ => rfl
theorem Same.symm (e : Same M s t) : Same M t s := fun w => (e w).symm
theorem Same.trans (e : Same M s t) (f : Same M t q) : Same M s q :=
  fun w => (e w).trans (f w)
theorem Same.answer (e : Same M s t) (a : A) : M.answer s a = M.answer t a :=
  (List.cons.inj (e [a])).1
theorem Same.next (e : Same M s t) (a : A) : Same M (M.next s a) (M.next t a) :=
  fun w => (List.cons.inj (e (a::w))).2
theorem Same.reach (e : Same M s t) (u : List A) :
    Same M (reach M s u) (reach M t u) := by
  induction u generalizing s t with
  | nil => exact e
  | cons a _ ih => exact ih (e.next a)

abbrev Language (A : Type) := List A → Prop

def Prefixes (L : Language A) : Prop := ∀ x y, L (x ++ y) → L x

-- Slide one right action across an entire left word.
def Slide (M : World S A V) (s : S) (b : A) (u : List A) :=
  replies M s u = replies M (M.next s b) u ∧
  M.answer (reach M s u) b = M.answer s b ∧
  Same M (M.next (reach M s u) b) (reach M (M.next s b) u)

def Permit (M : World S A V) (L : Language A) (s : S) (b : A) :=
  ∀ u, L u → Slide M s b u

def Local (M : World S A V) (L : Language A) : S → List A → Prop
  | _,[] => True
  | s,b::v => Permit M L s b ∧ Local M L (M.next s b) v

variable {L : Language A}

theorem Permit.change (h : Permit M L s b) (e : Same M s t) : Permit M L t b := by
  intro z u
  obtain ⟨x,y,r⟩ := h z u
  exact ⟨(e z).symm.trans (x.trans (e.next b z)),
    ((e.reach z).answer b).symm.trans (y.trans (e.answer b)),
    ((e.reach z).next b).symm.trans (r.trans ((e.next b).reach z))⟩

theorem Local.change (h : Local M L s v) (e : Same M s t) : Local M L t v := by
  induction v generalizing s t with
  | nil => trivial
  | cons b v ih => exact ⟨Permit.change h.1 e,ih h.2 (e.next b)⟩

theorem localAppend :
    Local M L s (u ++ v) ↔ Local M L s u ∧ Local M L (reach M s u) v := by
  induction u generalizing s with
  | nil => simp [Local,reach]
  | cons a u ih => simp [Local,reach,ih,and_assoc]

theorem localPrefixes (M : World S A V) (L : Language A) (s : S) :
    Prefixes (Local M L s) := fun _ _ h => (localAppend.mp h).1

end Koto.Braid
