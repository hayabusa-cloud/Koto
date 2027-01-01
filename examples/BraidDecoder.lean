import BraidRights

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

variable {X Y : Type} {left : List A → X} {right : List A → Y}

def Separates (M : World S A V) (s : S) (L : Language A) (send : List A → X) :=
  ∀ u v, L u → L v → send u = send v → Same M (reach M s u) (reach M s v)

def Decodes (M : World S A V) (s : S) (L R : Language A)
    (left : List A → X) (right : List A → Y) :=
  ∃ join : X → Y → S, ∀ u, L u → ∀ v, R v →
    Same M (join (left u) (right v)) (reach M (reach M s v) u)

theorem both (cl : Prefixes L) (cr : Prefixes R) (ok : Compatible M s L R)
    (l0 : L []) (r0 : R []) :
    Decodes M s L R left right ↔ Separates M s L left ∧ Separates M s R right := by
  classical
  constructor
  · rintro ⟨join,d⟩
    let g : Summary M s L R X Y := ⟨left,right,join,d⟩
    exact ⟨fun _ _ => leftNecessary g r0,fun _ _ => rightNecessary g l0⟩
  rintro ⟨l,r⟩
  let hit := fun x y => ∃ z : List A × List A,
    L z.1 ∧ R z.2 ∧ left z.1 = x ∧ right z.2 = y
  let merge := fun z : List A × List A => reach M (reach M s z.2) z.1
  refine ⟨fun x y => if e : hit x y then merge (Classical.choose e) else s,?_⟩
  intro u p v h
  have e : hit (left u) (right v) := ⟨(u,v),p,h,rfl,rfl⟩
  dsimp only
  rw [dite_eq_left e]
  obtain ⟨a,b,i,j⟩ := Classical.choose_spec e
  exact combine cl a p (inevitable cr ok b) (l _ _ a p i) (r _ _ b h j)

/-- No monitor state beyond the local residual is required to decide
whether an additional request can still be isolated. -/
theorem stillOpen {v' : List A} (h : Local M L s v) (h' : Local M L s v')
    (e : Same M (reach M s v) (reach M s v')) :
    Local M L s (v ++ w) ↔ Local M L s (v' ++ w) :=
  (continuation h e).trans (continuation h' (Same.refl _ _)).symm

-- A synchronized product of application components runs each command
-- against both and returns both replies.
variable {D W : Type}

def product (M : World S A V) (N : World D A W) : World (S × D) A (V × W) where
  answer x i := (M.answer x.1 i,N.answer x.2 i)
  next x i := (M.next x.1 i,N.next x.2 i)

variable {N : World D A W} {d e : D}

theorem components (M : World S A V) (N : World D A W) (s : S) (d : D) (u : List A) :
    reach (product M N) (s,d) u = (reach M s u,reach N d u) := by
  induction u generalizing s d with
  | nil => rfl
  | cons a u ih => exact ih _ _

theorem paired (u : List A) :
    replies (product M N) (s,d) u = replies (product M N) (t,e) u ↔
      replies M s u = replies M t u ∧ replies N d u = replies N e u := by
  induction u generalizing s t d e with
  | nil => simp [replies]
  | cons a u ih =>
    simp only [replies,List.cons.injEq]
    change ((M.answer s a,N.answer d a) = (M.answer t a,N.answer e a) ∧
      replies (product M N) (M.next s a,N.next d a) u =
      replies (product M N) (M.next t a,N.next e a) u) ↔ _
    rw [ih,Prod.mk.injEq]
    simp [and_assoc,and_left_comm]

theorem pairedSame :
    Same (product M N) (s,d) (t,e) ↔ Same M s t ∧ Same N d e := by
  exact ⟨fun h => ⟨fun w => ((paired w).mp (h w)).1,fun w => ((paired w).mp (h w)).2⟩,
    fun h w => (paired w).mpr ⟨h.1 w,h.2 w⟩⟩

theorem pairedSlide :
    Slide (product M N) (s,d) a u ↔ Slide M s a u ∧ Slide N d a u := by
  simp only [Slide,components]
  change (replies (product M N) (s,d) u =
      replies (product M N) (M.next s a,N.next d a) u ∧
      (M.answer (reach M s u) a,N.answer (reach N d u) a) =
      (M.answer s a,N.answer d a) ∧
      Same (product M N) (M.next (reach M s u) a,N.next (reach N d u) a)
        (reach (product M N) (M.next s a,N.next d a) u)) ↔ _
  rw [components,pairedSame,paired,Prod.mk.injEq]
  simp [and_assoc,and_left_comm]

theorem intersect :
    Local (product M N) L (s,d) v ↔ Local M L s v ∧ Local N L d v := by
  induction v generalizing s d with
  | nil => simp [Local]
  | cons a v ih =>
    have p : Permit (product M N) L (s,d) a ↔ Permit M L s a ∧ Permit N L d a :=
      ⟨fun h => ⟨fun u l => (pairedSlide.mp (h _ l)).1,
        fun u l => (pairedSlide.mp (h _ l)).2⟩,fun h u l => pairedSlide.mpr ⟨h.1 u l,h.2 u l⟩⟩
    simp only [Local,p]
    rw [show (product M N).next (s,d) a = (M.next s a,N.next d a) from rfl,ih]
    simp [and_assoc,and_left_comm]

end Koto.Braid
