import BraidEdge

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R D E : Language A}

theorem fromEnd {P : List A → Prop} (base : P [])
    (step : ∀ u a, P u → P (u ++ [a])) (w : List A) : P w := by
  have f (l : List A) : P l.reverse := by
    induction l with
    | nil => exact base
    | cons a l ih => rw [List.reverse_cons]; exact step _ _ ih
  simpa using f w.reverse

theorem fromLast (h : ∀ u a, L (u ++ [a]) → L u) : Prefixes L := by
  intro u
  apply fromEnd
  · simp
  intro v a ih e
  rw [← List.append_assoc] at e
  exact ih (h _ _ e)

theorem unsnoc (h : u ++ [a] = v ++ [b]) : u = v ∧ a = b := by
  have e := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at e
  exact ⟨by simpa using congrArg List.reverse e.2,e.1⟩

inductive Weave : List A → List A → List A → Prop
  | empty : Weave [] [] []
  | left {u v w : List A} (a : A) : Weave u v w → Weave (u ++ [a]) v (w ++ [a])
  | right {u v w : List A} (a : A) : Weave u v w → Weave u (v ++ [a]) (w ++ [a])

theorem Weave.flip (d : Weave u v w) : Weave v u w := by
  induction d with
  | empty => exact .empty
  | left a _ ih => exact .right a ih
  | right a _ ih => exact .left a ih

theorem Weave.last (d : Weave u v (w ++ [a])) :
    (∃ l, u = l ++ [a] ∧ Weave l v w) ∨ (∃ r, v = r ++ [a] ∧ Weave u r w) := by
  generalize eq : w ++ [a] = z at d
  cases d with
  | empty => simp at eq
  | left b e =>
    obtain ⟨rfl,rfl⟩ := unsnoc eq
    exact .inl ⟨_,rfl,e⟩
  | right b e =>
    obtain ⟨rfl,rfl⟩ := unsnoc eq
    exact .inr ⟨_,rfl,e⟩

theorem inOrder (u v : List A) : Weave u v (u ++ v) := by
  induction v using fromEnd with
  | base =>
    rw [List.append_nil]
    induction u using fromEnd with
    | base => exact .empty
    | step u a ih => exact .left a ih
  | step v a ih =>
    rw [← List.append_assoc]
    exact .right a ih

def weave (L R : Language A) : Language A := fun w => ∃ u v, L u ∧ R v ∧ Weave u v w
def blocks (L R : Language A) : Language A := fun w => ∃ u v, L u ∧ R v ∧ w = u ++ v

theorem weaveClosed (cl : Prefixes L) (cr : Prefixes R) : Prefixes (weave L R) := by
  apply fromLast
  rintro w a ⟨u,v,l,r,d⟩
  rcases d.last with ⟨z,rfl,h⟩|⟨z,rfl,h⟩
  · exact ⟨_,_,cl _ _ l,r,h⟩
  exact ⟨_,_,l,cr _ _ r,h⟩

theorem blockClosed (cl : Prefixes L) (cr : Prefixes R) : Prefixes (blocks L R) := by
  apply fromLast
  rintro w a ⟨u,v,l,r,e⟩
  induction v using fromEnd with
  | base =>
    rw [List.append_nil] at e
    subst u
    exact ⟨_,_,cl _ _ l,r,(List.append_nil _).symm⟩
  | step v b _ =>
    rw [← List.append_assoc] at e
    obtain ⟨rfl,rfl⟩ := unsnoc e
    exact ⟨_,_,l,cr _ _ r,rfl⟩

theorem Weave.reorder (h : Weave u v w) (cl : Prefixes L) (cr : Prefixes R)
    (ok : Compatible M s L R) (l : L u) (r : R v) :
    Same M (reach M s w) (reach M (reach M s u) v) := by
  induction h with
  | empty => exact .refl _ _
  | @left u v w a _ ih =>
    have z := (ih (cl _ _ l) r).trans ((ok _ r).exchange (cl _ _ l))
    rw [reachAppend]
    apply Same.trans _ ((ok _ r).exchange l).symm
    rw [reachAppend]
    exact z.reach _
  | right a _ ih =>
    rw [reachAppend,reachAppend]
    exact (ih l (cr _ _ r)).reach _

end Koto.Braid
