import BraidMove

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

variable {Q : Type} {G : Menu Q A} {i j k : Q}

variable [BEq S] [LawfulBEq S] [BEq Q] [LawfulBEq Q]
  {d : Cover S} {e : Cover Q} {alpha : Cover A} {same : S → S → Bool}

variable {D : Type} {p h : D} {l r : S} {x y : List V}

theorem Fork.close (f : Fork M G i s j (.ready p l) (.ready h r) u v x y)
    (ex : Exact M same) {x' y' : List V} (history : Mix M s u v x' y' t) :
    x = x' ∧ y = y' ∧ Same M (merge M G d e same i s l r) t := by
  obtain ⟨a,b,c,k,rfl,rfl⟩ := f.invariant
  obtain ⟨rfl,rfl,m⟩ := b.apart (wordClosed _ _) _ ⟨j,a⟩ _ _ _ history
  exact ⟨rfl,rfl,(merged ex ⟨j,a⟩ b c k).trans m.symm⟩

-- Given only local words and a coordinated suffix, the specification
-- admits every interleaving at every fork. A refused request is at the
-- head of the suffix, with no earlier reply or speculative mutation.
abbrev Round (A : Type) := List A × List A × List A

inductive Series (M : World S A V) :
    S → List (Round A) → List (Round V) → S → Prop
  | done (s : S) : Series M s [] [] s
  | more {s t q : S} {u v w : List A} {x y : List V}
      {us : List (Round A)} {xs : List (Round V)} :
      Mix M s u v x y t → Series M (reach M t w) us xs q →
      Series M s ((u,v,w)::us) ((x,y,replies M t w)::xs) q

def Closes (M : World S A V) (s : S) (u v : List A) (x y : List V) (t : S) :=
  ∀ a b z, Mix M s u v a b z → x = a ∧ y = b ∧ Same M t z

inductive Sessions (M : World S A V) :
    S → List (Round A) → List (Round V) → S → Prop
  | done (s : S) : Sessions M s [] [] s
  | more {s t q : S} {u v w : List A} {x y : List V}
      {us : List (Round A)} {xs : List (Round V)} :
      Closes M s u v x y t → Sessions M (reach M t w) us xs q →
      Sessions M s ((u,v,w)::us) ((x,y,replies M t w)::xs) q

theorem cutover (f : Fork M G i s j (.ready p l) (.ready h r) u v x y)
    (ex : Exact M same) {us : List (Round A)} {xs : List (Round V)}
    (more : Sessions M (reach M (merge M G d e same i s l r) w) us xs q) :
    Sessions M s ((u,v,w)::us)
      ((x,y,replies M (merge M G d e same i s l r) w)::xs) q :=
  .more (t:=merge M G d e same i s l r) (fun _ _ _ z => f.close ex z) more

variable {us : List (Round A)} {xs ys : List (Round V)} {z : S}

omit [BEq S] [LawfulBEq S] in
theorem everySchedule (run : Sessions M s us xs t) (e : Same M s q)
    (spec : Series M q us ys z) : xs = ys ∧ Same M t z := by
  induction run generalizing q ys with
  | done =>
    cases spec
    exact ⟨rfl,e⟩
  | @more s t endState u v w x y us xs closes _ ih =>
    cases spec with
    | more mix more =>
      obtain ⟨_,a,k⟩ := mix.move e.symm
      obtain ⟨rfl,rfl,m⟩ := closes _ _ _ a
      have eq := m.trans k.symm
      obtain ⟨rfl,last⟩ := ih (eq.reach w) more
      exact ⟨by rw [eq w],last⟩

omit [BEq S] [LawfulBEq S] in
theorem inhabited (M : World S A V) (s : S) (us : List (Round A)) :
    ∃ xs t, Series M s us xs t := by
  induction us generalizing s with
  | nil => exact ⟨_,_,.done _⟩
  | cons p ps ih =>
    obtain ⟨u,v,w⟩ := p
    obtain ⟨_,_,rest⟩ := ih (reach M (reach M (reach M s u) v) w)
    exact ⟨_,_,.more (serial M s u v) rest⟩

end Koto.Braid
