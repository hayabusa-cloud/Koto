import BraidSynthesis

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

variable {Q : Type} {G : Menu Q A} {i j k : Q}

variable [BEq S] [LawfulBEq S] [BEq Q] [LawfulBEq Q] [BEq V] [LawfulBEq V]
  {d : Cover S} {e : Cover Q} {alpha : Cover A} {same : S → S → Bool}

-- Run the same permitted left program from the base and from the
-- right endpoint. Keep the second result of any matching pair.
def merge (M : World S A V) (G : Menu Q A) (d : Cover S) (e : Cover Q)
    (same : S → S → Bool) (i : Q) (s x y : S) : S :=
  let options := explore (product M M) G (cross d d) e (s,y) i
  match options.find? (fun z => same z.1.1 x) with
  | none => s
  | some z => z.1.2

omit [BEq V] [LawfulBEq V] in
theorem merged {x y : S} (ex : Exact M same) (l : words G i u)
    (r : Local M (words G i) s v) (le : Same M (reach M s u) x)
    (re : Same M (reach M s v) y) :
    Same M (merge M G d e same i s x y) (reach M (reach M s v) u) := by
  unfold merge
  dsimp only
  split
  next none =>
    obtain ⟨k,z⟩ := l
    have h : ((reach M s u,reach M y u),k) ∈
        explore (product M M) G (cross d d) e (s,y) i :=
      explored.mpr ⟨u,z,components _ _ _ _ _⟩
    exact absurd ((ex _ _).mpr le) (List.find?_eq_none.mp none _ h)
  next z h =>
    have check := List.find?_some h
    have a := (ex z.1.1 x).mp check
    obtain ⟨w,p,b⟩ := explored.mp (List.mem_of_find?_eq_some h)
    rw [components] at b
    have id := Prod.mk.inj b
    have c : Same M (reach M s w) (reach M s u) := by
      rw [id.1]
      exact a.trans le.symm
    rw [← id.2]
    exact (re.symm.reach w).trans (combine (wordClosed _ _) ⟨_,p⟩ l r c (Same.refl _ _))

/-- The noncomputable choice in the general factorization can be replaced
by finite graph search and actual residual endpoints. -/
def merger (M : World S A V) (G : Menu Q A) (s : S) (i : Q)
    (d : Cover S) (e : Cover Q) (alpha : Cover A) :
    Summary M s (words G i) (dual M s (words G i)) S S :=
  ⟨reach M s,reach M s,merge M G d e (equivalent M d alpha) i s,
    fun _ l _ r => merged (fun _ _ => equivalent_iff) l r (Same.refl _ _) (Same.refl _ _)⟩

-- Syntactic reduction and table building need no proofs at run time.
def normalize (M : World S A V) (d : Cover S) (alpha : Cover A) (s : S) :=
  (d.items.find? (equivalent M d alpha s)).getD s

omit [BEq Q] [LawfulBEq Q] in
theorem normal (M : World S A V) (d : Cover S) (alpha : Cover A) (s : S) :
    Same M s (normalize M d alpha s) := by
  unfold normalize
  cases e : d.items.find? (equivalent M d alpha s) with
  | none => exact Same.refl _ _
  | some t => exact equivalent_iff.mp (List.find?_some e)

omit [BEq Q] [LawfulBEq Q] in
theorem minimal : normalize M d alpha s = normalize M d alpha t ↔ Same M s t := by
  constructor
  · intro h
    have a := normal M d alpha s
    rw [h] at a
    exact a.trans (normal _ _ _ _).symm
  intro h
  have e : equivalent M d alpha s = equivalent M d alpha t := by
    funext q
    exact Bool.eq_iff_iff.mpr (by rw [equivalent_iff,equivalent_iff]
                                  exact ⟨h.symm.trans,h.trans⟩)
  unfold normalize
  rw [e]
  cases f : d.items.find? (equivalent M d alpha t) with
  | none =>
    exact absurd (equivalent_iff.mpr (Same.refl _ _)) (List.find?_eq_none.mp f _ (d.full t))
  | some y => rfl

end Koto.Braid
