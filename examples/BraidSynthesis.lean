import BraidCheck

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

variable {Q : Type} {G : Menu Q A} {i j k : Q}

variable [BEq S] [LawfulBEq S] [BEq Q] [LawfulBEq Q] [BEq V] [LawfulBEq V]
  {d : Cover S} {e : Cover Q} {alpha : Cover A} {same : S → S → Bool}

def guardMenu (M : World S A V) (G : Menu Q A) (d : Cover S) (e : Cover Q)
    (alpha : Cover A) (same : S → S → Bool) (i : Q) : Menu S A :=
  fun q => (alpha.items.filter (allow M G d e same i q)).map fun a => (a,M.next q a)

theorem admits (ex : Exact M same) :
    (a,t) ∈ guardMenu M G d e alpha same i s ↔
      Permit M (words G i) s a ∧ M.next s a = t := by
  simp [guardMenu,allowed ex,alpha.full]
  exact ⟨fun ⟨_,h,e,f⟩ => e ▸ And.intro h f,fun ⟨h,f⟩ => ⟨a,h,rfl,f⟩⟩

theorem pathGuard (ex : Exact M same) :
    Path (guardMenu M G d e alpha same i) s v t ↔
      Local M (words G i) s v ∧ reach M s v = t := by
  induction v generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨trivial,rfl⟩
    rintro ⟨_,rfl⟩; exact .nil _
  | cons a v ih =>
    constructor
    · intro h
      cases h with
      | cons p w =>
        obtain ⟨o,rfl⟩ := (admits ex).mp p
        obtain ⟨a,b⟩ := ih.mp w
        exact ⟨⟨o,a⟩,b⟩
    rintro ⟨⟨o,k⟩,z⟩
    exact .cons ((admits ex).mpr ⟨o,rfl⟩) (ih.mpr ⟨k,z⟩)

theorem generated (ex : Exact M same) :
    words (guardMenu M G d e alpha same i) s = dual M s (words G i) := by
  funext v
  apply propext
  exact ⟨fun ⟨_,p⟩ => ((pathGuard ex).mp p).1,fun h => ⟨_,(pathGuard ex).mpr ⟨h,rfl⟩⟩⟩

/-- The synthesized policy is complete among all prefix-closed policies,
including policies with unbounded private memory. -/
theorem principal (ex : Exact M same) (cr : Prefixes R) :
    Compatible M s (words G i) R ↔
      Below R (words (guardMenu M G d e alpha same i) s) := by
  rw [generated ex]
  exact greatest (wordClosed _ _) cr

theorem refuse (ex : Exact M same) (cr : Prefixes R)
    (no : allow M G d e same i (reach M s v) b = false) (m : R (v ++ [b])) :
    ¬ Compatible M s (words G i) R := by
  intro ok
  have yes := (localAppend.mp (inevitable cr ok m)).2.1
  exact Bool.false_ne_true (no.symm.trans ((allowed ex).mpr yes))

-- Both machines are finite even when each permits infinitely many actions in sequence.
theorem pairSynthesis (M : World S A V) (G : Menu Q A) (s : S) (i : Q)
    (d : Cover S) (e : Cover Q) (alpha : Cover A) :
    let check := equivalent M d alpha
    let right := guardMenu M G d e alpha check i
    let left := guardMenu M right d d alpha check s
    Below (words G i) (words left s) ∧ Compatible M s (words left s) (words right s) ∧
      ∀ P Q, Prefixes P → Prefixes Q → Below (words left s) P → Below (words right s) Q →
        Compatible M s P Q → Below P (words left s) ∧ Below Q (words right s) := by
  have ex : Exact M (equivalent M d alpha) := fun _ _ => equivalent_iff
  dsimp only
  rw [generated ex,generated ex]
  refine ⟨enlarge (wordClosed _ _),?_,fun _ _ p q l r ok =>
    maximalPair (wordClosed _ _) p q l r ok⟩
  apply Compatible.flip
  apply (greatest (closedDual _ _ _) (closedDual _ _ _)).mpr
  exact fun _ x => x

end Koto.Braid
