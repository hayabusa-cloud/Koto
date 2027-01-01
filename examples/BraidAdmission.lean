import BraidLink

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R D E : Language A}

theorem everyEdge {I : Type} {G : Menu I A} {i : I} (cl : Prefixes L) :
    Compatible M s L (words G i) ↔
    ∀ u j, Path G i u j → ∀ a k, (a,k) ∈ G j → Permit M L (reach M s u) a := by
  rw [greatest cl (wordClosed _ _)]
  constructor
  · intro h u j p a k e
    exact (localAppend.mp (h _ ⟨_,p.append (.cons e (.nil _))⟩)).2.1
  rintro h u ⟨j,p⟩
  induction p generalizing s with
  | nil => trivial
  | @cons i j k b w e z ih =>
    exact ⟨h [] _ (.nil _) _ _ e,ih fun v _ d => h (b::v) _ (.cons e d)⟩

variable {P Q : Coalition M s} [BEq S] [LawfulBEq S] [BEq V] [LawfulBEq V]
    {d : Cover S} {same : S → S → Bool}

def pairOK (M : World S A V) (d : Cover S) (same : S → S → Bool)
    (s : S) (p r : Script A) : Bool :=
  letI := r.eqv
  (explore M r.menu d r.nodes s r.start).all fun z =>
    (r.menu z.2).all fun e => accepts M d same p z.1 e.1

theorem pairExact (ex : Exact M same) (p r : Script A) :
    pairOK M d same s p r = true ↔ Compatible M s (denotes p) (denotes r) := by
  letI := r.eqv
  unfold denotes
  rw [everyEdge (wordClosed _ _)]
  simp only [pairOK,List.all_eq_true,explored,acceptance p ex]
  constructor
  · intro h u j b a k e
    exact h (reach M s u,j) ⟨u,b,rfl⟩ (a,k) e
  rintro h ⟨q,j⟩ ⟨u,b,e⟩ ⟨a,k⟩ f
  change reach M s u = q at e
  subst q
  exact h _ _ b _ _ f

def linkable (M : World S A V) (d : Cover S) (same : S → S → Bool)
    (s : S) (ps rs : List (Script A)) : Bool :=
  ps.all fun p => rs.all fun r => pairOK M d same s p r

theorem linkExact (ex : Exact M same) (p : Code P) (r : Code Q) :
    linkable M d same s p.orders r.orders = true ↔ Compatible M s P.all Q.all := by
  rw [crosses,← p.exactList,← r.exactList]
  simp only [linkable,List.all_eq_true,pairExact ex,List.mem_map]
  constructor
  · rintro h _ ⟨i,m,rfl⟩ _ ⟨j,n,rfl⟩
    exact h i m j n
  exact fun h i m j n => h _ ⟨i,m,rfl⟩ _ ⟨j,n,rfl⟩

def tryLink (d : Cover S) (alpha : Cover A) (p : Code P) (r : Code Q) :
    Option (Σ T : Coalition M s, Code T) :=
  if h : linkable M d (equivalent M d alpha) s p.orders r.orders then
    let ok := (linkExact (fun _ _ => equivalent_iff) p r).mp h
    some ⟨assemble P Q ok,link p r ok⟩
  else none

theorem linked {alpha : Cover A} (p : Code P) (r : Code Q) :
    (tryLink d alpha p r).isSome = true ↔ Compatible M s P.all Q.all := by
  rw [← linkExact (d:=d) (same:=equivalent M d alpha) (fun _ _ => equivalent_iff) p r]
  unfold tryLink
  split <;> simp_all

theorem nextIssue (ex : Exact M same) (p : Code P)
    (m : Local M P.all s v) (e : Same M (reach M s v) q) :
    issue M d same p.orders q a = true ↔ Permit M P.all q a := by
  rw [issued p ex]
  have eq := serialTests P
  have h : Local M (unionOf P.orders) s v := Eq.mp (congrFun eq v) m
  have c := (continuation (w:=[a]) h e).symm.trans
    ((iff_of_eq (congrFun eq.symm _)).trans (continuation m e))
  simpa [Local] using c

variable {n k : Nat} [NeZero k] {W : World (Fin n) (Fin k) V}
    {z t' : Fin n} {T : Coalition W z} {b' : Fin k} {u' : List (Fin k)}

def serveGroup (W : World (Fin n) (Fin k) V) (orders : List (Script (Fin k))) :=
  let eq := equivalent W (indices n) (indices k)
  flat fun q a => (issue W (indices n) eq orders q a,W.answer q a,W.next q a)

theorem groupCost (p : Code T)
    (m : Local W T.all z u') (e : Same W (reach W z u') t') :
    let c := read (serveGroup W p.orders) (index t' b')
    c.2 = 1 ∧ (c.1.1 = true ↔ Permit W T.all t' b') ∧
      (c.1.2,c.2) = read (direct W) (index t' b') := by
  simp only [serveGroup,direct,one]
  exact ⟨trivial,nextIssue (fun _ _ => equivalent_iff) p m e,trivial⟩

end Koto.Braid
