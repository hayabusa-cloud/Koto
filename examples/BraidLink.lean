import BraidChain

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R D E : Language A}

variable {P Q : Coalition M s}

structure Code (P : Coalition M s) where
  serially : Script A
  orders : List (Script A)
  base : denotes serially = P.serially
  exactList : orders.map denotes = P.orders

def singletonCode (M : World S A V) (s : S) (p : Script A) :
    Code (alone M s (denotes p) (wordClosed _ _)) :=
  ⟨p,[p],rfl,rfl⟩

def link (p : Code P) (q : Code Q) (ok : Compatible M s P.all Q.all) :
    Code (assemble P Q ok) where
  serially := thenRun p.serially q.serially
  orders := p.orders.map (thenRun q.serially) ++ q.orders.map (thenRun p.serially)
  base := by rw [denoteThen,p.base,q.base]; rfl
  exactList := by
    change _ = P.orders.map (blocks Q.serially) ++ Q.orders.map (blocks P.serially)
    rw [← p.exactList,← q.exactList]
    simp [List.map_map,Function.comp_def,denoteThen,p.base,q.base]

theorem crosses :
    Compatible M s P.all Q.all ↔
      ∀ l, l ∈ P.orders → ∀ r, r ∈ Q.orders → Compatible M s l r := by
  rw [admitCoalition P Q.closed]
  constructor
  · exact fun h l a r b => ((admitCoalition Q (P.tests _ a).1).mp (h l a).flip _ b).flip
  exact fun h l a => ((admitCoalition Q (P.tests _ a).1).mpr (fun r b => (h l a r b).flip)).flip

variable [BEq S] [LawfulBEq S] [BEq V] [LawfulBEq V]
  {d : Cover S} {alpha : Cover A} {same : S → S → Bool}

def accepts (M : World S A V) (d : Cover S) (same : S → S → Bool)
    (p : Script A) (s : S) (a : A) : Bool :=
  letI := p.eqv
  allow M p.menu d p.nodes same p.start s a

theorem acceptance (p : Script A) (ex : Exact M same) :
    accepts M d same p s a = true ↔ Permit M (denotes p) s a := by
  letI := p.eqv
  exact allowed ex

def issue (M : World S A V) (d : Cover S) (same : S → S → Bool)
    (ps : List (Script A)) (s : S) (a : A) : Bool :=
  ps.all fun p => accepts M d same p s a

theorem issued (p : Code P) (ex : Exact M same) :
    issue M d same p.orders t a = true ↔ Permit M (unionOf P.orders) t a := by
  rw [issue,List.all_eq_true,← p.exactList]
  constructor
  · rintro h u ⟨l,m,r⟩
    obtain ⟨q,z,rfl⟩ := List.mem_map.mp m
    exact (acceptance _ ex).mp (h q z) u r
  exact fun h q z => (acceptance _ ex).mpr fun u r =>
    h u ⟨_,List.mem_map.mpr ⟨q,z,rfl⟩,r⟩

/-- No access to a peer's menu or history after generation. -/
def dispatch (M : World S A V) (d : Cover S) (alpha : Cover A) (same : S → S → Bool)
    (ps : List (Script A)) : Menu S A := fun t =>
  (alpha.items.filter (issue M d same ps t)).map fun a => (a,M.next t a)

theorem dispatchPath (p : Code P) (ex : Exact M same) :
    Path (dispatch M d alpha same p.orders) q u t ↔
      Local M (unionOf P.orders) q u ∧ reach M q u = t := by
  induction u generalizing q with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨trivial,rfl⟩
    rintro ⟨_,rfl⟩; exact .nil _
  | cons a u ih =>
    constructor
    · intro h
      cases h with
      | cons e z =>
        obtain ⟨b,m,k⟩ := List.mem_map.mp e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
        obtain ⟨r,h⟩ := ih.mp z
        exact ⟨⟨(issued p ex).mp (List.mem_filter.mp m).2,r⟩,h⟩
    rintro ⟨⟨m,z⟩,h⟩
    exact .cons (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨alpha.full _,(issued p ex).mpr m⟩,rfl⟩)
      (ih.mpr ⟨z,h⟩)

theorem compiledGroup (p : Code P) (ex : Exact M same) :
    words (dispatch M d alpha same p.orders) s = dual M s P.all := by
  rw [serialTests]
  funext u
  apply propext
  exact ⟨fun ⟨_,h⟩ => ((dispatchPath p ex).mp h).1,
    fun h => ⟨_,(dispatchPath p ex).mpr ⟨h,rfl⟩⟩⟩

theorem groupPrincipal (p : Code P) (ex : Exact M same) (cr : Prefixes R) :
    Compatible M s P.all R ↔ Below R (words (dispatch M d alpha same p.orders) s) := by
  rw [compiledGroup p ex]
  exact greatest P.closed cr

end Koto.Braid
