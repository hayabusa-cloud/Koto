import BraidWeave

/-! Add a new writer to a tree of independent writers. At each join
keep one serial order for endpoints, and one order per possible last
writer for edges. A serial order still quantifies over arbitrary words. -/
namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q t : S} {a b : A} {u v w : List A}
variable {L R D E : Language A}

def unionOf (orders : List (Language A)) : Language A :=
  fun w => ∃ d, d ∈ orders ∧ d w

structure Coalition (M : World S A V) (s : S) where
  all : Language A
  serially : Language A
  orders : List (Language A)
  closed : Prefixes all
  simple : Prefixes serially
  safe : Below serially all
  spans : ∀ u, all u → ∃ w, serially w ∧ Same M (reach M s u) (reach M s w)
  tests : ∀ d, d ∈ orders → Prefixes d ∧ Below d all
  covers : Represents M s all (unionOf orders)

def alone (M : World S A V) (s : S) (L : Language A) (cl : Prefixes L) : Coalition M s where
  all := L
  serially := L
  orders := [L]
  closed := cl
  simple := cl
  safe := fun _ l => l
  spans := fun u l => ⟨u,l,.refl _ _⟩
  tests := by
    intro d h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨cl,fun _ m => m⟩
  covers := fun u _ l => ⟨u,⟨L,List.mem_cons_self,l⟩,.refl _ _⟩

variable (P Q : Coalition M s)

theorem orderTest {d : Language A}
    (m : d ∈ P.orders.map (blocks Q.serially)) :
    Prefixes d ∧ Below d (weave Q.all P.all) := by
  obtain ⟨f,e,rfl⟩ := List.mem_map.mp m
  refine ⟨blockClosed Q.simple (P.tests _ e).1,?_⟩
  rintro _ ⟨u,v,p,q,rfl⟩
  exact ⟨_,_,Q.safe _ p,(P.tests _ e).2 _ q,inOrder _ _⟩

theorem lastOrder (ok : Compatible M s P.all Q.all)
    (p : P.all (u ++ [a])) (r : Q.all v) (d : Weave u v w) :
    ∃ z, unionOf (P.orders.map (blocks Q.serially)) (z ++ [a]) ∧
      Same M (reach M s w) (reach M s z) := by
  obtain ⟨l,⟨f,mem,lm⟩,el⟩ := P.covers _ _ p
  obtain ⟨k,km,ek⟩ := Q.spans _ r
  refine ⟨k ++ l,⟨blocks Q.serially f,List.mem_map.mpr ⟨f,mem,rfl⟩,
    k,l ++ [a],km,lm,List.append_assoc _ _ _⟩,?_⟩
  rw [reachAppend]
  have pre := P.closed _ _ p
  exact (d.reorder P.closed Q.closed ok pre r).trans
    ((el.reach v).trans (((ok _ r).exchange ((P.tests f mem).2 _ ((P.tests f mem).1 _ _ lm))).trans
      (ek.reach l)))

def assemble (ok : Compatible M s P.all Q.all) : Coalition M s where
  all := weave P.all Q.all
  serially := blocks P.serially Q.serially
  orders := P.orders.map (blocks Q.serially) ++ Q.orders.map (blocks P.serially)
  closed := weaveClosed P.closed Q.closed
  simple := blockClosed P.simple Q.simple
  safe := by
    rintro _ ⟨u,v,l,r,rfl⟩
    exact ⟨_,_,P.safe _ l,Q.safe _ r,inOrder _ _⟩
  spans := by
    rintro w ⟨u,v,l,r,d⟩
    obtain ⟨i,pi,ei⟩ := P.spans _ l
    obtain ⟨j,qj,ej⟩ := Q.spans _ r
    refine ⟨i ++ j,⟨i,j,pi,qj,rfl⟩,?_⟩
    rw [reachAppend]
    exact (d.reorder P.closed Q.closed ok l r).trans ((ei.reach v).trans
      (((ok _ r).exchange (P.safe _ pi)).trans
        ((ej.reach i).trans ((ok _ (Q.safe _ qj)).exchange (P.safe _ pi)).symm)))
  tests := by
    intro d m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨c,t⟩ := orderTest P Q a
      refine ⟨c,fun u h => ?_⟩
      obtain ⟨v,w,p,q,d⟩ := t _ h
      exact ⟨_,_,q,p,d.flip⟩
    exact orderTest Q P a
  covers := by
    rintro w a ⟨u,v,l,r,d⟩
    rcases d.last with ⟨z,rfl,h⟩|⟨z,rfl,h⟩
    · obtain ⟨x,⟨f,m,a⟩,e⟩ := lastOrder P Q ok l r h
      exact ⟨x,⟨f,List.mem_append.mpr (.inl m),a⟩,e⟩
    obtain ⟨x,⟨f,m,a⟩,e⟩ := lastOrder Q P ok.flip r l h.flip
    exact ⟨x,⟨f,List.mem_append.mpr (.inr m),a⟩,e⟩

theorem linearOrders (ok : Compatible M s P.all Q.all) :
    (assemble P Q ok).orders.length = P.orders.length + Q.orders.length := by
  simp [assemble]

theorem serialTests : dual M s P.all = dual M s (unionOf P.orders) := by
  apply compress P.closed _ _ P.covers
  · rintro u v ⟨f,m,z⟩
    exact ⟨f,m,(P.tests _ m).1 _ _ z⟩
  rintro _ ⟨f,m,z⟩
  exact (P.tests _ m).2 _ z

theorem admitCoalition (cr : Prefixes R) :
    Compatible M s P.all R ↔ ∀ d, d ∈ P.orders → Compatible M s d R := by
  have c : Prefixes (unionOf P.orders) := by
    rintro u v ⟨f,m,z⟩
    exact ⟨f,m,(P.tests _ m).1 _ _ z⟩
  have h : Compatible M s P.all R ↔ Compatible M s (unionOf P.orders) R := by
    rw [greatest P.closed cr,greatest c cr]
    change Below R (dual M s P.all) ↔ Below R (dual M s (unionOf P.orders))
    rw [serialTests]
  rw [h]
  constructor
  · exact fun k d m v p u q => k _ p _ ⟨d,m,q⟩
  rintro k v p u ⟨d,m,q⟩
  exact k d m _ p _ q

end Koto.Braid
