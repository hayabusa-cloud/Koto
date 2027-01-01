import BraidGraph

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

/-- A peer may stop at every vertex. Nondeterminism is allowed. -/
abbrev Menu (Q A : Type) := Q → List (A × Q)

inductive Path {Q A : Type} (G : Menu Q A) : Q → List A → Q → Prop
  | nil (q : Q) : Path G q [] q
  | cons {i j k : Q} {a : A} {u : List A} :
      (a,j) ∈ G i → Path G j u k → Path G i (a::u) k

variable {Q : Type} {G : Menu Q A} {i j k : Q}

def words (G : Menu Q A) (i : Q) : Language A := fun w => ∃ j, Path G i w j

theorem Path.append (p : Path G i u j) (r : Path G j v k) : Path G i (u ++ v) k := by
  induction p with
  | nil => exact r
  | cons x _ ih => exact .cons x (ih r)

theorem Path.cut (p : Path G i (u ++ v) j) : ∃ k, Path G i u k ∧ Path G k v j := by
  induction u generalizing i with
  | nil => exact ⟨_,.nil _,p⟩
  | cons a u ih =>
    cases p with
    | cons e h =>
      obtain ⟨k,d,l⟩ := ih h
      exact ⟨k,.cons e d,l⟩

theorem wordClosed (G : Menu Q A) (i : Q) : Prefixes (words G i) := by
  rintro u v ⟨j,h⟩
  obtain ⟨k,l,_⟩ := Path.cut (u:=u) h
  exact ⟨k,l⟩

def edges (M : World S A V) (G : Menu Q A) (p : S × Q) : List (S × Q) :=
  (G p.2).map fun e => (M.next p.1 e.1,e.2)

theorem Path.follow {z : S × Q} (p : Path G i u j) (r : Arrives (edges M G) z (s,i)) :
    Arrives (edges M G) z (reach M s u,j) := by
  induction p generalizing s with
  | nil => exact r
  | @cons a b c x _ e _ ih =>
    exact ih (.more r (List.mem_map.mpr ⟨(x,b),e,rfl⟩))

theorem back {p : S × Q} (h : Arrives (edges M G) (s,i) p) :
    ∃ w, Path G i w p.2 ∧ reach M s w = p.1 := by
  induction h with
  | start => exact ⟨[],.nil _,rfl⟩
  | @more p t _ e ih =>
    obtain ⟨w,r,k⟩ := ih
    obtain ⟨⟨a,l⟩,d,rfl⟩ := List.mem_map.mp e
    exact ⟨w ++ [a],r.append (.cons d (.nil _)),by rw [reachAppend,k]; rfl⟩

variable [BEq S] [LawfulBEq S] [BEq Q] [LawfulBEq Q]

def explore (M : World S A V) (G : Menu Q A) (d : Cover S) (e : Cover Q)
    (s : S) (i : Q) := search (cross d e) (edges M G) (s,i)

theorem explored {d : Cover S} {e : Cover Q} {p : S × Q} :
    p ∈ explore M G d e s i ↔ ∃ w, Path G i w p.2 ∧ reach M s w = p.1 := by
  rw [explore,searched]
  refine ⟨back,?_⟩
  rintro ⟨w,h,u⟩
  have z := h.follow (M:=M) (s:=s) .start
  rwa [u] at z

end Koto.Braid
