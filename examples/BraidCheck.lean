import BraidMenu

namespace Koto.Braid
variable {S A V : Type}
variable {M : World S A V} {s q r t : S} {a b : A} {u v w : List A}
variable {L R : Language A}

variable {Q : Type} {G : Menu Q A} {i j k : Q}

/-- Equality of answers on legal words reduces to equality on each
outgoing edge after each legal prefix. -/
theorem compareEdges :
    (∀ u j, Path G i u j → replies M s u = replies M t u) ↔
    ∀ u j, Path G i u j → ∀ a k, (a,k) ∈ G j →
      M.answer (reach M s u) a = M.answer (reach M t u) a := by
  constructor
  · intro h u j p a k e
    have z := h _ _ (p.append (.cons e (.nil _)))
    rw [repliesAppend,repliesAppend,h _ _ p] at z
    exact (List.cons.inj (List.append_cancel_left z)).1
  intro h u j p
  induction p generalizing s t with
  | nil => rfl
  | @cons i j k a u e p ih =>
    have r : M.answer s a = M.answer t a := h [] _ (.nil _) _ _ e
    rw [replies,replies,r]
    exact congrArg (List.cons _) (ih fun w _ d => h (a::w) _ (.cons e d))

def free (e : Cover A) : Menu Unit A := fun _ => e.items.map fun a => (a,())

theorem unrestricted (e : Cover A) (u : List A) : Path (free e) () u () := by
  induction u with
  | nil => exact .nil _
  | cons a u ih => exact .cons (List.mem_map.mpr ⟨a,e.full _,rfl⟩) ih

/- A single search follows the two executions on the same peer path. -/
variable [BEq S] [LawfulBEq S] [BEq Q] [LawfulBEq Q] [BEq V] [LawfulBEq V]
  {d : Cover S} {e : Cover Q} {alpha : Cover A}

def compareFrom (M : World S A V) (G : Menu Q A) (d : Cover S) (e : Cover Q)
    (s t : S) (i : Q) (test : S → S → Bool) :=
  (explore (product M M) G (cross d d) e (s,t) i).all fun z =>
    test z.1.1 z.1.2 && (G z.2).all fun a => M.answer z.1.1 a.1 == M.answer z.1.2 a.1

theorem compared {test : S → S → Bool} :
    compareFrom M G d e s t i test = true ↔
      ∀ u, words G i u → replies M s u = replies M t u ∧
        test (reach M s u) (reach M t u) = true := by
  simp only [compareFrom,List.all_eq_true,explored,Bool.and_eq_true,beq_iff_eq]
  have atWord (u : List A) (j : Q) (p : Path G i u j) :
      ∃ w, Path G i w j ∧ reach (product M M) (s,t) w = (reach M s u,reach M t u) :=
    ⟨u,p,components _ _ _ _ _⟩
  constructor
  · intro h u hu
    refine ⟨?_,?_⟩
    · obtain ⟨j,p⟩ := hu
      apply (compareEdges (G:=G) (i:=i) (M:=M) (s:=s) (t:=t)).mpr _ u j p
      intro w k g a l r
      exact (h ((reach M s w,reach M t w),k) (atWord w k g)).2 (a,l) r
    obtain ⟨j,p⟩ := hu
    exact (h ((reach M s u,reach M t u),j) (atWord u j p)).1
  rintro h ⟨⟨x,y⟩,j⟩ ⟨u,p,z⟩
  rw [components] at z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  refine ⟨(h u ⟨j,p⟩).2,?_⟩
  rintro ⟨a,k⟩ r
  exact (compareEdges (G:=G) (i:=i) (M:=M) (s:=s) (t:=t)).mp
    (fun w j g => (h w ⟨j,g⟩).1) u j p a k r

def equivalent (M : World S A V) (d : Cover S) (alpha : Cover A) (s t : S) :=
  compareFrom M (free alpha) d ⟨[()],by simp⟩ s t () (fun _ _ => true)

theorem equivalent_iff : equivalent M d alpha s t = true ↔ Same M s t := by
  rw [equivalent,compared]
  exact ⟨fun h u => (h u ⟨(),unrestricted _ _⟩).1,fun h u _ => ⟨h u,rfl⟩⟩

def allow (M : World S A V) (G : Menu Q A) (d : Cover S) (e : Cover Q)
    (same : S → S → Bool) (i : Q) (s : S) (b : A) :=
  compareFrom M G d e s (M.next s b) i fun x y =>
    M.answer x b == M.answer s b && same (M.next x b) y

def Exact (M : World S A V) (same : S → S → Bool) :=
  ∀ x y, same x y = true ↔ Same M x y

theorem allowed {same : S → S → Bool} (ex : Exact M same) :
    allow M G d e same i s b = true ↔ Permit M (words G i) s b := by
  simp only [allow,compared,Bool.and_eq_true,beq_iff_eq,ex _ _,Permit,Slide]

end Koto.Braid
