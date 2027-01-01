import MastJoin

/-! Retarget an installed reporting tree. Every leaf report and every
merge, hence every intermediate value already stored, stays unchanged. -/
namespace Koto.MastFront
open MastCut MastTree

inductive Front : {X Y U D : Type} → Tree X Y U D → (X → U) → Type 1 where
  | tip {A B C F : Type} (send : A → C) : Front (.tip A B C F) send
  | fork {A B C F I J K H P Q : Type} {l : Tree A B I J} {r : Tree C F K H}
      {a b} : Front l a → Front r b → (merge : I → K → P) →
      Front (.fork P Q l r) (up a b merge)

inductive Return : {X Y U D : Type} → {t : Tree X Y U D} → {u : X → U} →
    Front t u → (X → D → Y) → Prop where
  | tip {A B C F : Type} (send : A → C) (read : A → F → B) : Return (.tip send) read
  | fork {A B C F I J K H P Q : Type} {l : Tree A B I J} {r : Tree C F K H}
      {a b p q} {leftSide : Front l a} {rightSide : Front r b} {merge : I → K → P} :
      Return leftSide p → Return rightSide q → (fan : I → K → Q → J × H) →
      Return (D:=Q) (.fork leftSide rightSide merge) (down a b p q fan)

inductive Check : {X Y U D : Type} → {t : Tree X Y U D} → {u : X → U} →
    Front t u → {E O : Type} → Task X E Y O → Prop where
  | tip {A B C F G H : Type} {s : Task A G B H} {send : A → C} :
      Fits s send F → Check (D:=F) (.tip send) s
  | fork {A B C F I J K H P Q G T : Type} {l : Tree A B I J} {r : Tree C F K H}
      {a b} {s : Task (A × C) G (B × F) T} {x : Front l a} {z : Front r b}
      {m : I → K → P} :
      Fits s (up a b m) Q → Check x (left s (up a b m)) → Check z (right s (up a b m)) →
      Check (D:=Q) (.fork x z m) s

variable {X Y U D E O : Type} {t : Tree X Y U D} {u : X → U}
  {r : X → D → Y} {v : Front t u} {f : Task X E Y O}

theorem freeze (h : Built t u r) : ∃ front : Front t u, Return front r := by
  induction h with
  | tip a p => exact ⟨.tip a,.tip _ _⟩
  | fork _ _ m fan il ir =>
    obtain ⟨l,h⟩ := il
    obtain ⟨r,k⟩ := ir
    exact ⟨.fork l r m,.fork h k fan⟩

theorem build (h : Return v r) : Built t u r := by
  induction h with
  | tip => exact .tip _ _
  | fork _ _ fan il ir => exact .fork il ir _ fan

theorem necessary (h : Return v r) (ok : Meets f u r) : Check v f := by
  induction h generalizing E O with
  | tip => exact .tip (fits ok)
  | @fork A B C F I J K H P Q l r a b p q x z merge hl hr fan il ir =>
    refine .fork (fits ok) (il ?_) (ir ?_)
    · obtain ⟨_,d,g⟩ := ok
      refine ⟨?_,fun m e => (fan m (b e.1) (d (merge m (b e.1)) e.2)).1,?_⟩
      · intro i j eq
        funext w
        simp only [left,← g,up,down,eq]
      intro i e
      exact congrArg Prod.fst (g (i,e.1) e.2)
    · obtain ⟨_,d,g⟩ := ok
      refine ⟨?_,fun n e => (fan (a e.1) n (d (merge (a e.1) n) e.2)).2,?_⟩
      · intro i j eq
        funext w
        simp only [right,← g,up,down,eq]
      intro i e
      exact congrArg Prod.snd (g (e.1,i) e.2)

def Install (front : Front t u) (s : Task X E Y O) :=
  ∃ read : X → D → Y, Return front read ∧ Meets s u read

theorem exact (x₀ : X) (e₀ : E) : Install v f ↔ Check v f := by
  refine ⟨fun ⟨_,p,h⟩ => necessary p h,?_⟩
  intro ok
  induction ok with
  | tip h =>
    obtain ⟨p,_,m⟩ := MastJoin.tip x₀ e₀ h
    exact ⟨p,.tip _ _,m⟩
  | fork h _ _ il ir =>
    obtain ⟨p,hp,hl⟩ := il x₀.1 (x₀.2,e₀)
    obtain ⟨q,hq,hr⟩ := ir x₀.2 (x₀.1,e₀)
    obtain ⟨fan,k⟩ := MastJoin.dispatch _ _ _ _ x₀.1 x₀.2 e₀ h hl hr
    exact ⟨_,.fork hp hq fan,k⟩

/-- With an undisclosed policy choice, require one installed decoder.
The capacity is for the union of residuals on each fiber. -/
def menu {I : Type} (s : I → Task X E Y O) : Task X (I × E) Y O :=
  ⟨fun x p => (s p.1).away x p.2,fun x p => (s p.1).here x p.2⟩

theorem hidden {I : Type} (pol : I → Task X E Y O) (i₀ : I) (x₀ : X) (e₀ : E) :
    (∃ read, Return v read ∧ ∀ i, Meets (pol i) u read) ↔ Check v (menu pol) := by
  rw [← exact x₀ (i₀,e₀)]
  constructor
  · rintro ⟨read,h,all⟩
    refine ⟨read,h,fun x y eq => funext fun p =>
      congrFun ((all p.1).1 x y eq) p.2,fun a p => (all p.1).2.choose a p.2,?_⟩
    exact fun x p => (all p.1).2.choose_spec x p.2
  rintro ⟨read,h,a,d,ok⟩
  exact ⟨read,h,fun i => ⟨fun x y eq => funext fun e =>
    congrFun (a x y eq) (i,e),fun b e => d b (i,e),fun x e => ok x (i,e)⟩⟩

end Koto.MastFront
