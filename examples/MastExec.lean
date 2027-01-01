import MastLaw

/-! The cache is typed by the installed tree. Its leaves retain their
own input. A fork sees two reports, never a child's private state. -/
namespace Koto.MastExec
open MastCut MastTree MastFront

variable {X Y E O U D : Type} {t : Tree X Y U D} {u : X → U}

def Cache : {A B C F : Type} → Tree A B C F → Type
  | _,_,_,_,.tip A _ _ _ => A
  | _,_,_,_,@Tree.fork _ _ _ _ I _ K _ _ _ l r => (I × Cache l) × (K × Cache r)

def Back : {A B C F : Type} → Tree A B C F → Type
  | _,_,_,_,.tip A B _ F => A → F → B
  | _,_,_,_,@Tree.fork _ _ _ _ I J K H _ F l r => (I → K → F → J × H) × Back l × Back r

def save {A B C F : Type} {tree : Tree A B C F} {a : A → C} :
    Front tree a → A → C × Cache tree
  | .tip send, x => (send x,x)
  | .fork l r m, (x,z) =>
    let left := save l x
    let right := save r z
    (m left.1 right.1,(left,right))

def resume : {A B C F : Type} → (tree : Tree A B C F) → Back tree → Cache tree → F → B
  | _,_,_,_,.tip _ _ _ _,p,x,d => p x d
  | _,_,_,_,@Tree.fork _ _ _ _ I J K H _ F l r,b,c,d =>
    let g : (I → K → F → J × H) × Back l × Back r := b
    let k : (I × Cache l) × (K × Cache r) := c
    let pair := g.1 k.1.1 k.2.1 d
    (resume l g.2.1 k.1.2 pair.1,resume r g.2.2 k.2.2 pair.2)

theorem report (v : Front t u) (x : X) : (save v x).1 = u x := by
  induction v with
  | tip => rfl
  | fork l r m il ir =>
    cases x
    simp only [save,up,il,ir]

def after (v : Front t u) (b : Back t) (x : X) (d : D) := resume t b (save v x).2 d

theorem code (v : Front t u) (b : Back t) : Return v (after v b) := by
  induction v with
  | tip =>
    exact .tip _ _
  | @fork A B C F I J K H P Q l r a b leftF rightF m il ir =>
    obtain ⟨fan,bl,br⟩ := b
    ·
      have eq : after (D:=Q) (.fork leftF rightF m) ((fan,bl,br) : Back (.fork P Q l r)) =
          down a b (after leftF bl) (after rightF br) fan := by
        funext x d
        cases x
        simp only [after,save,resume,down,report]
      rw [eq]
      exact .fork (il bl) (ir br) fan

theorem emit {v : Front t u} {p : X → D → Y} (h : Return v p) :
    ∃ b : Back t, after v b = p := by
  induction h with
  | tip _ read => exact ⟨read,rfl⟩
  | fork _ _ fan il ir =>
    obtain ⟨bl,rfl⟩ := il
    obtain ⟨br,rfl⟩ := ir
    refine ⟨(fan,bl,br),?_⟩
    funext x d
    cases x
    simp only [after,save,resume,down,report]

/-- Replace the entire return program after gathering reports.
The new answer and the outside action use the actual saved state. -/
def Hot (v : Front t u) (s : Task X E Y O) :=
  ∃ (b : Back t) (reply : U → E → D) (out : U → E → O), ∀ x e,
    let (i,c) := save v x
    out i e = s.away x e ∧ resume t b c (reply i e) = s.here x e

theorem retarget (v : Front t u) (s : Task X E Y O) (x₀ : X) (e₀ : E) :
    Hot v s ↔ Check v s := by
  rw [← MastFront.exact x₀ e₀]
  constructor
  · rintro ⟨b,d,out,h⟩
    have k (x e) := h x e
    simp only [report] at k
    refine ⟨_,code v b,fun x y eq => funext fun e => ?_,d,fun x e => (k x e).2⟩
    rw [← (k x e).1,← (k y e).1,eq]
  rintro ⟨p,r,h,d,m⟩
  obtain ⟨out,g⟩ := (principal _ _ x₀).mp h
  obtain ⟨b,rfl⟩ := emit r
  refine ⟨b,d,out,?_⟩
  intro x e
  simp only [report,g]
  exact ⟨rfl,m x e⟩

end Koto.MastExec
