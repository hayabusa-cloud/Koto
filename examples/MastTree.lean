import MastCut

/-! A typed full binary tree. Every subtree has its own input, output,
upstream and downstream alphabets. Internal nodes keep their incoming
reports. No node reads a grandchild or passes a closure over its input. -/
namespace Koto.MastTree
open MastCut

inductive Tree : Type → Type → Type → Type → Type 1 where
  | tip (X Y U D : Type) : Tree X Y U D
  | fork {X Y Z W L M R N : Type} (U D : Type)
      (l : Tree X Y L M) (r : Tree Z W R N) : Tree (X × Z) (Y × W) U D

variable {X E Y O U D Z W L M R N : Type}

def left (f : Task (X × Z) E (Y × W) O) (u : X × Z → U) : Task X (Z × E) Y (U × W) :=
  ⟨fun x p => (u (x,p.1),(f.here (x,p.1) p.2).2),fun x p => (f.here (x,p.1) p.2).1⟩

def right (f : Task (X × Z) E (Y × W) O) (u : X × Z → U) : Task Z (X × E) W (U × Y) :=
  ⟨fun z p => (u (p.1,z),(f.here (p.1,z) p.2).1),fun z p => (f.here (p.1,z) p.2).2⟩

/-- The entire machine has only two combinators at a branch. -/
def up (a : X → L) (b : Z → R) (merge : L → R → U) (v : X × Z) :=
  merge (a v.1) (b v.2)

def down (a : X → L) (b : Z → R) (p : X → M → Y) (q : Z → N → W)
    (fan : L → R → D → M × N) (v : X × Z) (d : D) :=
  let pair := fan (a v.1) (b v.2) d
  (p v.1 pair.1,q v.2 pair.2)

inductive Built : {X Y U D : Type} → Tree X Y U D → (X → U) → (X → D → Y) → Prop where
  | tip {A B C F : Type} (send : A → C) (read : A → F → B) : Built (.tip A B C F) send read
  | fork {A B C F I J K H P Q : Type} {l : Tree A B I J} {r : Tree C F K H}
      {a b p q} : Built l a p → Built r b q →
      (merge : I → K → P) → (fan : I → K → Q → J × H) →
      Built (.fork P Q l r) (up a b merge) (down a b p q fan)

/-- A semantic test involving only report partitions. Replies, local
mergers, downward dispatchers and leaf decoders are all eliminated. -/
inductive Budget : {X Y U D : Type} → Tree X Y U D → {E O : Type} →
    Task X E Y O → (X → U) → Prop where
  | tip {A B C F G H : Type} {s : Task A G B H} {send : A → C} :
      Fits s send F → Budget (.tip A B C F) s send
  | fork {A B C F I J K H P Q G T : Type} {l : Tree A B I J} {r : Tree C F K H}
      {s : Task (A × C) G (B × F) T} {send : A × C → P} {a b} :
      Fits s send Q → Budget l (left s send) a → Budget r (right s send) b →
      Budget (.fork P Q l r) s send

def Meets (f : Task X E Y O) (u : X → U) (read : X → D → Y) :=
  Out f u ∧ ∃ d : U → E → D, ∀ x e, read x (d (u x) e) = f.here x e

def Possible (t : Tree X Y U D) (f : Task X E Y O) (u : X → U) :=
  ∃ read : X → D → Y, Built t u read ∧ Meets f u read

theorem fits {f : Task X E Y O} {u : X → U} {read : X → D → Y} (h : Meets f u read) :
    Fits f u D := by
  obtain ⟨a,d,ok⟩ := h
  refine ⟨a,lower f u d ?_⟩
  intro x e e' eq
  rw [← ok,← ok,eq]

theorem sound {t : Tree X Y U D} {f : Task X E Y O} {u : X → U}
    (h : Possible t f u) : Budget t f u := by
  obtain ⟨read,built,ok⟩ := h
  induction built generalizing E O with
  | tip => exact .tip (fits ok)
  | @fork A B C F I J K H P Q l r a b p q bl br merge fan il ir =>
    refine .fork (fits ok) (il ?_) (ir ?_)
    · obtain ⟨_,d,g⟩ := ok
      refine ⟨?_,fun m e => (fan m (b e.1) (d (merge m (b e.1)) e.2)).1,?_⟩
      · intro x y h
        funext v
        simp only [left,← g,up,down,h]
      intro x e
      exact congrArg Prod.fst (g (x,e.1) e.2)
    · obtain ⟨_,d,g⟩ := ok
      refine ⟨?_,fun n e => (fan (a e.1) n (d (merge (a e.1) n) e.2)).2,?_⟩
      · intro x y h
        funext v
        simp only [right,← g,up,down,h]
      intro z e
      exact congrArg Prod.snd (g (e.1,z) e.2)

end Koto.MastTree
