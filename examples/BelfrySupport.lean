import CairnCut

/-! Missing observations are positive resources for an obstruction.
A derivation accumulates exactly the list of channels or orders whose
absence it uses. Histories, gates and names can all be infinite. -/
namespace Koto.Belfry
open Cairn
variable {F X J : Type}

abbrev Policy (F : Type) := F → Prop
abbrev Family (F X : Type) := List F → Theory X
def misses (p : Policy F) (l : List F) := ∀ a ∈ l, ¬ p a
def active (g : Family F X) (p : Policy F) : Theory X :=
  fun x y b => ∃ l, g l x y b ∧ misses p l

inductive Walk (g : Family F X) : List F → Theory X where
  | idle (x) : Walk g [] x x false
  | edge {l x y b} (u : g l x y b) : Walk g l x y b
  | back {l x y b} (h : Walk g l x y b) : Walk g l y x b
  | step {l r x y z b c} (a : Walk g l x y b) (t : Walk g r y z c) :
      Walk g (l ++ r) x z (b ^^ c)

variable {p : Policy F} {g : Family F X} {x y : X} {b : Bool}

theorem append {l r : List F} :
    misses p (l ++ r) ↔ misses p l ∧ misses p r := by
  simp [misses,List.mem_append,or_imp,forall_and]

theorem expose {l : List F} (h : Walk g l x y b) (u : misses p l) :
    Path (active g p) x y b := by
  induction h with
  | idle => exact .idle _
  | edge e => exact .edge ⟨_,e,u⟩
  | back _ ih => exact .back (ih u)
  | step _ _ ih jh => exact .step (ih (append.mp u).1) (jh (append.mp u).2)

theorem collect (h : Path (active g p) x y b) :
    ∃ l, Walk g l x y b ∧ misses p l := by
  induction h with
  | idle => exact ⟨[],.idle _,by simp [misses]⟩
  | edge e =>
    obtain ⟨l,v,u⟩ := e
    exact ⟨l,.edge v,u⟩
  | back _ ih =>
    obtain ⟨l,v,u⟩ := ih
    exact ⟨l,.back v,u⟩
  | step _ _ ih jh =>
    obtain ⟨l,v,u⟩ := ih
    obtain ⟨r,w,z⟩ := jh
    exact ⟨l++r,.step v w,append.mpr ⟨u,z⟩⟩

abbrev Clauses (F : Type) := List F → Prop
def loss (g : Family F X) : Clauses F := fun l => ∃ x, Walk g l x x true
def meets (p : Policy F) (c : Clauses F) := ∀ l, c l → ∃ a ∈ l, p a

theorem obstruction :
    Clean (active g p) ↔ meets p (loss g) := by
  classical
  constructor
  · rintro c l ⟨i,h⟩
    exact Classical.byContradiction fun n =>
      c i (expose h (fun a u v => n ⟨a,u,v⟩))
  intro ok i h
  obtain ⟨l,v,u⟩ := collect h
  obtain ⟨a,w,t⟩ := ok l ⟨i,v⟩
  exact u a w t

def decline (l : List F) : Policy F := fun a => a ∉ l

theorem antitone {q : Policy F} (lt : ∀ a, p a → q a)
    (h : Path (active g q) x y b) : Path (active g p) x y b := by
  obtain ⟨l,u,v⟩ := collect h
  exact expose u (fun i w k => v i w (lt i k))

def admits (g : Family F X) (s : J → X) (p : Policy F) (a : J → Bool) :=
  extendsBits (active g p) s a

/-- Hide private names before choosing any resources. A disconnected
inconsistency remains a clause even at an empty interface. -/
def project (g : Family F X) (s : J → X) : Family F J :=
  fun l i j b => Walk g l (s i) (s j) b

theorem hide (s : J → X) (a : J → Bool) :
    admits g s p a ↔ meets p (loss g) ∧ obey (active (project g s) p) a := by
  have eq : active (project g s) p = included (active g p) s := by
    funext i j d
    exact propext ⟨fun ⟨_,h,v⟩ => expose h v,collect⟩
  rw [admits,extendsBits,extension,obstruction,eq]

end Koto.Belfry
