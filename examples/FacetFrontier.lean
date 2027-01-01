import FacetSynthesis

namespace Koto.Facet
open Braid
variable {Q E S A V : Type}

variable {T I H : Type} {x y z : Bag T} {tag : Bag T → Bag I} {view : Bag T → V}

/-- Only individual reports are finite. No bound on the population,
the answer type, the token alphabet or the number of reports. -/
inductive Batch : Bag T → Prop where
  | nil : Batch empty
  | push {x : Bag T} (h : Batch x) (t : T) : Batch (add x (one t))

def Merges (tag : Bag T → Bag I) :=
  ∀ x y, tag (add x y) = add (tag x) (tag y)

def Reads (tag : Bag T → Bag I) (view : Bag T → V) :=
  ∃ f : Bag I → V, ∀ x, Batch x → f (tag x) = view x

def Respects (tag : Bag T → Bag I) (view : Bag T → V) :=
  ∀ x, Batch x → ∀ t, tag x = tag (add x (one t)) → view x = view (add x (one t))

theorem absorb {α : Type} {a b : Bag α} :
    a = add a b ↔ part b a := by
  constructor
  · intro h t p
    have k : add a b t := .inr p
    rw [← h] at k
    exact k
  intro p
  exact funext fun t => propext ⟨Or.inl,fun e => e.elim id (p t)⟩

theorem freeze (m : Merges tag) (r : Respects tag view) (a : Batch x) (b : Batch y)
    (p : part (tag y) (tag x)) : Batch (add x y) ∧ view x = view (add x y) := by
  induction b with
  | nil =>
    have eq : add x empty = x := funext fun _ => or_false _
    rw [eq]
    exact ⟨a,rfl⟩
  | @push y h t ih =>
    rw [m] at p
    obtain ⟨k,e⟩ := ih (fun _ l => p _ (.inl l))
    rw [← addAssoc]
    refine ⟨.push k t,e.trans (r _ k _ ?_)⟩
    rw [m (add x y),absorb,m]
    exact fun _ u => .inl (p _ (.inr u))

theorem recover (m : Merges tag) : Reads tag view ↔ Respects tag view := by
  constructor
  · rintro ⟨f,h⟩ x a t eq
    rw [← h x a,← h _ (.push a t),eq]
  intro r
  classical
  let reach := fun q => ∃ x, Batch x ∧ tag x = q
  let back := fun q => if h : reach q then Classical.choose h else empty
  refine ⟨fun q => view (back q),fun x a => ?_⟩
  have u : reach (tag x) := ⟨x,a,rfl⟩
  have k : Batch (back (tag x)) ∧ tag (back (tag x)) = tag x := by
    simp only [back,dite_eq_left u]
    exact Classical.choose_spec u
  have l := (freeze m r k.1 a (by rw [k.2]; exact fun _ p => p)).2
  have h := (freeze m r a k.1 (by rw [k.2]; exact fun _ p => p)).2
  rw [addComm] at l
  exact l.trans h.symm

structure Critical (tag : Bag T → Bag I) (view : Bag T → V) where
  past : Bag T
  key : T
  finite : Batch past
  silent : tag past = tag (add past (one key))
  changed : view past ≠ view (add past (one key))

/-- Two edges can share a bit exactly when neither new key already
occurs on the other edge's low endpoint. -/
def Coloring (tag : Bag T → Bag I) (view : Bag T → V) (H : Type) :=
  ∃ color : Critical tag view → H, ∀ a b, color a = color b → ¬ a.past b.key

def augmented (tag : Bag T → Bag I) (extra : Bag T → Bag H) :=
  fun x => zipBits (tag x) (extra x)

theorem overlay {extra : Bag T → Bag H} (l : Merges tag) (r : Merges extra) :
    Merges (augmented tag extra) := by
  intro x y
  unfold augmented
  rw [l,r]
  funext i
  cases i <;> rfl

end Koto.Facet
