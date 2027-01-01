import PennonContext

namespace Koto.Pennon
open Skiff
variable {E F P : Type}

/-- The linker can interleave private installations, but every new
public name requires an actual step by both parties. -/
inductive Linked (a : Plant E P) (b : Plant F P) : Mark E → Mark F → Prop where
  | start : Linked a b (empty E) (empty F)
  | left {x y i} : Linked a b x y → a.ready i x → a.view (add i x) = a.view x →
      Linked a b (add i x) y
  | right {x y j} : Linked a b x y → b.ready j y → b.view (add j y) = b.view y →
      Linked a b x (add j y)
  | both {x y i j} : Linked a b x y → a.ready i x → b.ready j y →
      a.view (add i x) = b.view (add j y) → Linked a b (add i x) (add j y)

inductive Chain (ok : Mark P → Prop) : Mark P → Prop where
  | start : Chain ok (empty P)
  | next {u i} : Chain ok u → ok (add i u) → Chain ok (add i u)

variable {a : Plant E P} {b : Plant F P} {x x' : Mark E} {y : Mark F} {s : Mark P}

theorem Plant.appear {i} (d : a.view (add i x) ≠ a.view x) :
    ∃ p, a.view (add i x) = add p (a.view x) := by
  cases e : a.name i with
  | none =>
    exact False.elim (d (by funext p; simp [view,add,or_and_right,exists_or,e]))
  | some j =>
    exact ⟨j,by funext p; simp [view,add,or_and_right,exists_or,e,eq_comm]⟩

theorem Linked.sound (h : Linked a b x y) :
    a.Reach x ∧ b.Reach y ∧ a.view x = b.view y ∧
      Chain (fun u => a.Public u ∧ b.Public u) (a.view x) := by
  induction h with
  | start => exact ⟨.stop _,.stop _,by simp,by rw [Plant.start]; exact .start⟩
  | left _ g e ih =>
    exact ⟨.more ih.1 g,ih.2.1,e.trans ih.2.2.1,by rw [e];exact ih.2.2.2⟩
  | right _ g e ih =>
    exact ⟨ih.1,.more ih.2.1 g,ih.2.2.1.trans e.symm,ih.2.2.2⟩
  | @both x y i j _ r t e ih =>
    refine ⟨.more ih.1 r,.more ih.2.1 t,e,?_⟩
    by_cases same : a.view (add i x) = a.view x
    · rw [same]; exact ih.2.2.2
    obtain ⟨p,d⟩ := Plant.appear same
    rw [d]
    exact .next ih.2.2.2 ⟨⟨_,.more ih.1 r,d⟩,⟨_,.more ih.2.1 t,e.symm.trans d⟩⟩

inductive Quiet (a : Plant E P) : Mark E → Mark E → Prop where
  | stop (x : Mark E) : Quiet a x x
  | more {u v i} : Quiet a u v → a.ready i v → a.view (add i v) = a.view v →
      Quiet a u (add i v)

theorem Quiet.left (g : Quiet a x x') (h : Linked a b x y) : Linked a b x' y := by
  induction g with
  | stop => exact h
  | more _ k e ih => exact .left ih k e

theorem Quiet.right {y'} (g : Quiet b y y') (h : Linked a b x y) : Linked a b x y' := by
  induction g with
  | stop => exact h
  | more _ k e ih => exact .right ih k e

/-- Stop a replay at the first new public action. This works from
every current hidden state, without predicting the other side's witness. -/
theorem Plant.offer {p} (d : ¬a.view x p) (g : a.Public (add p (a.view x))) :
    ∃ v i, Quiet a x v ∧ a.ready i v ∧ a.view (add i v) = add p (a.view x) := by
  obtain ⟨w,path,e⟩ := Plant.extend (v := x) g (fun _ z => Or.inr z)
  have seen : a.view w p := e.symm ▸ (show add p (a.view x) p from Or.inl rfl)
  have sub : Sub (a.view w) (add p (a.view x)) := by rw [e];exact fun _ k => k
  clear e
  induction path with
  | stop => contradiction
  | @more v i prev r ih =>
    have le : Sub (a.view v) (a.view (add i v)) :=
      fun _ ⟨j,t,n⟩ => ⟨j,Or.inr t,n⟩
    by_cases early : a.view v p
    · exact ih early (fun j t => sub j (le j t))
    have same {z} (l : Sub (a.view z) (a.view v)) (h : a.Run x z) :
        a.view z = a.view x := by
      apply funext; intro j; apply propext
      refine ⟨fun t => (sub j (le j (l j t))).resolve_left ?_,
        fun ⟨k,u,n⟩ => ⟨k,h.keep k u,n⟩⟩
      rintro rfl; exact early (l _ t)
    have slow {z} (h : a.Run x z) (l : Sub (a.view z) (a.view v)) : Quiet a x z := by
      induction h with
      | stop => exact .stop _
      | @more y j f k ih =>
        have ll : Sub (a.view y) (a.view v) :=
          fun q ⟨m,t,n⟩ => l q ⟨m,Or.inr t,n⟩
        exact .more (ih ll) k ((same l (.more f k)).trans (same ll f).symm)
    refine ⟨v,i,slow prev (fun _ k => k),r,?_⟩
    funext j; apply propext
    refine ⟨sub j,?_⟩
    rintro (rfl|⟨k,t,n⟩)
    · exact seen
    exact le _ ⟨k,prev.keep k t,n⟩

def Joint (a : Plant E P) (b : Plant F P) (s : Mark P) :=
  ∃ x y, Linked a b x y ∧ a.view x = s

theorem joint : Joint a b s ↔ Chain (fun u => a.Public u ∧ b.Public u) s := by
  constructor
  · rintro ⟨x,y,h,rfl⟩; exact h.sound.2.2.2
  intro h
  induction h with
  | start => exact ⟨_,_,.start,a.start⟩
  | @next u p _ g ih =>
    obtain ⟨x,y,l,rfl⟩ := ih
    by_cases d : a.view x p
    · refine ⟨x,y,l,?_⟩
      funext j; exact propext ⟨Or.inr,fun k => k.elim (fun e => e.symm ▸ d) id⟩
    have eq := l.sound.2.2.1
    obtain ⟨v,i,slow,r,k⟩ := Plant.offer d g.1
    obtain ⟨w,j,wait,t,m⟩ := Plant.offer (a := b) (x := y) (p := p)
      (by rwa [← eq]) (by rw [← eq]; exact g.2)
    rw [← eq] at m
    exact ⟨_,_,.both (wait.right (slow.left l)) r t (k.trans m.symm),k⟩

end Koto.Pennon
