import TernLive

namespace Koto.Tern
open Braid Script
variable {E V K X A : Type}

/-- To refute a path it suffices that one class of tied occurrences
rules out every version. Choices in different classes are independent. -/
def Blocks (r : Scope E) (l : List A) (name : A → E) (refuse : A → V → Prop) :=
  ∃ e, ∀ v, ∃ a ∈ l, r.tie e (name a) ∧ refuse a v

theorem block (r : Scope E) (l : List A) (name : A → E) (refuse : A → V → Prop) :
    Blocks r l name refuse ↔
      ∀ u, Respects r u → ∃ a ∈ l, refuse a (u (name a)) := by
  classical
  constructor
  · rintro ⟨e,s⟩ u g
    obtain ⟨a,m,t,h⟩ := s (u e)
    exact ⟨a,m,(g _ _ t) ▸ h⟩
  intro all
  apply Classical.byContradiction
  intro n
  let ok := fun e v => ¬∃ a ∈ l, r.tie e (name a) ∧ refuse a v
  have avail (e : E) : ∃ v, ok e v := Classical.not_forall.mp (fun x => n ⟨e,x⟩)
  let pick := fun q : {p : V → Prop // ∃ v, p v} => q.property.choose
  let choice := fun e => pick ⟨ok e,avail e⟩
  have respect : Respects r choice := by
    intro a b t
    apply congrArg pick
    apply Subtype.ext
    have eq : r.tie a = r.tie b :=
      funext fun i => propext ⟨r.law.trans (r.law.symm t),r.law.trans t⟩
    change ok a = ok b
    simp only [ok,eq]
  obtain ⟨a,m,h⟩ := all choice respect
  exact (avail (name a)).choose_spec ⟨a,m,r.law.refl _,h⟩

/-- One witness occurrence per version is enough. Repetitions cost
nothing logically and the name relation may alias many occurrences. -/
theorem small (cv : Cover V) (r : Scope E) (l : List A) (name : A → E)
    (refuse : A → V → Prop) :
    Blocks r l name refuse ↔
      ∃ e, ∃ d : List A, d.length ≤ cv.items.length ∧ (∀ a ∈ d, a ∈ l ∧ r.tie e (name a)) ∧
        ∀ v, ∃ a ∈ d, refuse a v := by
  classical
  constructor
  · rintro ⟨e,h⟩
    let choose := fun v => (h v).choose
    refine ⟨e,cv.items.map choose,by simp,?_,?_⟩
    · intro a m
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact ⟨(h v).choose_spec.1,(h v).choose_spec.2.1⟩
    exact fun v => ⟨choose v,List.mem_map.mpr ⟨v,cv.full v,rfl⟩,(h v).choose_spec.2.2⟩
  rintro ⟨e,d,_,s,w⟩
  refine ⟨e,fun v => ?_⟩
  obtain ⟨a,m,t⟩ := w v
  exact ⟨a,(s a m).1,(s a m).2,t⟩

namespace Machine
variable (m : Machine E K X)
inductive Attempt : X → Word E K → Prop where
  | start (x) (h : m.root x) : Attempt x []
  | call {x y l} (t : Attempt x l) (e : E) (k : K) (b : Bool)
      (a : m.step x e k b y) : Attempt y ((e,k,b)::l)

theorem record {x l} {f : E → K → Bool} (t : m.Path f x l) :
    ∃ w, m.Attempt x w ∧ run f w := by
  induction t with
  | beginAt x h => exact ⟨[],.start x h,by simp [run]⟩
  | ask _ e k h ih =>
    obtain ⟨w,g,a⟩ := ih
    refine ⟨_,.call g e k (f e k) h,?_⟩
    intro p i
    rcases List.mem_cons.mp i with rfl|i
    · rfl
    exact a _ i

theorem realize {x w} {f : E → K → Bool} (t : m.Attempt x w) (h : run f w) :
    m.Path f x (w.map Prod.fst) := by
  induction t with
  | start x t => exact .beginAt x t
  | call _ e k b a ih =>
    apply Path.ask (ih fun p i => h p (.tail _ i)) e k
    have eq : f e k = b := h (e,k,b) List.mem_cons_self
    rw [eq]
    exact a

theorem criterion (c : V → K → Bool) (r : Scope E) :
    m.Allows c r ↔ ∀ x w, m.Attempt x w → m.bad x →
      Blocks r w Prod.fst (fun p v => c v p.2.1 ≠ p.2.2) := by
  constructor
  · intro h x w t b
    apply (block _ _ _ _).mpr
    intro u a
    apply Classical.byContradiction
    intro n
    exact h u a _ _ (m.realize t (fun p i =>
      Classical.byContradiction (fun d => n ⟨p,i,d⟩))) b
  intro h u a x l t b
  obtain ⟨w,g,k⟩ := m.record t
  obtain ⟨p,i,d⟩ := (block _ _ _ _).mp (h x w g b) u a
  exact d (k p i)

end Machine
end Koto.Tern
