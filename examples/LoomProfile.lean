import LoomNetwork

namespace Koto.Loom

open Chain

variable {I E W D : Type}

def members (l : List I) : Family I := fun i => i ∈ l

def Hereditary (p : Profile I) := ∀ s t, sub s t → p t → p s

def Finitary (p : Profile I) :=
  ∀ s, (∀ l : List I, sub (members l) s → p (members l)) → p s

namespace Network

variable (n : Network I E W D)

theorem down : Hereditary n.admits := by
  rintro s t h ⟨c,k,m⟩
  exact ⟨c,k,trans h m⟩

theorem project (s : Family I) (l : List (Check I E W)) :
    ∃ t : List I, sub (members t) s ∧
      ∀ i q, Check.future i q ∈ l → s i → i ∈ t := by
  induction l with
  | nil => exact ⟨[],fun _ m => False.elim (List.not_mem_nil m),by simp⟩
  | cons r l ih =>
    obtain ⟨t,a,b⟩ := ih
    by_cases h : ∃ i q, r = Check.future i q ∧ s i
    · obtain ⟨i,q,rfl,m⟩ := h
      refine ⟨i :: t,fun j k => (List.mem_cons.mp k).elim (fun e => e.symm ▸ m) (a j),?_⟩
      intro j v k g
      rcases List.mem_cons.mp k with e|u
      · cases e
        exact List.mem_cons_self
      exact .tail _ (b j v u g)
    refine ⟨t,a,?_⟩
    intro j v k g
    exact b j v ((List.mem_cons.mp k).resolve_left fun e => h ⟨j,v,e.symm,g⟩) g

theorem finite : Finitary n.admits := by
  intro s h
  apply (n.finite_checks s).mpr
  intro l
  obtain ⟨t,a,b⟩ := project s l
  obtain ⟨c,k,u⟩ := h t a
  refine ⟨c,?_⟩
  intro r m
  cases r with
  | value e x => exact k.1 e x
  | send e x y => exact k.2.1 e x y
  | fixed q => exact k.2.2 q
  | future i q => exact fun g => u i (b i q m g) q

end Network

def extend (p : Profile I) (s : Family I) : Profile I := fun t => p (fun i => s i ∨ t i)

theorem contextual (p q : Profile I) (d : Hereditary p) (f : Finitary q) :
    sub p q ↔ ∀ l : List I, p (members l) → q (members l) := by
  constructor
  · exact fun h l => h _
  exact fun h s m => f s fun l k => h l (d _ _ k m)

theorem frozen {E' W' D' : Type} (n : Network I E W D) (m : Network I E' W' D')
    (a b : Family I) :
    sub (extend n.admits a) (extend m.admits b) ↔
      ∀ c, n.Legal c → sub a (n.service c) →
        ∃ d, m.Legal d ∧ sub b (m.service d) ∧ sub (n.service c) (m.service d) := by
  constructor
  · intro h c k u
    obtain ⟨d,v,w⟩ := h (n.service c) ⟨c,k,fun i g => g.elim (u i) id⟩
    exact ⟨d,v,fun i g => w i (.inl g),fun i g => w i (.inr g)⟩
  rintro h s ⟨c,k,u⟩
  obtain ⟨d,v,w,t⟩ := h c k fun i g => u i (.inl g)
  exact ⟨d,v,fun i g => g.elim (w i) (fun r => t i (u i (.inr r)))⟩

theorem extend_down {p : Profile I} (d : Hereditary p) (s : Family I) :
    Hereditary (extend p s) :=
  fun _ _ k => d _ _ fun i h => h.imp_right (k i)

theorem extend_finite {p : Profile I} (d : Hereditary p) (f : Finitary p) (s : Family I) :
    Finitary (extend p s) := by
  classical
  intro t h
  apply f
  intro l e
  let u := l.filter fun i => decide (t i)
  have m := h u fun _ k => of_decide_eq_true (List.mem_filter.mp k).2
  refine d _ _ ?_ m
  intro i k
  exact (e i k).imp_right fun b => List.mem_filter.mpr ⟨k,decide_eq_true b⟩

end Koto.Loom
