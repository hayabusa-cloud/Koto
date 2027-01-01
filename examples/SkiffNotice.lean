import SkiffPolicy

namespace Koto.Skiff
variable {E : Type} {R : Order E} {C : Permit E} {u : Mark E} {x : E}

def Ready (R : Order E) (x : E) (u : Mark E) := Sub (strict R x) u

/-- Install exactly one mutually dependent class. -/
theorem enabled (t : Live R C x) (g : Cut R u) :
    Step R C u (SumOf u (Together R x)) ↔ Ready R x u := by
  constructor
  · intro h y s
    have q := h.closed (x := x) (.inr ⟨R.self _,R.self _⟩) s.1
    exact q.resolve_right (fun a => s.2 a.2)
  intro r
  have sub : Sub (Extra u (SumOf u (Together R x))) (Together R x) :=
    fun _ h => h.1.resolve_left h.2
  refine ⟨fun _ => Or.inl,?_,t.built.small.sub (fun _ a => (sub _ a).1),
    C.less sub (t.built.authorized _ (R.self _))⟩
  rintro i j (f|f) w
  · exact .inl (g f w)
  have a := R.via f.1 w
  by_cases b : R j x
  · exact .inr ⟨a,b⟩
  exact .inl (r j ⟨a,b⟩)

def Enough (R : Order E) (x : E) (read : Mark E) :=
  ∀ z, strict R x z → ∃ y, read y ∧ strict R x y ∧ R y z

def Detect (R : Order E) (C : Permit E) (x : E) (read : Mark E) :=
  ∃ answer : Mark E → Prop, ∀ u, Built R C u → ¬u x →
    (answer (Meet u read) ↔ Ready R x u)

theorem guard (read : Mark E) (g : Enough R x read) (c : Cut R u) :
    Sub (Meet (strict R x) read) u ↔ Ready R x u := by
  refine ⟨fun h z t => ?_,fun h y f => h y f.1⟩
  obtain ⟨y,d,f,a⟩ := g z t
  exact c (h _ ⟨f,d⟩) a

/-- The observer may perform arbitrary computation on all readable flags.
Removing the upward cone of an unreported predecessor makes its answer ambiguous. -/
theorem notices (l : Live R C x) (read : Mark E) : Detect R C x read ↔ Enough R x read := by
  constructor
  · rintro ⟨ans,h⟩ z t
    apply Classical.byContradiction
    intro n
    let a := strict R x
    let b := fun y => a y ∧ ¬R y z
    have s := (finalStep l).1
    have f : Built R C b := s.below
      (fun _ _ g r => ⟨s.cut g.1 r,fun q => g.2 (R.via r q)⟩) (fun _ g => g.1)
    have e : Meet a read = Meet b read := by
      funext i
      apply propext
      exact ⟨fun q => ⟨⟨q.1,fun d => n ⟨i,q.2,q.1,d⟩⟩,q.2⟩,
        fun q => ⟨q.1.1,q.2⟩⟩
    have pos : ans (Meet a read) := (h a s (fun p => p.2 (R.self _))).mpr (fun _ d => d)
    rw [e] at pos
    have neg := (h b f (fun p => p.1.2 (R.self _))).mp pos
    exact (neg z t).2 (R.self _)
  intro g
  refine ⟨fun w => Sub (Meet (strict R x) read) w,fun v k _ => ?_⟩
  rw [← guard read g k.cut]
  exact ⟨fun h _ t => (h _ t).1,fun h _ t => ⟨h _ t,t.2⟩⟩

end Koto.Skiff
