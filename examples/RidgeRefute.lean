import RidgeRules

namespace Koto.Ridge
open Grove
variable {I : Type} {s : System I} {need : Clause s → Prop}

abbrev bits (f : s.Atom → Bool) : s.Rel := fun i x y => f ⟨i,x,y⟩ = true

/-- The approximations need not even be equivalences. Only the selected
instances of the formal rules have to hold. -/
theorem compact (fin : ∀ i, Finitary (s.test i)) :
    (∃ p, Works s need p) ↔
    ∀ ds : List (Rule s), (∀ d ∈ ds, Law s need d) → ∃ p, ∀ d ∈ ds, Honors p d := by
  constructor
  · rintro ⟨p,h⟩ ds legal
    exact ⟨p,fun d m => (presentation fin).mp h _ (legal d m)⟩
  classical
  intro sat
  let test : Option {d // Law s need d} → (s.Atom → Bool) → Prop
    | none,_ => True
    | some d,f => Honors (bits f) d.val
  have loc : ∀ v, Loom.Local (test v) := by
    rintro (_|⟨⟨xs,ys⟩,w⟩)
    · exact ⟨[],fun _ _ _ _ => trivial⟩
    refine ⟨xs ++ ys,fun f g eq h a => ?_⟩
    obtain ⟨b,m,t⟩ := h (fun x v => (eq x (List.mem_append_left _ v)).trans (a x v))
    exact ⟨b,m,(eq b (List.mem_append_right _ m)).symm.trans t⟩
  have finiteTests : ∀ vs : List (Option {d // Law s need d}), ∃ f, ∀ v ∈ vs, test v f := by
    intro vs
    let ds := vs.filterMap (fun v => v.map Subtype.val)
    have ok : ∀ d ∈ ds, Law s need d := by
      intro d m
      obtain ⟨_|⟨d',w⟩,_,e⟩ := List.mem_filterMap.mp m
      · contradiction
      cases e
      exact w
    obtain ⟨p,h⟩ := sat ds ok
    let f := fun a => decide (Has p a)
    have b : bits f = p := by
      funext i x y
      exact propext decide_eq_true_iff
    refine ⟨f,?_⟩
    rintro (_|⟨d,w⟩) m
    · trivial
    change Honors (bits f) d
    rw [b]
    exact h d (List.mem_filterMap.mpr ⟨some ⟨d,w⟩,m,rfl⟩)
  obtain ⟨f,h⟩ := (Loom.compact test loc (fun _ => [true,false])
    (fun x => ⟨none,fun f _ => by cases f x <;> simp⟩)).mpr finiteTests
  exact ⟨bits f,(presentation fin).mpr (fun d w => h (some ⟨d,w⟩))⟩

/-- A leaf fires a forbidden class or an empty choice. Internal nodes
propagate one consequence or enumerate every possible merge. -/
inductive Refute (s : System I) (need : Clause s → Prop) : Clause s → Prop where
  | fire {l : Clause s} {d : Rule s} (rule : Law s need d) (sub : d.1 ⊆ l)
      (children : ∀ a ∈ d.2, Refute s need (a::l)) : Refute s need l

theorem sound {l : Clause s} (fin : ∀ i, Finitary (s.test i))
    (t : Refute s need l) (p : s.Rel) (ok : Works s need p) :
    ¬ (∀ a ∈ l, Has p a) := by
  induction t with
  | fire rule sub _ ih =>
    intro h
    obtain ⟨a,m,b⟩ := (presentation fin).mp ok _ rule (fun v x => h v (sub x))
    exact ih a m (by simp only [List.forall_mem_cons]; exact ⟨b,h⟩)

/-- On a finite rule set, firing discharges that occurrence permanently.
The current set of forced atoms is a model as soon as nothing can fire. -/
theorem model {ds : List (Rule s)} {l : Clause s}
    (ok : ∀ d ∈ ds, Law s need d) (live : ¬ Refute s need l) :
    ∃ p, (∀ a ∈ l, Has p a) ∧ ∀ d ∈ ds, Honors p d := by
  classical
  by_cases h : ∀ d ∈ ds, Honors (System.mem l) d
  · exact ⟨System.mem l,fun a v => v,h⟩
  obtain ⟨d,b⟩ := Classical.not_forall.mp h
  obtain ⟨m,fail⟩ := Classical.not_imp.mp b
  have sub : d.1 ⊆ l := fun a v => (Classical.not_imp.mp fail).1 a v
  have branch : ∃ a ∈ d.2, ¬ Refute s need (a::l) := by
    apply Classical.byContradiction
    intro none
    exact live (.fire (ok d m) sub (fun a v =>
      Classical.byContradiction fun miss => none ⟨a,v,miss⟩))
  obtain ⟨a,v,good⟩ := branch
  obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp m
  have shorter : (xs ++ ys).length < ds.length := by rw [e]; simp
  rw [e] at ok ⊢
  have rest : ∀ r ∈ xs ++ ys, Law s need r := by
    intro r mr
    exact ok r (by simp only [List.mem_append,List.mem_cons]; exact
      (List.mem_append.mp mr).imp_right Or.inr)
  obtain ⟨p,u,w⟩ := model rest good
  refine ⟨p,fun x hx => u x (.tail _ hx),?_⟩
  simp only [List.forall_mem_append,List.forall_mem_cons] at w ⊢
  exact ⟨w.1,fun _ => ⟨a,v,u a List.mem_cons_self⟩,w.2⟩
termination_by ds.length
decreasing_by exact shorter

/-- Exact finite proof system for non-realizability on arbitrary carriers. -/
theorem complete (fin : ∀ i, Finitary (s.test i)) :
    Refute s need [] ↔ ¬ ∃ p, Works s need p := by
  refine ⟨fun t ⟨p,h⟩ => sound fin t p h (by simp),fun bad => ?_⟩
  apply Classical.byContradiction
  intro live
  apply bad
  apply (compact fin).mpr
  intro ds ok
  obtain ⟨p,_,w⟩ := model ok live
  exact ⟨p,w⟩

end Koto.Ridge
