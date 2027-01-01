import BelfryLocal

/-! Uniform finite installation from locally feasible samples.
The side condition may encode arbitrary static exclusions and prices.
The bound counts distinct extra choices, not worlds or protocol cells. -/
namespace Koto.Belfry
variable {F : Type}

def add (p : Policy F) (t : List F) : Policy F := fun a => p a ∨ a ∈ t

def fits (A : Policy F → Prop) (p : Policy F) (k : Nat) (c : Clauses F) :=
  ∃ t : List F, t.length ≤ k ∧ A (add p t) ∧ meets (add p t) c

def sample (c : Clauses F) (es : List (List F)) : Clauses F :=
  fun l => c l ∧ l ∈ es

theorem cutDown {A : Policy F → Prop} {p : Policy F} {k : Nat} {c d : Clauses F}
    (u : fits A p k c) (h : ∀ l, d l → c l) : fits A p k d := by
  obtain ⟨t,j,a,b⟩ := u
  exact ⟨t,j,a,fun l e => b l (h l e)⟩

theorem spend {A : Policy F → Prop} {p : Policy F} {k : Nat} {c : Clauses F}
    {t : List F} (u : t.length ≤ k+1) (v : A (add p t)) (w : meets (add p t) c)
    {a : F} (h : a ∈ t) : fits A (add p [a]) k c := by
  classical
  have eq : add (add p [a]) (t.erase a) = add p t := by
    funext i
    apply propext
    by_cases same : i = a
    · simp [add,same,h]
    simp [add,same,List.mem_erase_of_ne same]
  refine ⟨t.erase a,?_,eq.symm ▸ v,eq.symm ▸ w⟩
  rw [List.length_erase_of_mem h]
  omega

theorem budget (A : Policy F → Prop) (p : Policy F) (k : Nat) (c : Clauses F) :
    fits A p k c ↔ ∀ es, fits A p k (sample c es) := by
  classical
  constructor
  · exact fun h _ => cutDown h (fun _ m => m.1)
  intro all
  induction k generalizing p with
  | zero =>
    obtain ⟨t,u,v,_⟩ := all []
    have t0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst t
    refine ⟨[],u,v,?_⟩
    intro l h
    obtain ⟨s,i,_,w⟩ := all [l]
    have z : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst s
    exact w _ ⟨h,List.mem_cons_self⟩
  | succ k ih =>
    by_cases done : meets p c
    · obtain ⟨t,u,v,_⟩ := all []
      refine ⟨t,u,v,?_⟩
      intro l h
      obtain ⟨a,i,j⟩ := done _ h
      exact ⟨a,i,.inl j⟩
    apply Classical.byContradiction
    intro no
    apply done
    intro l h
    apply Classical.byContradiction
    intro missed
    have fail (a : F) (_m : a ∈ l) : ∃ es, ¬fits A (add p [a]) k (sample c es) := by
      apply Classical.byContradiction
      intro none
      obtain ⟨t,u,v,w⟩ := ih (add p [a])
        (fun es => Classical.byContradiction (fun b => none ⟨es,b⟩))
      have eq : add p (a::t) = add (add p [a]) t := by
        funext i
        simp [add,or_assoc]
      apply no
      refine ⟨a::t,by simp [u],?_,?_⟩
      · rw [eq]; exact v
      rw [eq]; exact w
    let bad := fun a => if m : a ∈ l then (fail a m).choose else []
    obtain ⟨t,u,v,w⟩ := all (l :: l.flatMap bad)
    obtain ⟨a,m,j⟩ := w _ ⟨h,List.mem_cons_self⟩
    have hit : a ∈ t := j.resolve_left (fun b => missed ⟨a,m,b⟩)
    apply (fail a m).choose_spec
    apply cutDown (spend u v w hit)
    rintro r ⟨e,y⟩
    exact ⟨e,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨a,m,by simpa [bad,m] using y⟩)⟩

end Koto.Belfry
