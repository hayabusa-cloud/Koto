import RidgePulse

/-! The irredundant family also exists on infinite populations. The
positive clauses have finite arity. Class tests need only be hereditary. -/
namespace Koto.Ridge
open Grove Loom.Chain

theorem maximalFamily {X : Type} (good : Family (Family X)) (base : good fun _ => False)
    (lim : ∀ C, line C → (∀ p, C p → good p) → good (Loom.Chain.join C)) :
    ∃ p, good p ∧ ∀ q, good q → sub p q → sub q p := by
  classical
  let extra := fun p => ∃ q, good q ∧ sub p q ∧ ¬ sub q p
  let advance := fun p => if h : extra p then h.choose else p
  have inc : ∀ p, sub p (advance p) := by
    intro p
    unfold advance
    split
    · rename_i a
      exact a.choose_spec.2.1
    exact fun _ v => v
  obtain ⟨p,h,e⟩ := fixed inc
  have inv : ∀ q, Iter advance q → good q := by
    intro q t
    induction t with
    | start => exact base
    | @next q _ ih =>
      unfold advance
      split
      · rename_i a
        exact a.choose_spec.1
      exact ih
    | limit C l _ ih => exact lim C l ih
  refine ⟨p,inv p h,fun q g b => ?_⟩
  apply Classical.byContradiction
  intro no
  have a : extra p := ⟨q,g,b,no⟩
  apply a.choose_spec.2.2
  rw [show a.choose = p by simpa only [advance,dite_eq_left a] using e]
  exact fun _ v => v

variable {I : Type} {s : System I} {need : Clause s → Prop}

def Minimal (s : System I) (need : Clause s → Prop) (p : s.Rel) :=
  Works s need p ∧ ∀ q, Works s need q → s.Le q p → s.Le p q

def trim (p : s.Rel) (d : Family s.Atom) : s.Rel :=
  fun i x y => p i x y ∧ ¬d ⟨i,x,y⟩

theorem nothing (p : s.Rel) : trim p (fun _ => False) = p := by
  funext i x y
  simp [trim]

theorem limit {p : s.Rel} (ok : Works s need p) (C : Family (Family s.Atom))
    (lin : line C) (h : ∀ d, C d → Works s need (trim p d)) :
    Works s need (trim p (Loom.Chain.join C)) := by
  classical
  have keep {d} (v : C d) : s.Le (trim p (Loom.Chain.join C)) (trim p d) :=
    fun _ _ _ b => ⟨b.1,fun a => b.2 ⟨d,v,a⟩⟩
  have eq := ok.1.1.eqv
  refine ⟨⟨⟨fun i => ⟨?_,?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact fun x => ⟨(eq i).refl x,fun ⟨d,v,b⟩ => ((h d v).1.1.eqv i |>.refl x).2 b⟩
  · exact fun {x y} a => ⟨(eq i).symm a.1,fun ⟨d,v,b⟩ =>
      ((h d v).1.1.eqv i |>.symm (keep v i x y a)).2 b⟩
  · exact fun {x y z} a b => ⟨(eq i).trans a.1 b.1,fun ⟨d,v,e⟩ =>
      ((h d v).1.1.eqv i |>.trans (keep v i x y a) (keep v i y z b)).2 e⟩
  · exact fun i j f u x y a => ⟨ok.1.1.lift i j f u x y a.1,fun ⟨d,v,b⟩ =>
      ((h d v).1.1.lift i j f u x y (keep v i x y a)).2 b⟩
  · exact fun i x => (s.test i).shrink (ok.1.2 i x) (fun _ a => a.1)
  intro c req
  apply Classical.byContradiction
  intro miss
  have bad : ∀ a ∈ c.filter (fun a => decide (Has p a)), Loom.Chain.join C a := by
    intro a m
    obtain ⟨v,b⟩ := List.mem_filter.mp m
    exact Classical.byContradiction fun e => miss ⟨a,v,of_decide_eq_true b,e⟩
  obtain ⟨d,v,w⟩ := cover lin _ bad
  have yes : Works s need (trim p d) := by
    rcases v with v|rfl
    · exact h d v
    simpa only [nothing] using ok
  obtain ⟨a,m,b,t⟩ := yes.2 c req
  exact t (w a (List.mem_filter.mpr ⟨m,decide_eq_true b⟩))

theorem below {p : s.Rel} (ok : Works s need p) :
    ∃ q, Minimal s need q ∧ s.Le q p := by
  have base : Works s need (trim p (fun _ => False)) := by simpa only [nothing] using ok
  obtain ⟨d,w,top⟩ := maximalFamily _ base (limit ok)
  refine ⟨trim p d,⟨w,?_⟩,fun _ _ _ h => h.1⟩
  intro q a b i x y h
  let cut := fun v : s.Atom => ¬ Has q v
  have eq : trim p cut = q := by
    funext j u v
    apply propext
    exact ⟨fun t => Classical.byContradiction t.2,fun t => ⟨(b _ _ _ t).1,fun no => no t⟩⟩
  have sub' : sub d cut := fun v m t => (b _ _ _ t).2 m
  exact Classical.byContradiction fun no => h.2 (top cut (eq.symm ▸ a) sub' ⟨i,x,y⟩ no)

end Koto.Ridge
