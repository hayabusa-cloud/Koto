import CairnBoundary

namespace Koto.Cairn

variable {I W A E O : Type}

/-- One independently emitted bit per sender, with a Boolean sensor.
Any feasible code can be replaced by sending each sensor itself. -/
structure Simple (n : Net I E W Bool Bool O) : Prop where
  independent : ∀ e, n.past e = []
  hidden : ∀ e, n.hear e = []
  both : ∀ e b, b ∈ n.menu e

def pointwise (P : Stream I W A → Prop) :=
  ∀ a, (∀ x y (is : List I), ∃ d, P d ∧ ∀ i ∈ is, a i x = a i y → d i x = d i y) → P a

theorem splice {n : Net I E W Bool Bool O} (g : Simple n) :
    pointwise (n.Runs (A := A)) := by
  intro a good
  refine ⟨fun p => n.sense p.1 p.2,fun e x => g.both e _,fun _ _ _ h _ _ => h,?_⟩
  intro r need obs eq
  obtain ⟨d,⟨c,_,loc,read⟩,step⟩ := good r.x r.y r.ports
  apply read r need (asking.mpr fun i m => step _ m (asking.mp obs i m))
  exact fun e m => loc e _ _ (eq e m)
    (by simp [g.hidden,holds,ask]) (by simp [g.independent,EqualOn])

section Gap

variable (u v w : W)

def fork (a : Stream Bool W Bool) := a false u ≠ a false v ∨ a true u ≠ a true w

theorem forkClosed : Closed (fork u v w) := by
  intro a ok
  apply Classical.byContradiction
  intro h
  have t : holds (same a) [(false,u,v),(true,u,w)] := by
    simp only [holds,List.forall_mem_cons,same]
    exact ⟨Classical.byContradiction (fun b => h (.inl b)),
      Classical.byContradiction (fun b => h (.inr b)),by simp⟩
  obtain ⟨d,p,g⟩ := ok _ t
  exact p.elim (fun b => b (g _ List.mem_cons_self))
    (fun b => b (g _ (.tail _ List.mem_cons_self)))

/-- Three actual histories and two input ports suffice. Each successful
supply below forgets one pair on one port and separates the other pair. -/
theorem gap (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    ¬ pointwise (fork u v w) := by
  classical
  let fail : Stream Bool W Bool := fun _ _ => false
  intro h
  suffices fork u v w fail by simp [fork,fail] at this
  apply h
  intro x y _
  have split (a b : W) (ne : a ≠ b) (cond : ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)) :
      ∃ f : W → Bool, f a ≠ f b ∧ f x = f y := by
    by_cases r : x = a ∨ y = a
    · have s : x ≠ b ∧ y ≠ b := by grind
      exact ⟨fun z => decide (z = b),by simp [ne,s]⟩
    exact ⟨fun z => decide (z = a),by simp [Ne.symm ne,not_or.mp r]⟩
  by_cases e : x = u ∧ y = v ∨ x = v ∧ y = u
  · obtain ⟨f,b,s⟩ := split u w uw (by grind)
    exact ⟨fun _ => f,.inr b,fun _ _ _ => s⟩
  obtain ⟨f,b,s⟩ := split u v uv e
  exact ⟨fun _ => f,.inl b,fun _ _ _ => s⟩

theorem sharp (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    {n : Net Bool E W Bool Bool O} (s : Simple n) :
    (Bank.net ⟨u,v,uv⟩ (fork u v w)).Runs (A := Bool) ≠ n.Runs := by
  rw [(Bank.representation _ _).mp (forkClosed u v w)]
  intro eq
  exact gap u v w uv uw vw (eq.symm ▸ splice s)

end Gap

end Koto.Cairn
