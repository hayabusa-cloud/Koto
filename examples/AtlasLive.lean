import AtlasLink

/-! A publication may survive several changes of reader. An envelope says
which histories may arrive under each actual word, without exposing an
edition to the reader. A receive is still one decision per word. -/
namespace Koto.Atlas
variable {H X W I A : Type}

abbrev Bundle (W H : Type) := W → Block H

def Bundle.merge (a b : Bundle W H) : Bundle W H := fun w h => a w h ∨ b w h

def Bundle.covers (p : Bundle W H) (D : Demand H) := ∀ w, D.holds (p w)

def Bundle.fill (u : H → X) (e : X → W) : Bundle W H := fun w h => e (u h) = w

def Bundle.handles (p : Bundle W H) (t : Tree H) (d : W → t.Plan) :=
  ∀ w h, p w h → t.runs (d w) h

theorem Bundle.realize (p : Bundle W H) (t : Tree H) :
    p.covers t.infer ↔ ∃ d, p.handles t d := by
  constructor
  · intro h
    have code := fun w => (Tree.adequacy t _).mp (h w)
    exact ⟨fun w => (code w).choose,fun w => (code w).choose_spec⟩
  · exact fun ⟨d,h⟩ w => (Tree.adequacy t _).mpr ⟨d w,h w⟩

/-- This is the semantics of an untagged live install. The new issuer can
choose a code. It cannot change a published word or read a hidden history. -/
def Install (t : Tree H) (u : H → X) (past : Bundle W H) :=
  ∃ (e : X → W) (d : W → t.Plan), past.handles t d ∧
    ∀ h, t.runs (d (e (u h))) h

theorem install_iff (t : Tree H) (u : H → X) (past : Bundle W H) :
    Install t u past ↔ ∃ e, (past.merge (.fill u e)).covers t.infer := by
  unfold Install
  apply exists_congr
  intro e
  rw [Bundle.realize]
  exact exists_congr fun d => ⟨fun ⟨p,q⟩ w h a => a.elim (p w h)
    (fun eq => (show e (u h) = w from eq) ▸ q h),
    fun f => ⟨fun w h p => f w h (.inl p),fun h => f _ h (.inr rfl)⟩⟩

def Can (W : Type) (u : H → X) (D : Demand H) :=
  ∃ e : X → W, (Bundle.fill u e).covers D

/-- The context insists on preserving all distinctions made by e. -/
def test (u : H → X) (e : X → W) : Demand H := Demand.view (e ∘ u)

/-- Contexts can ask new questions but the whole network may be recompiled.
The compiler need only preserve distinguishability, not the names of words. -/
theorem open_iff (W : Type) (u : H → X) (P Q : Demand H) :
    (∀ C : Demand H, Can W u (P.meet C) → Can W u (Q.meet C)) ↔
    ∀ e : X → W, (Bundle.fill u e).covers P →
      ∃ f : X → W, (Bundle.fill u f).covers Q ∧
        ∀ x y, f (u x) = f (u y) → e (u x) = e (u y) := by
  constructor
  · intro ctx e h
    obtain ⟨f,ok⟩ := ctx (test u e) ⟨e,fun w =>
      ⟨h w,fun _ _ a b => Eq.trans a (Eq.symm b)⟩⟩
    exact ⟨f,fun w => (ok w).1,fun x y eq => (ok _).2 x y eq rfl⟩
  · rintro h C ⟨e,ok⟩
    obtain ⟨f,good,refine'⟩ := h e (fun w => (ok w).1)
    refine ⟨f,fun w => ⟨good w,?_⟩⟩
    by_cases some : ∃ x, f (u x) = w
    · obtain ⟨x,hx⟩ := some
      exact C.down (fun y hy => refine' y x (Eq.trans hy hx.symm)) (ok (e (u x))).2
    · exact C.down (fun x a => (some ⟨x,a⟩).elim) (ok w).2

/-- A replacement must accept every admitted envelope. Necessity uses
the freedom to restrict incoming histories to an arbitrary block. -/
theorem live_iff (P Q : Demand H) (W : Type) [Nonempty W] :
    (∀ b : Bundle W H, b.covers P → b.covers Q) ↔ P.Le Q := by
  constructor
  · exact fun h B ok => h (fun _ => B) (fun _ => ok) (Classical.choice ‹Nonempty W›)
  · exact fun h _ ok w => h _ (ok w)

/-- Independent eligibility for each publication fails to imply eligibility
for their mixture precisely when some compatible pair cannot be joined. -/
theorem mixing (D : Demand H) (W : Type) [Nonempty W] :
    (∀ p q : Bundle W H, p.covers D → q.covers D → (p.merge q).covers D) ↔
    ∀ B C, D.holds B → D.holds C → D.holds (fun h => B h ∨ C h) := by
  constructor
  · exact fun h B C b c => h (fun _ => B) (fun _ => C) (fun _ => b)
      (fun _ => c) (Classical.choice ‹Nonempty W›)
  · exact fun h p q a b w => h _ _ (a w) (b w)

end Koto.Atlas
