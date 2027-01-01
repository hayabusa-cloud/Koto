import SkiffFirst

/-! Refine a component with another at a fixed atomicity policy. Paths
from dead ports and interiors too expensive to close can remain private. -/
namespace Koto.Skiff
variable {P S : Type} {C : Permit S} {z t : Summary P S}

structure Sim (C : Permit S) (z t : Summary P S) : Prop where
  reach : Sub z.live t.live
  deps : ∀ ⦃i j⦄, z.live i → t.prior i j → z.prior i j
  uses : ∀ ⦃i j⦄, z.live i → t.prior i j → C.ok (z.middle i j) →
    Sub (t.middle i j) (z.middle i j)

def Supported (z : Summary P S) := ∀ ⦃a b s⦄, z.middle a b s → z.prior a b

theorem supported {E : Type} (C : Permit S) (R : Order E) (p : P → E) (loc : E → S) :
    Supported (see C R p loc) := by
  rintro _ _ _ ⟨_,⟨u,v⟩,_⟩
  exact R.via u v

theorem Sim.extend (f : Sim C z t) (ok : Supported t) (h : Edges P) (a : P)
    (l : (revise C z h).live a) :
    (revise C t h).live a ∧ Sub ((revise C t h).prior a) ((revise C z h).prior a) ∧
    Sub ((revise C t h).middle a a) ((revise C z h).middle a a) := by
  let D := augment z.prior h
  let H := augment t.prior h
  have step : ∀ {i j}, D a i → H i j → D i j := by
    intro i j u v
    induction v with
    | stay => exact .stay _
    | @next i k j b _ ih =>
      have g : D i k := edge (b.imp_left (fun e => f.deps (l.2 _ u).1 e))
      exact D.via g (ih (D.via u g))
  have past : Sub (H a) (D a) := fun _ => step (D.self _)
  have bound : ∀ b, D a b → Sub (expandSpan H t.middle b b) (expandSpan D z.middle b b) := by
    rintro b r s ⟨i,j,u,w,v⟩
    have di := step r u
    have ai := D.via r di
    have ij := f.deps (l.2 _ ai).1 (ok w)
    have jb := step (D.via ai (edge (.inl ij))) v
    have share : C.ok (z.middle i j) :=
      C.less (fun _ m => ⟨i,j,di,m,jb⟩) (l.2 _ r).2
    exact ⟨i,j,di,f.uses (l.2 _ ai).1 (ok w) share _ w,jb⟩
  refine ⟨⟨l.1.sub past,?_⟩,past,bound a (D.self _)⟩
  intro b r
  have g := l.2 b (past b r)
  exact ⟨f.reach _ g.1,C.less (bound b (past b r)) g.2⟩

theorem Sim.shows (f : Sim C z t) (ok : Supported t) (h : Edges P)
    {u} (a : showAt (revise C z h) u) : showAt (revise C t h) u :=
  ⟨fun i j g r => a.1 g ((f.extend ok h i (a.2.2 i g)).2.1 j r),
    a.2.1,fun i g => (f.extend ok h i (a.2.2 i g)).1⟩

end Koto.Skiff
