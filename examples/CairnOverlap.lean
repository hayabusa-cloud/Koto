import CairnDirect

/-! Replacing a decoder with old messages still in flight. An old
obligation specifies the actual input to one reader and the answer
still owed there. No identity or encoder of the old sender is needed. -/
namespace Koto.Cairn

structure Claim (R A B : Type) where
  who : R
  view : A
  bit : Bool
  value : B

variable {W X R A B : Type}

def Claim.atPort (c : Claim R A B) (i : R) (a : A) (b : Bool) :=
  c.who = i ∧ c.view = a ∧ c.bit = b

def Coherent (d : Claim R A B → Prop) :=
  ∀ c e, d c → d e → c.atPort e.who e.view e.bit → c.value = e.value

namespace Task

variable (p : Task W X R A B) (d : Claim R A B → Prop)

def Overlap :=
  ∃ (f : X → Bool) (g : R → A × Bool → B),
    (∀ i w, g i (p.view i w,f (p.sense w)) = p.answer i w) ∧
    ∀ c, d c → g c.who (c.view,c.bit) = c.value

def Forces (c : Claim R A B) (w : W) :=
  p.view c.who w = c.view ∧ p.answer c.who w ≠ c.value

def Respects (f : X → Bool) :=
  ∀ c, d c → ∀ w, p.Forces c w → f (p.sense w) = !c.bit

/-- Fresh/fresh pairs keep the original theory. Old/old pairs check a
partial function. Each old/fresh conflict forces just one sender bit. -/
theorem reduceOverlap [Inhabited B] :
    p.Overlap d ↔ Coherent d ∧ ∃ f, p.Valid f ∧ p.Respects d f := by
  classical
  constructor
  · rintro ⟨f,g,h,u⟩
    refine ⟨?_,f,(p.decoded f).mp ⟨g,h⟩,?_⟩
    · rintro c e v w ⟨x,y,z⟩
      rw [← u c v,← u e w,x,y,z]
    intro c v w m
    have ne : f (p.sense w) ≠ c.bit := by
      intro eq
      apply m.2
      rw [← h,← u c v,m.1,eq]
    revert ne
    cases f (p.sense w) <;> cases c.bit <;> decide
  rintro ⟨same, f,valid, keep⟩
  obtain ⟨g,h⟩ := (p.decoded f).mpr valid
  let use := fun i a b => ∃ c, d c ∧ c.atPort i a b
  refine ⟨f,fun i q => if k : use i q.1 q.2 then k.choose.value else g i q,?_,?_⟩
  · intro i w
    dsimp only
    split
    · rename_i k
      obtain ⟨dc,x,y,z⟩ := k.choose_spec
      apply Classical.byContradiction
      intro no
      have t := keep _ dc w ⟨by rw [x,y],by rw [x]; exact Ne.symm no⟩
      have bad := z.trans t
      cases l : k.choose.bit <;> simp [l] at bad
    exact h _ _
  intro c u
  dsimp only
  split
  · rename_i k
    exact same _ c k.choose_spec.1 u k.choose_spec.2
  · rename_i k
    exact (k ⟨c,u,rfl,rfl,rfl⟩).elim

/-- The two claims can come from different versions. Each pair may
choose unrelated senders and decoders. Joint feasibility still follows. -/
theorem twoClaims [Inhabited B] :
    p.Overlap d ↔ (∃ f, p.Valid f) ∧
      ∀ c e, d c → d e → p.Overlap (fun t => t = c ∨ t = e) := by
  constructor
  · rintro ⟨f,g,h,u⟩
    exact ⟨⟨f,(p.decoded f).mp ⟨g,h⟩⟩,fun c e v w =>
      ⟨f,g,h,fun t l => u t (l.elim (fun k => k.symm ▸ v) (fun k => k.symm ▸ w))⟩⟩
  rintro ⟨⟨f,ok⟩,two⟩
  apply (p.reduceOverlap d).mpr
  have pass := fun c e v w => (p.reduceOverlap _).mp (two c e v w)
  refine ⟨fun c e v w => (pass c e v w).1 _ _ (.inl rfl) (.inr rfl),?_⟩
  let J := {t : Claim R A B × W // d t.1 ∧ p.Forces t.1 t.2}
  let s := fun t : J => p.sense t.val.2
  let a := fun t : J => !t.val.1.bit
  have fit : extendsBits p.theory s a := by
    apply pairTest.mpr
    refine ⟨clean ((p.paired f).mp ok),?_⟩
    intro i j
    obtain ⟨g,u,r⟩ := (pass _ _ i.property.1 j.property.1).2
    exact ⟨g,(p.paired g).mp u,r _ (.inl rfl) _ i.property.2,r _ (.inr rfl) _ j.property.2⟩
  obtain ⟨g,h,u⟩ := fit
  exact ⟨g,(p.paired g).mpr h,fun c v w t => u ⟨(c,w),v,t⟩⟩

end Task
end Koto.Cairn
