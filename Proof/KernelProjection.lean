import Proof.KernelJoint
import Proof.KernelSort

/-! Both projections use the original kernel rules. -/
namespace Koto.Kernel.Joint
variable {V U : Type}

def fst : Image (V × U) V where
  relates p x := p.1 = x
  sort A x := ∃ y, A (x,y)
  mem _ _ := ⟨fun ⟨y,h⟩ => ⟨(_,y),h,rfl⟩,by rintro ⟨⟨_,y⟩,h,rfl⟩; exact ⟨y,h⟩⟩

def snd : Image (V × U) U where
  relates p y := p.2 = y
  sort A y := ∃ x, A (x,y)
  mem _ _ := ⟨fun ⟨x,h⟩ => ⟨(x,_),h,rfl⟩,by rintro ⟨⟨x,_⟩,h,rfl⟩; exact ⟨x,h⟩⟩

def Signature.first (I : Signature V U) : Interface V :=
  fst.signature { I.toInterface with fn := fun i => I.fn (I.left i) }

def Signature.second (I : Signature V U) : Interface U :=
  snd.signature { I.toInterface with fn := fun i => I.fn (I.right i) }

variable {I : Signature V U} {Γ : Context (V × U)}

theorem Atoms.project (a : Atoms Γ p q A) :
    Has (Γ.map fst.sort) p (fst.sort A) ∧ Has (Γ.map snd.sort) q (snd.sort A) := by
  induction a with
  | var h => exact ⟨.var (by simp [h]),.var (by simp [h])⟩
  | lit h => exact ⟨.lit ⟨_,h⟩,.lit ⟨_,h⟩⟩
  | map _ f ih =>
    exact ⟨.map ih.1 fun _ ⟨_,h⟩ => ⟨_,f _ _ h⟩,.map ih.2 fun _ ⟨_,h⟩ => ⟨_,f _ _ h⟩⟩
  | pair _ _ f ih jh =>
    exact ⟨.pair ih.1 jh.1 fun _ _ ⟨_,h⟩ ⟨_,k⟩ => ⟨_,f _ _ _ _ h k⟩,
      .pair ih.2 jh.2 fun _ _ ⟨_,h⟩ ⟨_,k⟩ => ⟨_,f _ _ _ _ h k⟩⟩

theorem Args.project (a : Args Γ xs ys Δ) :
    Arguments.Fits (Γ.map fst.sort) xs Δ ∧ Arguments.Fits (Γ.map snd.sort) ys Δ := by
  induction a with
  | nil => exact ⟨.nil,.nil⟩
  | cons a f _ ih =>
    refine ⟨.cons a.project.1 (fun _ ⟨_,h⟩ => (f _ _ h).2) ih.1,
      .cons a.project.2 ?_ ih.2⟩
    rintro y ⟨x,h⟩
    rw [← (f x y h).1]
    exact (f x y h).2

theorem Terms.project (h : Terms I Γ d s p q A t) :
    Typed I.first (Γ.map fst.sort) d s p (fst.sort A) t ∧
    Typed I.second (Γ.map snd.sort) d s q (snd.sort A) t := by
  induction h with
  | ret a => exact ⟨.ret a.project.1,.ret a.project.2⟩
  | bind _ _ ih jh => exact ⟨.bind ih.1 jh.1,.bind ih.2 jh.2⟩
  | branch a _ _ _ ih jh =>
    exact ⟨.branch a.project.1 ih.1 jh.1,.branch a.project.2 ih.2 jh.2⟩
  | perform a row => exact ⟨.perform a.project.1 row,.perform a.project.2 row⟩
  | handle _ row ih => exact ⟨.handle ih.1 row,.handle ih.2 row⟩
  | call a spec =>
    refine ⟨.call a.project.1 ?_,.call a.project.2 ?_⟩
    · rintro x ⟨y,h⟩
      obtain ⟨_,arg,start,row,result,finish⟩ := spec x y h
      exact ⟨⟨_,arg⟩,start,row,congrArg fst.sort result,finish⟩
    · rintro y ⟨x,h⟩
      obtain ⟨addr,arg,start,row,result,finish⟩ := spec x y h
      rw [addr] at arg start row result finish
      exact ⟨⟨_,arg⟩,start,row,congrArg snd.sort result,finish⟩
  | runPure ty a => exact ⟨.runPure ty a.project.1,.runPure ty a.project.2⟩
  | action h => exact ⟨.action h,.action h⟩

theorem Arms.project (h : Arms I A s Z B Γ t c e) :
    Arm I.first (fst.sort A) s (fst.port Z) (fst.port B) (Γ.map fst.sort) t c ∧
    Arm I.second (snd.sort A) s (snd.port Z) (snd.port B) (Γ.map snd.sort) t e := by
  induction h with
  | stop eq p => exact ⟨.stop eq p.project.1,.stop eq p.project.2⟩
  | resume a p => exact ⟨.resume a.project.1 p.project.1,.resume a.project.2 p.project.2⟩
  | bind p _ ih => exact ⟨.bind p.project.1 ih.1,.bind p.project.2 ih.2⟩
  | branch a _ _ _ ih jh => exact ⟨.branch a.project.1 ih.1 jh.1,.branch a.project.2 ih.2 jh.2⟩

end Koto.Kernel.Joint
