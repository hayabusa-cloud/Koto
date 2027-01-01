import PrismCarry

/-! Exact price classification on all ideals by reduction to independent
coordinates. A least reader on the whole cube is a separate obligation. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

abbrev Cube (E : Type) := fun _ : World E => True
def eraseLinks (p : Order E) (f : World E → Y) := fun u => f (fill p u False)

theorem fillMatch (b : Agree id w v xs) (p : Order E) :
    Agree id (fill p w False) (fill p v False) xs := by
  intro j m
  have e : w j = v j := b j m
  simp [fill,e]

theorem Factors.erase (factors : Factors p f) (c : p.Cut w) : f w = eraseLinks p f w :=
  factors _ _ c (fillCut ..) (fun _ m => (fillFree m _ _).symm)

theorem restoreCert (factors : Factors p f) (c : p.Cut w)
    (h : Cert p.Cut id f w xs) : Cert (Cube E) id (eraseLinks p f) w xs := by
  classical
  intro u _ e
  let z : World E := fun i => if p.Free i then u i else w i
  have valid : p.Cut z := by
    intro j k r b
    by_cases eq : j = k
    · exact eq.symm ▸ b
    obtain ⟨x,y⟩ := link r eq
    simp only [z,y,↓reduceIte] at b
    simpa only [z,x,↓reduceIte] using c r b
  have m : Agree id w z xs := by
    intro i t
    have eq : w i = u i := e i t
    simp [z,eq]
  exact (factors.erase c).symm.trans ((h z valid m).trans
    (factors _ _ valid (fillCut ..) fun _ b => by simp [z,fillFree b,b]))

theorem toCube (d : Derivable p.Cut id f) :
    Derivable (Cube E) id (eraseLinks p f) := by
  classical
  constructor
  · intro x _
    obtain ⟨s,c⟩ := d.1 (fill p x False) (fillCut ..)
    exact ⟨s,fun u _ e => c _ (fillCut ..) (fillMatch e p)⟩
  · rintro B _ ⟨x,y,bx,by',ne⟩
    let D := fun u => ∃ v, B v ∧ u = fill p v False
    have sub : ∀ u, D u → p.Cut u := by
      rintro _ ⟨_,_,rfl⟩
      exact fillCut ..
    have mem (t) (b : B t) : D (fill p t False) := ⟨t,b,rfl⟩
    obtain ⟨i,n,_,_,⟨u,bu,rfl⟩,⟨v,bv,rfl⟩,diff⟩ := d.2 D sub
      ⟨_,_,mem x bx,mem y by',ne⟩
    have free := unused d (fillCut ..) (n _ (mem x bx))
    refine ⟨i,?_,u,v,bu,bv,?_⟩
    · intro w b s c
      apply n _ (mem w b) s
      intro z valid eq
      let r : World E := fun j => if p.Free j then z j else w j
      have ar : Agree id w r s := by
        intro j m
        have e : fill p w False j = z j := eq j m
        by_cases k : p.Free j
        · rw [fillFree k] at e
          simp [r,k,e]
        · simp [r,k]
      refine (c _ trivial ar).trans ?_
      exact rigidity d _ _ (fillCut ..) valid fun j m => by simp [fillFree m,r,m]
    · simpa only [id,fillFree free] using diff

theorem fromCube (factors : Factors p f) (d : Derivable (Cube E) id (eraseLinks p f)) :
    Derivable p.Cut id f := by
  constructor
  · intro x h
    obtain ⟨s,c⟩ := d.1 x trivial
    exact ⟨s,fun v b e => (factors.erase h).trans
      ((c _ trivial e).trans (factors.erase b).symm)⟩
  · rintro B sub ⟨x,y,a,b,ne⟩
    have diff : eraseLinks p f x ≠ eraseLinks p f y := by
      rwa [← factors.erase (sub x a),← factors.erase (sub y b)]
    obtain ⟨i,n,k⟩ := d.2 B (fun _ _ => trivial) ⟨x,y,a,b,diff⟩
    exact ⟨i,fun u h s c => n u h s (restoreCert factors (sub _ h) c),k⟩

theorem priceBoundary (y : Y) :
    (∃ m, Best p.Cut id f m) ↔ Factors p f ∧
      (∃ m, Best (Cube E) id (eraseLinks p f) m) := by
  rw [← derivation y,← derivation y]
  exact ⟨fun d => ⟨rigidity d,toCube d⟩,fun h => fromCube h.1 h.2⟩

end Koto.Prism
