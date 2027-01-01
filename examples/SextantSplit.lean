import SextantSize

namespace Koto.Sextant
variable {X : Type} {P : X → Prop} {m n : Nat}

theorem Size.part (a : Size X n) (P : X → Prop) : ∃ k, Size {x // P x} k := by
  classical
  obtain ⟨xs,d,p,rfl⟩ := a
  let ys := xs.filter (fun x => decide (P x))
  have h : ∀ x, x ∈ ys → P x := fun _ v => of_decide_eq_true (List.mem_filter.mp v).2
  let zs := ys.attachWith P h
  have nd : (zs.map Subtype.val).Nodup := by
    have e : zs.map Subtype.val = ys := by simp [zs]
    rw [e]
    exact d.sublist List.filter_sublist
  refine ⟨_,zs,?_,fun x => ?_,rfl⟩
  · exact (List.pairwise_map.mp nd).imp (fun v e => v (congrArg Subtype.val e))
  exact (List.mem_attachWith h x).mpr (List.mem_filter.mpr ⟨p _,decide_eq_true x.property⟩)

theorem Size.minus (a : Size X n) (b : Size {x // ¬ P x} m) :
    Size {x // P x} (n-m) := by
  obtain ⟨k,c⟩ := a.part P
  let f : {x // P x} ⊕ {x // ¬ P x} → X := Sum.elim Subtype.val Subtype.val
  have z : Size X (k+m) := by
    apply (c.plus b).via f
    · rintro (x|x) (y|y) e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact False.elim (y.property (Eq.mp (congrArg P e) x.property))
      · exact False.elim (x.property (Eq.mpr (congrArg P e) y.property))
      exact congrArg Sum.inr (Subtype.ext e)
    intro x
    by_cases q : P x
    · exact ⟨.inl ⟨x,q⟩,rfl⟩
    exact ⟨.inr ⟨x,q⟩,rfl⟩
  rwa [a.unique z,Nat.add_sub_cancel]

end Koto.Sextant
