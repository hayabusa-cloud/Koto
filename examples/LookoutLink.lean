import LookoutSplit

/-! Observable dependent sequencing and private caches. -/
namespace Koto.Lookout

variable {W I R Y Z : Type} {P B : W → Prop} {a : W → I → R} {f : W → Y}
  {w v : W} {i : I} {xs ys : List I}

def Derivable (P : W → Prop) (a : W → I → R) (f : W → Y) :=
  Local P a f ∧ Separable P a f

theorem derivation (y : Y) : Derivable P a f ↔ ∃ m, Best P a f m := by
  rw [synthesize y]
  exact ⟨fun h => ⟨h.1,h.2.test⟩,fun h => ⟨h.1,h.2.lift h.1⟩⟩

def fiber (P : W → Prop) (f : W → Y) (y : Y) := fun w => P w ∧ f w = y
def bind (f : W → Y) (k : Y → W → Z) := fun w => (f w,k (f w) w)

variable {k : Y → W → Z} {g : W → Z}

theorem joinCert (c : Cert P a f w xs) (d : Cert (fiber P f (f w)) a (k (f w)) w ys) :
    Cert P a (bind f k) w (xs ++ ys) := by
  intro u p eq
  have e := c u p fun i m => eq i (List.mem_append_left _ m)
  have r := d u ⟨p,e.symm⟩ fun i m => eq i (List.mem_append_right _ m)
  simp only [bind,← e,r]

theorem needBind :
    Need P a (bind f k) w i ↔
      Need P a f w i ∨ Need (fiber P f (f w)) a (k (f w)) w i := by
  constructor
  · intro n
    by_cases b : Need P a f w i
    · exact .inl b
    · apply Or.inr
      intro t d
      apply Classical.byContradiction
      intro m
      apply b
      intro s c
      exact (List.mem_append.mp (n _ (joinCert c d))).resolve_right m
  · rintro (n|n) s e
    · exact n s fun u p h => congrArg Prod.fst (e u p h)
    · apply n s
      rintro u ⟨p,d⟩ h
      have eq : k (f w) w = k (f u) u := congrArg Prod.snd (e u p h)
      rwa [d] at eq

theorem needPair :
    Need P a (fun w => (f w,g w)) w i ↔ Need P a f w i ∨ Need P a g w i := by
  constructor
  · intro n
    rcases (needBind (k:=fun _ => g)).mp n with h|h
    · exact .inl h
    · exact .inr fun t c => h t fun u b => c u b.1
  · rintro (n|n) t c
    · exact n t fun u p e => congrArg Prod.fst (c u p e)
    · exact n t fun u p e => congrArg Prod.snd (c u p e)

theorem Derivable.bindRule (h : Derivable P a f)
    (b : ∀ y, Derivable (fiber P f y) a (k y)) : Derivable P a (bind f k) := by
  constructor
  · intro u p
    obtain ⟨s,c⟩ := h.1 u p
    obtain ⟨t,d⟩ := (b (f u)).1 u ⟨p,rfl⟩
    exact ⟨s++t,joinCert c d⟩
  · intro D sub diff
    by_cases v : Varies D f
    · obtain ⟨j,n,e⟩ := h.2 D sub v
      exact ⟨j,fun u t => needBind.mpr (.inl (n u t)),e⟩
    · obtain ⟨x,y,bx,by',ne⟩ := diff
      have same (u) (t : D u) : f u = f x := Classical.byContradiction fun d =>
        v ⟨u,x,t,bx,d⟩
      have d : k (f x) x ≠ k (f x) y := by
        intro e
        exact ne (by simp only [bind,same y by',e])
      obtain ⟨j,n,e⟩ := (b (f x)).2 D (fun u t => ⟨sub u t,same u t⟩) ⟨x,y,bx,by',d⟩
      refine ⟨j,fun u t => needBind.mpr (.inr ?_),e⟩
      rw [same u t]
      exact n u t

theorem Derivable.pair (h : Derivable P a f) (k : Derivable P a g) :
    Derivable P a (fun w => (f w,g w)) := by
  constructor
  · intro u p
    obtain ⟨s,c⟩ := h.1 u p
    obtain ⟨t,d⟩ := k.1 u p
    exact ⟨s++t,fun v q e => Prod.ext
      (c v q fun _ m => e _ (List.mem_append_left _ m))
      (d v q fun _ m => e _ (List.mem_append_right _ m))⟩
  · rintro D sub ⟨u,v,p,q,d⟩
    by_cases e : f u = f v
    · obtain ⟨j,n,s⟩ := k.2 D sub ⟨u,v,p,q,fun z => d (Prod.ext e z)⟩
      exact ⟨j,fun w m => needPair.mpr (.inr (n w m)),s⟩
    · obtain ⟨j,n,s⟩ := h.2 D sub ⟨u,v,p,q,e⟩
      exact ⟨j,fun w m => needPair.mpr (.inl (n w m)),s⟩

def cache (P : W → Prop) (a : W → I → R) (v : W) (xs : List I) :=
  fun w => P w ∧ Agree a v w xs

theorem needCache (finite : ∃ s, Cert P a f w s) (eq : Agree a v w xs) :
    Need (cache P a v xs) a f w i ↔ Need P a f w i ∧ i ∉ xs := by
  classical
  constructor
  · intro n
    constructor
    · exact fun t c => n t fun u b => c u b.1
    · intro m
      have lift (t : List I) (c : Cert P a f w t) : False := by
        have mem := n (t.filter (· != i)) fun u h e => c u h.1 fun j b => by
          by_cases d : j = i
          · subst j
            exact (eq i m).symm.trans (h.2 i m)
          · exact e _ (by simp [b,d])
        simp at mem
      exact finite.elim lift
  · rintro ⟨n,b⟩ s d
    refine (List.mem_append.mp (n (xs ++ s) ?_)).resolve_left b
    intro u p e
    exact d u ⟨p,fun j t => (eq j t).trans (e j (List.mem_append_left _ t))⟩
      fun j m => e j (List.mem_append_right _ m)

theorem Derivable.resume (h : Derivable P a f) (v : W) (xs : List I) :
    Derivable (cache P a v xs) a f := by
  constructor
  · intro u b
    obtain ⟨t,c⟩ := h.1 u b.1
    exact ⟨t,fun _ p => c _ p.1⟩
  · intro D sub d
    obtain ⟨j,n,e⟩ := h.2 D (fun u t => (sub u t).1) d
    refine ⟨j,fun u t => (needCache (h.1 u (sub u t).1) (sub u t).2).mpr ⟨n u t,?_⟩,e⟩
    intro m
    obtain ⟨x,y,b,c,r⟩ := e
    exact r (((sub x b).2 _ m).symm.trans ((sub y c).2 _ m))

end Koto.Lookout
