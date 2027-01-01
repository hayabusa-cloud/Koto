import PrismStage

/-! A run-time pull can be answered by any replica. One common lower
and upper bound on the returned bits suffice. No comparison between
successive replicas is assumed. -/
namespace Koto.Prism

open Lookout

variable {E Y Z : Type} {p : Order E} {w v u : World E} {i j : E}
    {f : World E → Y} {xs : List E}

abbrev Feed (E : Type) := Nat → E → Bool
abbrev Log (E : Type) := List (E × Bool)

inductive Walk (feed : Feed E) : Nat → Script E Y → Log E → Y → Prop
  | ret {n : Nat} {y : Y} : Walk feed n (.ret y) [] y
  | yes {n : Nat} {i : E} {l r : Script E Y} {xs : Log E} {y : Y}
      (a : feed n i = true) (b : Walk feed (n+1) l xs y) :
      Walk feed n (.probe i l r) ((i,true)::xs) y
  | no {n : Nat} {i : E} {l r : Script E Y} {xs : Log E} {y : Y}
      (a : feed n i = false) (b : Walk feed (n+1) r xs y) :
      Walk feed n (.probe i l r) ((i,false)::xs) y

variable {feed : Feed E} {n : Nat} {g : Context E} {y : Y} {t : Script E Y} {log : Log E}

theorem terminates (t : Script E Y) (feed : Feed E) (n : Nat) : ∃ log y, Walk feed n t log y := by
  induction t generalizing n with
  | ret y => exact ⟨[],y,.ret⟩
  | probe i l r a b =>
    cases e : feed n i with
    | false =>
      obtain ⟨s,z,k⟩ := b (n+1)
      exact ⟨_,z,.no e k⟩
    | true =>
      obtain ⟨s,z,k⟩ := a (n+1)
      exact ⟨_,z,.yes e k⟩

def Records (w : World E) (log : Log E) :=
  ∀ i b, (i,b) ∈ log → (w i ↔ b = true)

theorem Walk.replay [DecidablePred w] (r : Walk feed n t log y) (h : Records w log) :
    eval w t = y := by
  induction r with
  | ret => rfl
  | @yes _ i _ _ _ _ _ _ ih =>
    have a : w i := (h i true List.mem_cons_self).mpr rfl
    simpa only [eval,a,↓reduceIte] using ih (fun j b e => h j b (List.mem_cons_of_mem _ e))
  | @no _ i _ _ _ _ _ _ ih =>
    have a : ¬ w i := fun x => Bool.false_ne_true ((h i false List.mem_cons_self).mp x)
    simpa only [eval,a,↓reduceIte] using ih (fun j b e => h j b (List.mem_cons_of_mem _ e))

def Bounded (u v : World E) (feed : Feed E) :=
  (∀ n i, u i → feed n i = true) ∧ (∀ n i, feed n i = true → v i)

def Consistent (u v : World E) (g : Context E) :=
  (∀ i, u i → g.neg i = true → False) ∧ (∀ i, g.pos i = true → v i)

variable [DecidableRel p.rel]

theorem Direct.unique (direct : Direct p g t) (r : Walk feed n t log y) :
    (log.map Prod.fst).Nodup ∧ ∀ j, j ∈ log.map Prod.fst → g.openAt j := by
  induction r generalizing g with
  | ret => simp
  | @yes _ i _ _ xs _ _ _ ih =>
    cases direct with
    | probe m left _ =>
      obtain ⟨d,b⟩ := ih left
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨⟨fun e => ?_,d⟩,?_⟩
      · have h := (b i e).1
        simp [Context.hit,p.refl] at h
      intro j e
      rcases List.mem_cons.mp e with rfl|k
      · exact m
      have h := (b j k).1
      simp [Context.hit] at h
      exact ⟨h.1,(b j k).2⟩
  | @no _ i _ _ xs _ _ _ ih =>
    cases direct with
    | probe m _ right =>
      obtain ⟨d,b⟩ := ih right
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨⟨fun e => ?_,d⟩,?_⟩
      · have h := (b i e).2
        simp [Context.miss,p.refl] at h
      intro j e
      rcases List.mem_cons.mp e with rfl|k
      · exact m
      have h := (b j k).2
      simp [Context.miss] at h
      exact ⟨(b j k).1,h.1⟩

theorem Direct.realize (direct : Direct p g t) (r : Walk feed n t log y)
    (s : Sound p g) (a : p.Cut u) (b : p.Cut v) (le : u ⊑ₚ v) (h : Bounded u v feed)
    (c : Consistent u v g) :
    ∃ w, p.Cut w ∧ u ⊑ₚ w ∧ w ⊑ₚ v ∧ g.Fits w ∧ Records w log := by
  induction r generalizing g with
  | ret =>
    refine ⟨_,visible b s.up,fun i e => ⟨le i e,c.1 i e⟩,fun _ e => e.1,
      ⟨fun j e => ⟨c.2 _ e,s.disjoint j e⟩,fun _ x e => e.2 x⟩,by simp [Records]⟩
  | @yes n i _ _ xs _ e _ ih =>
    cases direct with
    | probe m left _ =>
      have fit : Consistent u v (g.hit p i) := by
        refine ⟨c.1,?_⟩
        intro j t
        simp [Context.hit] at t
        exact t.elim (c.2 _) (fun k => b k (h.2 n i e))
      obtain ⟨z,k,l,d,q,x⟩ := ih left (s.hit m) fit
      have bit : z i := q.1 i (by simp [Context.hit,p.refl])
      refine ⟨z,k,l,d,⟨fun j t => q.1 j (by simp [Context.hit,t]),q.2⟩,?_⟩
      intro j value mem
      rcases List.mem_cons.mp mem with eq|t
      · cases eq; simp [bit]
      · exact x _ _ t
  | @no n i _ _ xs _ e _ ih =>
    cases direct with
    | probe m _ right =>
      have fit : Consistent u v (g.miss p i) := by
        refine ⟨?_,c.2⟩
        intro j t pos
        simp [Context.miss] at pos
        exact pos.elim (c.1 _ t) (fun k => Bool.false_ne_true (e.symm.trans (h.1 n i (a k t))))
      obtain ⟨z,k,l,d,q,x⟩ := ih right (s.miss m) fit
      have bit : ¬ z i := q.2 i (by simp [Context.miss,p.refl])
      refine ⟨z,k,l,d,⟨q.1,fun j t => q.2 j (by simp [Context.miss,t])⟩,?_⟩
      intro j value mem
      rcases List.mem_cons.mp mem with eq|t
      · cases eq; simp [bit]
      · exact x _ _ t

theorem moving (a : p.Cut u) (b : p.Cut v) (le : u ⊑ₚ v) (h : Bounded u v feed)
    (r : Walk feed n (stage p (initial E) t) log y) :
    (log.map Prod.fst).Nodup ∧ ∃ w, p.Cut w ∧ u ⊑ₚ w ∧ w ⊑ₚ v ∧ Records w log ∧
      ∀ inst : DecidablePred w, @eval E Y w inst t = y := by
  have d := emitted p (initial E) t
  obtain ⟨w,c,l,k,g,e⟩ := d.realize r (emptySound p) a b le h (by simp [Consistent,initial])
  refine ⟨(d.unique r).1,w,c,l,k,e,?_⟩
  intro inst
  exact (specializes c g t).symm.trans (r.replay e)

end Koto.Prism
