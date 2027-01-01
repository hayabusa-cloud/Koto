import CutLocal

/-! Independent sites can be interleaved without sharing a phase counter.
The reverse argument freezes a live cut on the other side. -/
namespace Koto.CutProduct
open CutEvidence
variable {X Y A B I J O P D E : Type} (u : World X A I O D) (v : World Y B J P E)

def interleave : World (X × Y) (A ⊕ B) (I × J) (O × P) (D × E) where
  edge s t := u.edge s.1 t.1 ∧ s.2 = t.2 ∨ s.1 = t.1 ∧ v.edge s.2 t.2
  writes s t
    | .inl a => s.1 ≠ t.1 ∧ u.writes s.1 t.1 a
    | .inr b => s.2 ≠ t.2 ∧ v.writes s.2 t.2 b
  live k s := u.live k.1 s.1 ∧ v.live k.2 s.2
  sees k s := (u.sees k.1 s.1,v.sees k.2 s.2)
  reads k
    | .inl a => u.reads k.1 a
    | .inr b => v.reads k.2 b
  need s := (u.need s.1,v.need s.2)

def Both (L : A → Type) (M : B → Type) : A ⊕ B → Type
  | .inl a => L a
  | .inr b => M b

variable {L : A → Type} {M : B → Type}

def pair (f : Mark X L) (g : Mark Y M) : Mark (X × Y) (Both L M) :=
  fun s z => match z with
    | .inl a => f s.1 a
    | .inr b => g s.2 b

theorem merge {f : Mark X L} {g : Mark Y M} (l : Works u f) (r : Works v g) :
    Works (interleave u v) (pair f g) := by
  obtain ⟨lf,ls⟩ := l
  obtain ⟨rf,rs⟩ := r
  constructor
  · rintro ⟨x,y⟩ ⟨z,w⟩ (⟨e,rfl⟩|⟨rfl,e⟩) (a|b) no
    · by_cases q : x = z
      · subst z; rfl
      exact lf x z e a (fun ok => no ⟨q,ok⟩)
    · rfl
    · rfl
    by_cases q : y = w
    · subst w; rfl
    exact rf y w e b (fun ok => no ⟨q,ok⟩)
  rintro ⟨i,j⟩ ⟨x,y⟩ ⟨z,w⟩ ⟨⟨ax,ay⟩,⟨az,aw⟩,eq,ne⟩
  by_cases e : u.need x = u.need z
  · have d : v.need y ≠ v.need w := fun t => ne (Prod.ext e t)
    obtain ⟨b,m,n⟩ := rs j y w ⟨ay,aw,congrArg Prod.snd eq,d⟩
    exact ⟨.inr b,m,n⟩
  obtain ⟨a,m,n⟩ := ls i x z ⟨ax,az,congrArg Prod.fst eq,e⟩
  exact ⟨.inl a,m,n⟩

theorem combine (l : Feasible u L) (r : Feasible v M) :
    Feasible (interleave u v) (Both L M) := by
  obtain ⟨f,lf⟩ := (existence u).mp l
  obtain ⟨g,rg⟩ := (existence v).mp r
  exact (existence _).mpr ⟨_,merge u v lf rg⟩

/-- No side information about the initial component can be stored elsewhere. -/
def Connected (w : World X A I O D) := ∀ f : X → Prop,
  (∀ x y, w.edge x y → f x → f y) → (∀ x y, w.edge x y → f y → f x) →
  ∀ x y, f x → f y

def leftSlice (f : Mark (X × Y) (Both L M)) (y : Y) : Mark X L :=
  fun s a => f (s,y) (.inl a)

def rightSlice (f : Mark (X × Y) (Both L M)) (x : X) : Mark Y M :=
  fun t b => f (x,t) (.inr b)

theorem project (cu : Connected u) (cv : Connected v)
    {i x j y} (onX : u.live i x) (onY : v.live j y)
    {f : Mark (X × Y) (Both L M)} (ok : Works (interleave u v) f) :
    Works u (leftSlice f y) ∧ Works v (rightSlice f x) := by
  obtain ⟨frame,sep⟩ := ok
  constructor
  · constructor
    · exact fun s t e a no => frame (s,y) (t,y) (.inl ⟨e,rfl⟩) (.inl a) (fun k => no k.2)
    rintro l s t ⟨p,q,eq,ne⟩
    obtain ⟨a|b,read,diff⟩ := sep (l,j) (s,y) (t,y)
      ⟨⟨p,onY⟩,⟨q,onY⟩,Prod.ext eq rfl,fun h => ne (congrArg Prod.fst h)⟩
    · exact ⟨a,read,diff⟩
    let eqAt z := f (s,y) (.inr b) = f (z,y) (.inr b)
    have stay (c d) (e : u.edge c d) := frame (c,y) (d,y) (.inl ⟨e,rfl⟩)
      (.inr b) (fun k => k.1 rfl)
    exact False.elim (diff (cu eqAt (fun c d e h => h.trans (stay c d e))
      (fun c d e h => h.trans (stay c d e).symm) s t rfl))
  constructor
  · exact fun s t e b no => frame (x,s) (x,t) (.inr ⟨rfl,e⟩) (.inr b) (fun k => no k.2)
  rintro l s t ⟨p,q,eq,ne⟩
  obtain ⟨a|b,read,diff⟩ := sep (i,l) (x,s) (x,t)
    ⟨⟨onX,p⟩,⟨onX,q⟩,Prod.ext rfl eq,fun h => ne (congrArg Prod.snd h)⟩
  · let eqAt z := f (x,s) (.inl a) = f (x,z) (.inl a)
    have stay (c d) (e : v.edge c d) := frame (x,c) (x,d) (.inr ⟨rfl,e⟩)
      (.inl a) (fun k => k.1 rfl)
    exact False.elim (diff (cv eqAt (fun c d e h => h.trans (stay c d e))
      (fun c d e h => h.trans (stay c d e).symm) s t rfl))
  exact ⟨b,read,diff⟩

/-- An idle sibling cannot provide extra storage in a connected product. -/
theorem independent (cu : Connected u) (cv : Connected v)
    (left : ∃ i x, u.live i x) (right : ∃ j y, v.live j y) :
    Feasible (interleave u v) (Both L M) ↔ Feasible u L ∧ Feasible v M := by
  refine ⟨fun ok => ?_,fun pair => combine u v pair.1 pair.2⟩
  obtain ⟨f,h⟩ := (existence _).mp ok
  obtain ⟨_,_,a⟩ := left
  obtain ⟨_,_,b⟩ := right
  obtain ⟨l,r⟩ := project u v cu cv a b h
  exact ⟨(existence _).mpr ⟨_,l⟩,(existence _).mpr ⟨_,r⟩⟩

open CutLocal
variable {P₁ P₂ : Type} (p : Port X A P₁) (q : Port Y B P₂)

def isolate : Port (X × Y) (A ⊕ B) (P₁ ⊕ P₂) where
  input
    | .inl a, x, y => .inl (p.input a x.1 y.1)
    | .inr b, x, y => .inr (q.input b x.2 y.2)
  grant
    | .inl a, .inl c => p.grant a c
    | .inr b, .inr d => q.grant b d
    | _, _ => False

theorem install (l : Installed u p L) (r : Installed v q M) :
    Installed (interleave u v) (isolate p q) (Both L M) := by
  obtain ⟨f,lf,ld⟩ := (test _ _).mp l
  obtain ⟨g,rg,rd⟩ := (test _ _).mp r
  apply (test _ _).mpr
  refine ⟨_,merge u v lf rg,?_⟩
  rintro (a|b) x y z t ⟨⟨xy,h⟩,⟨zt,k⟩,e⟩ eq
  · have edge {s t : X × Y} (st : (interleave u v).edge s t) (ne : s.1 ≠ t.1) :=
      (st.resolve_right fun m => ne m.1).1
    exact ld a x.1 y.1 z.1 t.1
      ⟨⟨edge xy h.1,h.2⟩,⟨edge zt k.1,k.2⟩,Sum.inl.inj e⟩ fun c m => eq (.inl c) m
  have edge {s t : X × Y} (st : (interleave u v).edge s t) (ne : s.2 ≠ t.2) :=
    (st.resolve_left fun m => ne m.2).2
  exact rd b x.2 y.2 z.2 t.2
    ⟨⟨edge xy h.1,h.2⟩,⟨edge zt k.1,k.2⟩,Sum.inr.inj e⟩ fun d m => eq (.inr d) m

/-- Label cuts by histories so an actual write is never a self-loop. -/
def Moves (w : World X A I O D) := ∀ a x y, Put w a x y → x ≠ y

theorem compositional (cu : Connected u) (cv : Connected v) (mu : Moves u) (mv : Moves v)
    (left : ∃ i x, u.live i x) (right : ∃ j y, v.live j y) :
    Installed (interleave u v) (isolate p q) (Both L M) ↔ Installed u p L ∧ Installed v q M := by
  refine ⟨fun ok => ?_,fun h => install u v p q h.1 h.2⟩
  obtain ⟨f,h,det⟩ := (test _ _).mp ok
  obtain ⟨i,x,a⟩ := left
  obtain ⟨j,y,b⟩ := right
  obtain ⟨l,r⟩ := project u v cu cv a b h
  refine ⟨(test _ _).mpr ⟨_,l,?_⟩,(test _ _).mpr ⟨_,r,?_⟩⟩
  · rintro c s t z k ⟨e,d,eq⟩ agree
    refine det (.inl c) (s,y) (t,y) (z,y) (k,y)
      ⟨⟨.inl ⟨e.1,rfl⟩,mu _ _ _ e,e.2⟩,⟨.inl ⟨d.1,rfl⟩,mu _ _ _ d,d.2⟩,
        congrArg Sum.inl eq⟩ ?_
    rintro (m|m) g
    · exact agree m g
    contradiction
  rintro c s t z k ⟨e,d,eq⟩ agree
  refine det (.inr c) (x,s) (x,t) (x,z) (x,k)
    ⟨⟨.inr ⟨rfl,e.1⟩,mv _ _ _ e,e.2⟩,⟨.inr ⟨rfl,d.1⟩,mv _ _ _ d,d.2⟩,
      congrArg Sum.inr eq⟩ ?_
  rintro (m|m) g
  · contradiction
  exact agree m g

end Koto.CutProduct
