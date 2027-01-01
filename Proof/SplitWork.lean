import Init

/-! Refinement with exact residual work. A mode may depend on every
previous microstep, including the steps erased by the observer. -/
namespace Koto.SplitWork

variable {S T A M H : Type}

abbrev Law (S A : Type) := S → A → S → Prop
abbrev Host (T A M : Type) := M → T → Option A → T → Prop

structure Policy (T A M H : Type) where
  choose : H → T → M
  update : H → T → Option A → T → H

inductive Trace (law : Law S A) : S → List A → S → Prop
  | nil {s} : Trace law s [] s
  | step {s a u l v} : law s a u → Trace law u l v → Trace law s (a::l) v

inductive Run (host : Host T A M) (p : Policy T A M H) :
    H → T → List A → Nat → H → T → Prop
  | nil {h t} : Run host p h t [] 0 h t
  | hidden {h t u l k g v} : host (p.choose h t) t none u →
      Run host p (p.update h t none u) u l k g v → Run host p h t l (k+1) g v
  | emit {h t a u l k g v} : host (p.choose h t) t (some a) u →
      Run host p (p.update h t (some a) u) u l k g v → Run host p h t (a::l) (k+1) g v

/-- Each emission creates a fixed amount of internal work. Work may
overlap subsequent emissions. At zero work all choices must be enabled. -/
structure Refines (law : Law S A) (host : Host T A M) (R : T → S → Prop)
    (due : T → Nat) (price : A → Nat) : Prop where
  hide : ∀ {t s m u}, R t s → host m t none u → R u s ∧ due t = due u + 1
  showStep : ∀ {t s m u a}, R t s → host m t (some a) u →
    ∃ v, law s a v ∧ R u v ∧ due u = due t + price a
  progress : ∀ {t s}, R t s → 0 < due t → ∀ m, ∃ u, host m t none u
  offer : ∀ {t s a v}, R t s → due t = 0 → law s a v →
    ∀ m, ∃ u, host m t (some a) u ∧ R u v

variable {law : Law S A} {host : Host T A M} {R : T → S → Prop}
  {due : T → Nat} {price : A → Nat} {p : Policy T A M H}
  {h g : H} {s v : S} {t u : T} {l : List A} {k : Nat}

def cost (price : A → Nat) (l : List A) :=
  l.foldr (fun a n => 1 + price a + n) 0

theorem balance (b : Refines law host R due price) (r : R t s)
    (run : Run host p h t l k g u) :
    (∃ v, Trace law s l v ∧ R u v) ∧ k + due u = due t + cost price l := by
  induction run generalizing s with
  | nil => exact ⟨⟨_,.nil,r⟩,by simp [cost]⟩
  | hidden a _ ih =>
    obtain ⟨z,e⟩ := b.hide r a
    obtain ⟨ok,eq⟩ := ih z
    exact ⟨ok,by omega⟩
  | emit a _ ih =>
    obtain ⟨w,x,y,z⟩ := b.showStep r a
    obtain ⟨⟨_,path,a⟩,eq⟩ := ih y
    refine ⟨⟨_,.step x path,a⟩,?_⟩
    simp only [cost,List.foldr_cons] at eq ⊢
    omega

/-- No new observable operation is needed to realize any outstanding
debt. This also rules out an infinite purely internal execution. -/
theorem drain (b : Refines law host R due price) (r : R t s) (p : Policy T A M H) (h : H) :
    ∃ g u, Run host p h t [] (due t) g u ∧ R u s ∧ due u = 0 := by
  generalize eq : due t = n
  induction n generalizing t h with
  | zero => exact ⟨_,_,.nil,r,eq⟩
  | succ n ih =>
    obtain ⟨u,step⟩ := b.progress r (by omega) (p.choose h t)
    obtain ⟨a,v⟩ := b.hide r step
    obtain ⟨g,z,path,ok,e⟩ := ih a (p.update h t none u) (by omega)
    exact ⟨_,_,.hidden step path,ok,e⟩

theorem append {xs : List A} (a : Run host p h t xs k g u)
    {j : Nat} {w : H} {z : T} (r : Run host p g u l j w z) :
    Run host p h t (xs ++ l) (k+j) w z := by
  induction a with
  | nil => simpa using r
  | hidden x _ ih =>
    rw [Nat.succ_add]
    exact .hidden x (ih r)
  | emit x _ ih =>
    rw [Nat.succ_add,List.cons_append]
    exact .emit x (ih r)

theorem realize (b : Refines law host R due price) (r : R t s)
    (path : Trace law s l v) (p : Policy T A M H) (h : H) :
    ∃ g u, Run host p h t l (due t + cost price l) g u ∧ R u v ∧ due u = 0 := by
  induction path generalizing t h with
  | nil => simpa [cost] using drain b r p h
  | @step s a z xs v e _ ih =>
    obtain ⟨g,u,pre,ok,zero⟩ := drain b r p h
    obtain ⟨w,step,y⟩ := b.offer ok zero e (p.choose g u)
    obtain ⟨_,_,_,pay⟩ := b.showStep ok step
    obtain ⟨j,q,rest,endRel,empty⟩ := ih y (p.update g u (some a) w)
    have time : cost price (a::xs) = due w + cost price xs + 1 := by
      simp only [cost,List.foldr_cons]
      omega
    rw [time]
    exact ⟨j,q,append pre (.emit step rest),endRel,empty⟩

theorem exact (b : Refines law host R due price) (r : R t s)
    (p : Policy T A M H) (h : H) (l : List A) :
    (∃ v, Trace law s l v) ↔ ∃ k g u, Run host p h t l k g u := by
  constructor
  · rintro ⟨_,path⟩
    obtain ⟨_,_,a,_⟩ := realize b r path p h
    exact ⟨_,_,_,a⟩
  rintro ⟨_,_,_,a⟩
  obtain ⟨_,z,_⟩ := (balance b r a).1
  exact ⟨_,z⟩

theorem stuck (b : Refines law host R due price) (r : R t s) (m : M) :
    (¬∃ a u, host m t a u) ↔ due t = 0 ∧ ¬∃ a v, law s a v := by
  constructor
  · intro no
    have zero : due t = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨_,e⟩ := b.progress r pos m
      exact no ⟨_,_,e⟩
    refine ⟨zero,?_⟩
    rintro ⟨_,_,e⟩
    obtain ⟨_,x,_⟩ := b.offer r zero e m
    exact no ⟨_,_,x⟩
  rintro ⟨z,no⟩ ⟨_|a,u,e⟩
  · have := (b.hide r e).2
    omega
  obtain ⟨_,x,_⟩ := b.showStep r e
  exact no ⟨_,_,x⟩

variable {U V B G : Type} {other : Host U A B} {Q : U → S → Prop}
  {left : U → Nat} {charge : A → Nat}

/-- Any implementations related to the same public state have the same
finite futures, even if one is replaced while the other still owes work. -/
theorem replace (a : Refines law host R due price) (b : Refines law other Q left charge)
    (x : R t s) {w : U} (y : Q w s) (p : Policy T A M H) (q : Policy U A B G)
    (h : H) (g : G) (l : List A) :
    (∃ k z u, Run host p h t l k z u) ↔ ∃ j f v, Run other q g w l j f v :=
  (exact a x p h l).symm.trans (exact b y q g l)

/-- Public synchrony does not require synchronized internal steps.
Every visible event occurs once. Its two residual costs add. -/
def together (a : Law S A) (b : Law V A) : Law (S × V) A :=
  fun s x v => a s.1 x v.1 ∧ b s.2 x v.2

inductive Both (a : Host T A M) (b : Host U A B) :
    M × B → T × U → Option A → T × U → Prop where
  | first {m n x y z} : a m x none y → Both a b (m,n) (x,z) none (y,z)
  | second {m n x y z} : b n x none y → Both a b (m,n) (z,x) none (z,y)
  | sync {m n x y w z e} : a m x (some e) y → b n w (some e) z →
      Both a b (m,n) (x,w) (some e) (y,z)

theorem compose {law' : Law V A} {Q' : U → V → Prop}
    (a : Refines law host R due price) (b : Refines law' other Q' left charge) :
    Refines (together law law') (Both host other)
      (fun t s => R t.1 s.1 ∧ Q' t.2 s.2) (fun t => due t.1 + left t.2)
      (fun e => price e + charge e) where
  hide := by
    rintro _ _ _ _ ⟨x,y⟩ step
    cases step with
    | first e =>
      obtain ⟨r,v⟩ := a.hide x e
      exact ⟨⟨r,y⟩,by dsimp at *; omega⟩
    | second e =>
      obtain ⟨r,v⟩ := b.hide y e
      exact ⟨⟨x,r⟩,by dsimp at *; omega⟩
  showStep := by
    rintro _ _ _ _ _ ⟨x,y⟩ step
    cases step with
    | sync e f =>
      obtain ⟨u,p,c,h⟩ := a.showStep x e
      obtain ⟨v,q,d,i⟩ := b.showStep y f
      exact ⟨(u,v),⟨p,q⟩,⟨c,d⟩,by dsimp at *; omega⟩
  progress := by
    rintro ⟨x,y⟩ _ ⟨r,s⟩ h ⟨m,n⟩
    by_cases z : 0 < due x
    · obtain ⟨_,e⟩ := a.progress r z m
      exact ⟨_,.first e⟩
    obtain ⟨_,e⟩ := b.progress s (by dsimp at *; omega) n
    exact ⟨_,.second e⟩
  offer := by
    rintro ⟨x,y⟩ _ _ _ ⟨r,s⟩ h ⟨i,j⟩ ⟨m,n⟩
    obtain ⟨_,e,u⟩ := a.offer r (by dsimp at *; omega) i m
    obtain ⟨_,f,v⟩ := b.offer s (by dsimp at *; omega) j n
    exact ⟨_,.sync e f,u,v⟩

end Koto.SplitWork
