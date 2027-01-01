import SkiffProgress

namespace Koto.Skiff
variable {E P S : Type}

abbrev Edges (E : Type) := E → E → Prop

inductive Way (d : Edges E) : E → E → Prop where
  | stay (x) : Way d x x
  | next {x y z} (head : d x y) (tail : Way d y z) : Way d x z

theorem Way.join {d : Edges E} {x y z} (a : Way d x y) (b : Way d y z) : Way d x z := by
  induction a with
  | stay => exact b
  | next h _ ih => exact .next h (ih b)

def close (d : Edges E) : Order E := ⟨Way d,Way.stay,Way.join⟩

theorem edge {d : Edges E} {x y} (a : d x y) : close d x y := .next a (.stay _)

def augment (R : Order P) (h : Edges P) := close fun a b => R a b ∨ h a b

variable (R : Order E) (p : P → E) (h : Edges P)

def project : Order P := ⟨fun a b => R (p a) (p b),fun _ => R.self _,R.via⟩

def link : Order E :=
  augment R (fun x y => ∃ i j, x = p i ∧ y = p j ∧ h i j)

abbrev front := augment (project R p) h

theorem retain {x y} (a : R x y) : link R p h x y := edge (.inl a)

theorem lift {i j} (a : front R p h i j) : link R p h (p i) (p j) := by
  induction a with
  | stay => exact .stay _
  | @next a b c t _ ih =>
    apply (link R p h).via _ ih
    rcases t with d|d
    · exact retain R p h d
    exact edge (.inr ⟨a,b,rfl,rfl,d⟩)

/-- A path that uses the client has a first entry and a last exit.
The part between them depends only on the public reachability relation. -/
theorem splitPath {x y} (a : link R p h x y) : R x y ∨
    ∃ i j, R x (p i) ∧ front R p h i j ∧ R (p j) y := by
  induction a with
  | stay => exact .inl (R.self _)
  | @next x b y t _ ih =>
    rcases t with d|⟨i,j,rfl,rfl,v⟩
    · rcases ih with q|⟨u,w,g,c,r⟩
      · exact .inl (R.via d q)
      exact .inr ⟨u,w,R.via d g,c,r⟩
    rcases ih with q|⟨u,w,g,c,r⟩
    · exact .inr ⟨i,j,R.self _,edge (.inr v),q⟩
    exact .inr ⟨i,w,R.self _,.next (.inr v) (.next (.inl g) c),r⟩

theorem publicPath {i j} :
    link R p h (p i) (p j) ↔ front R p h i j := by
  refine ⟨fun a => ?_,lift R p h⟩
  rcases splitPath R p h a with t|⟨u,w,b,c,d⟩
  · exact edge (.inl t)
  exact .next (.inl b) (c.join (edge (.inl d)))

def imageOf (loc : E → S) (u : Mark E) : Mark S := fun s => ∃ e, u e ∧ loc e = s

def atSites (C : Permit S) (loc : E → S) : Permit E where
  ok u := C.ok (imageOf loc u)
  less h := C.less (by
    rintro _ ⟨e,t,rfl⟩
    exact ⟨e,h e t,rfl⟩)
  idle := C.less (by rintro _ ⟨_,a,_⟩;exact a) C.idle

variable (loc : E → S)

def span (a b : P) : Mark S :=
  imageOf loc (fun x => R (p a) x ∧ R x (p b))

def expandSpan (D : Order P) (f : P → P → Mark S) (a b : P) : Mark S :=
  fun s => ∃ i j, D a i ∧ f i j s ∧ D j b

theorem interval (a b : P) :
    span (link R p h) p loc a b =
    expandSpan (front R p h) (span R p loc) a b := by
  funext s
  apply propext
  constructor
  · rintro ⟨x,⟨l,r⟩,rfl⟩
    have left : ∃ i, front R p h a i ∧ R (p i) x := by
      rcases splitPath R p h l with t|⟨i,j,u,w,v⟩
      · exact ⟨a,.stay _,t⟩
      exact ⟨j,.next (.inl u) w,v⟩
    obtain ⟨i,u,v⟩ := left
    rcases splitPath R p h r with t|⟨j,k,m,n,o⟩
    · exact ⟨i,b,u,⟨x,⟨v,t⟩,rfl⟩,.stay _⟩
    exact ⟨i,j,u,⟨x,⟨v,m⟩,rfl⟩,n.join (edge (.inl o))⟩
  rintro ⟨i,j,u,⟨x,⟨v,w⟩,rfl⟩,t⟩
  exact ⟨x,⟨(link R p h).via (lift R p h u) (retain R p h v),
    (link R p h).via (retain R p h w) (lift R p h t)⟩,rfl⟩

end Koto.Skiff
