import Proof.Observation

/-! The router sees events, not the administrative progress of either
    endpoint. It may store messages, synchronize both sides, select one
    side, or carry out an observable step of its own. -/
namespace Koto.Observation

abbrev Router (C A B E : Type) := C → Option A → Option B → E → C → Prop

variable {X Y U V A B C E : Type}

def Optional (act : Action X A) (x : X) : Option A → X → Prop
  | none, u => x = u
  | some a, u => act x a u

def join (r : Router C A B E) (left : Action X A) (right : Action U B) :
    Action (X × U × C) E :=
  fun x e y => ∃ a b, r x.2.2 a b e y.2.2 ∧
    Optional left x.1 a y.1 ∧ Optional right x.2.1 b y.2.1

def parallel (r : Router C A B E) (S : Machine X A) (P : Machine U B) :
    Machine (X × U × C) E where
  act := join r S.act P.act
  silent x y :=
    (S.silent x.1 y.1 ∧ x.2 = y.2) ∨
    (P.silent x.2.1 y.2.1 ∧ x.1 = y.1 ∧ x.2.2 = y.2.2)

def product (R : X → Y → Nat → Prop) (L : U → V → Nat → Prop) :
    (X × U × C) → (Y × V × C) → Nat → Prop :=
  fun x y n => x.2.2 = y.2.2 ∧ ∃ i j, n = i+j ∧ R x.1 y.1 i ∧ L x.2.1 y.2.1 j

namespace Ranked
variable {S : Machine X A} {T : Action Y A} {R : X → Y → Nat → Prop} {k : Nat}
  {P : Machine U B} {Q : Action V B} {L : U → V → Nat → Prop} {d : Nat}

private theorem project_optional (h : Ranked S T R k) (rel : R x y n)
    (act : Optional S.act x a u) : ∃ v m, Optional T y a v ∧ R u v m := by
  cases a with
  | none => cases (show x = u from act); exact ⟨_,_,rfl,rel⟩
  | some => exact h.forward rel act

private theorem lift_optional (h : Ranked S T R k) (rel : R x y 0)
    (act : Optional T y a v) : ∃ u m, Optional S.act x a u ∧ R u v m := by
  cases a with
  | none => cases (show y = v from act); exact ⟨_,_,rfl,rel⟩
  | some => exact h.backward rel act

/-- Arbitrary stateful synchronization preserves the local criterion.
    The bound adds across components and is independent of router state. -/
theorem parallel (left : Ranked S T R k) (right : Ranked P Q L d)
    (r : Router C A B E) :
    Ranked (Observation.parallel r S P) (join r T Q) (product R L) (k+d) where
  bound := by
    rintro _ _ _ ⟨_,i,j,rfl,h,g⟩
    exact Nat.add_le_add (left.bound h) (right.bound g)
  decrease := by
    rintro ⟨x,u,c⟩ ⟨y,v,b⟩ _ ⟨x',u',c'⟩ ⟨eq,i,j,rfl,h,g⟩ (⟨act,same⟩|⟨act,same,keep⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u,c) = (u',c') from same)
      obtain ⟨m,lt,one⟩ := left.decrease h act
      exact ⟨m+j,by omega,eq,m,j,rfl,one,g⟩
    · cases (show x = x' from same)
      cases (show c = c' from keep)
      obtain ⟨m,lt,one⟩ := right.decrease g act
      exact ⟨i+m,by omega,eq,i,m,rfl,h,one⟩
  progress := by
    rintro ⟨x,u,c⟩ _ n ⟨_,i,j,total,h,g⟩
    cases i with
    | succ i =>
      obtain ⟨x',step⟩ := left.progress h
      exact ⟨(x',u,c),.inl ⟨step,rfl⟩⟩
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨u',step⟩ := right.progress g
        exact ⟨(x,u',c),.inr ⟨step,rfl,rfl⟩⟩
  forward := by
    rintro x y _ e u ⟨eq,_,_,rfl,h,g⟩ ⟨a,b,route,l,rhs⟩
    obtain ⟨y',i,one,h'⟩ := left.project_optional h l
    obtain ⟨v',j,two,g'⟩ := right.project_optional g rhs
    exact ⟨(y',v',u.2.2),i+j,⟨a,b,eq ▸ route,one,two⟩,rfl,i,j,rfl,h',g'⟩
  backward := by
    rintro x y e v ⟨eq,i,j,sum,h,g⟩ ⟨a,b,route,l,rhs⟩
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    obtain ⟨x',i,one,h'⟩ := left.lift_optional h l
    obtain ⟨u',j,two,g'⟩ := right.lift_optional g rhs
    exact ⟨(x',u',v.2.2),i+j,⟨a,b,eq.symm ▸ route,one,two⟩,rfl,i,j,rfl,h',g'⟩

end Ranked

/-- Every reachable cut has a finite continuation to a specified goal.
    This is an ability to finish, independent of which actions run. -/
def Recoverable (act : Action X A) (x : X) (goal : X → Prop) : Prop :=
  ∀ es u, Path act x es u → ∃ fs v, Path act u fs v ∧ goal v

theorem Ranked.recoverable {S : Machine X A} {T : Action Y A} {R : X → Y → Nat → Prop}
    (h : Ranked S T R k) (rel : R x y n) {good : X → Prop} {done : Y → Prop}
    (agree : ∀ {x y n}, R x y n → (good x ↔ done y)) :
    Recoverable (Weak S) x good ↔ Recoverable T y done := by
  constructor
  · intro finish es v path
    obtain ⟨u,_,seen,next⟩ := h.lift_path rel path
    obtain ⟨_,_,rest,ok⟩ := finish _ _ seen
    obtain ⟨_,_,tail,last⟩ := h.project_path next rest
    exact ⟨_,_,tail,(agree last).mp ok⟩
  · intro finish es u path
    obtain ⟨v,_,seen,next⟩ := h.project_path rel path
    obtain ⟨_,_,rest,ok⟩ := finish _ _ seen
    obtain ⟨_,_,tail,last⟩ := h.lift_path next rest
    exact ⟨_,_,tail,(agree last).mpr ok⟩

end Koto.Observation
