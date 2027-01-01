import TelltaleHorizon

namespace Koto.Telltale

structure Mark (N : Type) where
  side : Bool
  node : N
  bit : Bool

variable {N V I : Type}

def pairs (p : N → Prop) : State Bool (Mark N) := fun s x y =>
  x.side = y.side ∧ x.node = y.node ∧ (x.bit = y.bit ∨ (x.side = s ∧ p x.node))

noncomputable def view (p : N → Prop) (s : Bool) (x : Mark N) := by
  classical
  exact (x.side, x.node, if x.side = s ∧ p x.node then none else some x.bit)

theorem observes (p : N → Prop) (s : Bool) : pairs p s = kernel (view p s) := by
  classical
  funext x y
  obtain ⟨u,i,b⟩ := x
  obtain ⟨v,j,c⟩ := y
  by_cases h : u = v <;> by_cases k : i = j <;>
    simp [pairs,kernel,view,h,k] <;> split <;> simp_all

def bucket (up : N → Option N) (s : Bool) (x : Mark N) :=
  if x.side = s then some x.node else up x.node

def contact (up : N → Option N) (s : Bool) : Link Bool (Mark N) :=
  ⟨!s,s,kernel fun x => (bucket up s x, x.bit)⟩

def network (up : N → Option N) : Net Bool (Mark N) := fun e => ∃ s, e = contact up s

/-- A protected bit can cross a bucket exactly when a child
still has its bit hidden at the sending endpoint. -/
theorem cross (up : N → Option N) (p : N → Prop) (s : Bool) (i : N) (b c : Bool) :
    packet (pairs p) (contact up s) ⟨s,i,b⟩ ⟨s,i,c⟩ ↔
      b = c ∨ ∃ j, up j = some i ∧ p j := by
  classical
  constructor
  · intro h
    by_cases bad : ∃ j, up j = some i ∧ p j
    · exact .inr bad
    left
    let test := fun z : Option N × Bool => if z.1 = some i then z.2 else false
    let f := fun x : Mark N => test (bucket up s x,x.bit)
    suffices f ⟨s,i,b⟩ = f ⟨s,i,c⟩ by simpa [f,test,bucket] using this
    apply h.respects
    · rintro ⟨u,j,d⟩ ⟨v,k,a⟩ h
      change u = v ∧ j = k ∧ (d = a ∨ (u = !s ∧ p j)) at h
      rcases h with ⟨rfl,rfl,rfl|⟨rfl,t⟩⟩
      · rfl
      have z : up j ≠ some i := fun e => bad ⟨j,e,t⟩
      cases s <;> simp [f,test,bucket,z]
    exact fun _ _ e => congrArg test e
  rintro (rfl|⟨j,e,h⟩)
  · exact .id _
  have a (d : Bool) : (contact up s).guard ⟨s,i,d⟩ ⟨!s,j,d⟩ := by
    cases s <;> simp [contact,kernel,bucket,e]
  have m : pairs p (!s) ⟨!s,j,b⟩ ⟨!s,j,c⟩ := ⟨rfl,rfl,.inr ⟨rfl,h⟩⟩
  exact .chain (.hidden (a b)) (.chain (.localEq m) (.rev (.hidden (a c))))

theorem tickPair (up : N → Option N) (p : N → Prop) :
    tick (network up) (pairs p) = pairs (fun i => p i ∧ ∃ j, up j = some i ∧ p j) := by
  apply antisymm
  · rintro s ⟨u,i,b⟩ ⟨v,j,c⟩ h
    have d := descends _ _ _ h
    simp only [pairs] at d ⊢
    rcases d with ⟨rfl,rfl,e|⟨rfl,k⟩⟩
    · exact ⟨rfl,rfl,.inl e⟩
    have a := (cross up p u i b c).mp (h.2.2 _ ⟨u,rfl⟩ rfl)
    exact ⟨rfl,rfl,a.imp_right fun z => ⟨rfl,k,z⟩⟩
  rintro s ⟨u,i,b⟩ ⟨v,j,c⟩ d
  simp only [pairs] at d
  rcases d with ⟨rfl,rfl,rfl|⟨rfl,k,z⟩⟩
  · exact ⟨trivial,fun _ => ⟨rfl,rfl,.inl rfl⟩,fun _ _ _ => .id _⟩
  refine ⟨trivial,fun _ => ⟨rfl,rfl,.inr ⟨rfl,k⟩⟩,?_⟩
  rintro _ ⟨w,rfl⟩ e
  change w = u at e
  subst w
  exact (cross _ _ _ _ _ _).mpr (.inr z)

end Koto.Telltale
