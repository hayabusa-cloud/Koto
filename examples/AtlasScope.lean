import AtlasLive

/-! A local program may mention any finite stack of retained observations.
At the protocol boundary, combine the stack with the actual arriving word.
Only the local result and the permitted views take part in this derivation. -/
namespace Koto.Atlas

inductive Scope (H : Type) : Type 1 where
  | done
  | see {V : Type} (v : H → V) (rest : Scope H)

namespace Scope
variable {H A : Type}

def Info : Scope H → Type
  | .done => Unit
  | .see (V := V) _ t => V × t.Info

def look : (s : Scope H) → H → s.Info
  | .done, _ => ()
  | .see v s, h => (v h, s.look h)

def frames : Scope H → List (Demand H)
  | .done => []
  | .see v t => Demand.view v :: t.frames

def check (s : Scope H) (answer : H → A) := Demand.push s.frames (.view answer)

/-- A local pair of histories distinguishes a requirement exactly when
every visible frame agrees but the required answer differs. -/
theorem check_iff (s : Scope H) (answer : H → A) (B : Block H) :
    (s.check answer).holds B ↔
    ∀ h k, B h → B k → s.look h = s.look k → answer h = answer k := by
  induction s generalizing B with
  | done =>
    exact ⟨fun p h k u v _ => p h k u v,fun p h k u v => p h k u v rfl⟩
  | see v t ih =>
    change ((Demand.view v).residual (t.check answer)).holds B ↔ _
    have empty := (ih (fun _ => False)).mpr (fun _ _ h => h.elim)
    rw [Demand.observe _ _ _ empty]
    constructor
    · intro p h k u w eq
      obtain ⟨l,r⟩ := Prod.mk.inj eq
      exact (ih _).mp (p (v k)) h k ⟨u,l⟩ ⟨w,rfl⟩ r
    · intro p i
      apply (ih _).mpr
      exact fun h k u w eq => p h k u.1 w.1 (Prod.ext (u.2.trans w.2.symm) eq)

end Scope

structure Rule (X A : Type) extends Local X A where
  scope : Scope State

namespace Rule
variable {I X A W : Type} (p : I → Rule X A)

abbrev Port := (i : I) × (p i).scope.Info

def project (j : Port p) : Local X A :=
  { (p j.1).toLocal with
    allowed := fun h => (p j.1).allowed h ∧ (p j.1).scope.look h = j.2 }

def accepts (B : Block X) :=
  ∀ i, ((p i).scope.check (p i).reply).holds (fun h => (p i).allowed h ∧ B ((p i).key h))

/-- Local editing interface. Each author knows only its own hidden state.
The sole shared input is a block of possible issuer keys. -/
theorem cut [Nonempty A] (B : Block X) :
    (later (collect (project p))).infer.holds B ↔ accepts p B := by
  rw [boundary]
  constructor
  · intro ok i
    apply (Scope.check_iff _ _ _).mpr
    intro h k u v same
    exact Classical.byContradiction fun ne => ok _ _ u.2 v.2
      ⟨⟨i,(p i).scope.look k⟩,_,_,⟨h,⟨u.1,same⟩,rfl,rfl⟩,
        ⟨k,⟨v.1,rfl⟩,rfl,rfl⟩,ne⟩
  · rintro ok x y u v ⟨⟨i,o⟩,a,b,⟨h,⟨s,t⟩,rfl,rfl⟩,⟨k,⟨f,g⟩,rfl,rfl⟩,ne⟩
    exact ne ((Scope.check_iff _ _ _).mp (ok i) h k ⟨s,u⟩ ⟨f,v⟩ (t.trans g.symm))

/-- A single shared publication implements every stack with just the granted
observations. Old and new traffic may be indistinguishable at the receiver. -/
theorem derive [Nonempty A] (past : Bundle W X) :
    Install (later (collect (project p))) id past ↔
    ∃ e : X → W, ∀ w, accepts p (fun x => past w x ∨ e x = w) := by
  rw [install_iff]
  exact exists_congr fun _ => forall_congr' fun w => cut p _

/-- Running a projected protocol uses only the index, local readings and word. -/
theorem endpoint (e : X → W) (d : Port p → W → A) :
    Implements (collect (project p)) e d ↔
    ∀ i h, (p i).allowed h →
      d ⟨i,(p i).scope.look h⟩ (e ((p i).key h)) = (p i).reply h := by
  rw [local_iff]
  constructor
  · exact fun ok i h a => ok ⟨i,(p i).scope.look h⟩ h ⟨a,rfl⟩
  · rintro ok ⟨i,o⟩
    change ∀ h : (p i).State, (p i).allowed h ∧ (p i).scope.look h = o →
      d ⟨i,o⟩ (e ((p i).key h)) = (p i).reply h
    rintro h ⟨a,rfl⟩
    exact ok i h a

end Rule
end Koto.Atlas
