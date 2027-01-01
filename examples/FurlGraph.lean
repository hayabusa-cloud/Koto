import FurlHead

/-! Separate a conflict before the read from a conflict after it.
The same receiver view may occur at different positions and in different
installations. Relating all such occurrences is essential. -/
namespace Koto.FurlGraph
open FurlFlow FurlHead

structure Contract (H R S O : Type) where
  flow : H → Flow
  waitAt : H → Nat → R
  sendAt : H → Nat → S
  result : H → Nat → O

variable {H R S O P B : Type} (g : Contract H R S O) (lane : S → P) (word : S → B)

def ports (h : H) (i : Nat) := lane (g.sendAt h i)
def watch (r : R) (p : P) :=
  ∃ h i, g.waitAt h i = r ∧ ports g lane h i = p

def Run (listen : R → P → Prop) (read : R → P → B → Option O) :=
  (∀ h, Safe (g.flow h) (ports g lane h) (fun i => listen (g.waitAt h i))) ∧
  ∀ h i, read (g.waitAt h i) (ports g lane h i) (word (g.sendAt h i)) = some (g.result h i)

def Hazard :=
  ∀ h i j t k, i < j → g.waitAt h i = g.waitAt t k →
    ports g lane h j = ports g lane t k →
    (g.flow h).paid i j ∨ ((g.flow h).issued i j ∧ ports g lane h i = ports g lane h j)

def Data :=
  ∀ h i t k, g.waitAt h i = g.waitAt t k → ports g lane h i = ports g lane t k →
    word (g.sendAt h i) = word (g.sendAt t k) → g.result h i = g.result t k

theorem minimum {listen read} (ok : Run g lane word listen read) {r p}
    (m : watch g lane r p) : listen r p := by
  obtain ⟨h,i,rfl,rfl⟩ := m
  exact (ok.1 h).1 i

theorem tests {listen read} (ok : Run g lane word listen read) :
    Hazard g lane ∧ Data g lane word := by
  constructor
  · intro h i j t k lt e a
    exact (ok.1 h).2 i j lt (minimum _ _ _ ok ⟨t,k,e.symm,a.symm⟩)
  intro h i t k e a b
  have d := ok.2 h i
  rw [e,a,b,ok.2] at d
  exact Option.some.inj d.symm

theorem compile (safe : Hazard g lane) (ok : Data g lane word) :
    ∃ read, Run g lane word (watch g lane) read := by
  classical
  let Cand (r : R) (p : P) (b : B) (o : O) := ∃ h i,
    g.waitAt h i = r ∧ ports g lane h i = p ∧ word (g.sendAt h i) = b ∧ g.result h i = o
  let read := fun r p b => if a : ∃ o, Cand r p b o then some a.choose else none
  refine ⟨read,fun h => ⟨fun i => ⟨h,i,rfl,rfl⟩,?_⟩,?_⟩
  · rintro i j lt ⟨t,k,e,a⟩
    exact safe h i j t k lt e.symm a.symm
  intro h i
  have ex : ∃ o, Cand (g.waitAt h i) (ports g lane h i) (word (g.sendAt h i)) o :=
    ⟨_,h,i,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,k,e,a,b,z⟩ := ex.choose_spec
  simp only [read,dite_eq_left ex]
  exact congrArg some (z.symm.trans (ok t k h i e a b))

theorem exact : (∃ listen read, Run g lane word listen read) ↔ Hazard g lane ∧ Data g lane word :=
  ⟨fun ⟨_,_,h⟩ => tests _ _ _ h,fun h => ⟨_,compile g lane word h.1 h.2⟩⟩

end Koto.FurlGraph
