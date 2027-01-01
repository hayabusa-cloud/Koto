import PennonLink

namespace Koto.Pennon
open Skiff
variable {E F H P : Type} {a : Plant E P} {b : Plant F P} {c : Plant H P}

def Can (a : Plant E P) (c : Plant H P) (p : P) := ∃ s, Joint a c s ∧ s p

theorem substitute (h : a.Refines b) {s} (g : Joint a c s) : Joint b c s := by
  apply joint.mpr
  have r := joint.mp g
  clear g
  induction r with
  | start => exact .start
  | next _ d ih => exact .next ih ⟨h _ d.1,d.2⟩

def fence (u : Mark P) : Plant P P where
  name := some
  ready i _ := u i
  mono _ := id

theorem identity {p : Plant P P} (h : p.name = some) (u) : p.view u = u := by
  funext i; simp [Plant.view,h]

theorem test {s : Mark P} {i} : Can a (fence s) i ↔ a.Probe s i := by
  constructor
  · rintro ⟨_,⟨x,y,l,rfl⟩,m⟩
    obtain ⟨r,t,e,_⟩ := l.sound
    refine ⟨_,⟨_,r,rfl⟩,?_,m⟩
    rw [e,identity (p := fence s) rfl]
    clear l e
    induction t with
    | stop => exact fun _ d => d.elim
    | more _ d ih =>
      intro j g
      rcases g with rfl|z
      · exact d
      exact ih j z
  rintro ⟨u,r,le,z⟩
  refine ⟨u,?_,z⟩
  clear z
  have aux : Sub u s → Joint a (fence s) u ∧ (fence s).Reach u := by
    apply r.induct
    · exact fun _ => ⟨⟨_,_,.start,a.start⟩,.stop _⟩
    intro v j _ _ step ih d
    obtain ⟨p,t⟩ := ih (fun k h => d k (Or.inr h))
    have k : (fence s).Reach (add j v) := .more t (d j (Or.inl rfl))
    exact ⟨joint.mpr (.next (joint.mp p) ⟨step,_,k,identity (p := fence s) rfl _⟩),k⟩
  exact (aux le).1

/-- All private clients reduce to an inert whitelist. The test observes
only eventual success of one specified port in some finite execution. -/
theorem full :
    (∀ (X : Type) (c : Plant X P) i, Can a c i → Can b c i) ↔ a.Refines b := by
  constructor
  · exact fun h => Plant.basis.mp fun s i t => test.mp (h P (fence s) i (test.mpr t))
  exact fun h _ _ _ ⟨s,g,r⟩ => ⟨s,substitute h g,r⟩

theorem collapse :
    (∀ (X : Type) (c : Plant X P) i, Can a c i → Can b c i) ↔
    ∀ c, a.May c → b.May c := full.trans Plant.clients

end Koto.Pennon
