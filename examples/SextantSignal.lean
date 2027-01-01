import SextantOrder

namespace Koto.Sextant
open Sounding

variable {Q R : Type} {n : Nat}

/-- One observable behavior, with an upper bound on the number of
remaining questions. Many programs can implement the same behavior. -/
def Behavior (Q R : Type) (n : Nat) :=
  {f : Response Q R → Bool // ∃ p, Fits n p ∧ value p = f}

def constant (b : Bool) : Behavior Q R n :=
  ⟨fun _ => b,.give b,by cases n <;> trivial,rfl⟩

noncomputable def code (a : Behavior Q R n) : Code Q R := Classical.choose a.property

theorem fitsCode (a : Behavior Q R n) : Fits n (code a) :=
  (Classical.choose_spec a.property).1

theorem realizes (a : Behavior Q R n) : value (code a) = a.val :=
  (Classical.choose_spec a.property).2

abbrev Signal (Q R : Type) (n : Nat) := R → Behavior Q R n

def Active (a : Signal Q R n) :=
  ∃ r s t u, (a r).val t ≠ (a s).val u

noncomputable def issue (q : Q) (a : Signal Q R n) : Code Q R :=
  .ask q (fun r => code (a r))

theorem atRoot (q : Q) (a : Signal Q R n) (t : Response Q R) :
    value (issue q a) t = (a (t [] q)).val (rest t q) := by
  rw [issue,value,realizes]

variable {p q : Q} {a b : Signal Q R n}

/-- A uniform first reply and continuation let us compare the
requested continuation even when the two initial questions differ. -/
theorem diagonal (h : Same (issue p a) (issue q b)) : a = b := by
  funext r
  apply Subtype.ext
  funext t
  specialize h (graft (fun _ => r) (fun _ => t))
  rw [atRoot,atRoot] at h
  exact h

theorem forced (h : Same (issue p a) (issue q b)) (v : Active a) : p = q := by
  classical
  have eq := diagonal h
  subst b
  obtain ⟨r,s,t,u,ne⟩ := v
  apply Classical.byContradiction
  intro d
  let f := fun x => if x = p then r else s
  let k := fun x => if x = p then t else u
  specialize h (graft f k)
  rw [atRoot,atRoot] at h
  change (a (f p)).val (k p) = (a (f q)).val (k q) at h
  simp [f,k,Ne.symm d] at h
  exact ne h

/-- Complete invariant of an issued operation. Even identical
nonconstant continuations can force the first question, since choosing
that question changes which private state will answer next. -/
theorem sameIssue :
    Same (issue p a) (issue q b) ↔ a = b ∧ (Active a → p = q) := by
  refine ⟨fun h => ⟨diagonal h,forced h⟩,?_⟩
  rintro ⟨rfl,e⟩ t
  rw [atRoot,atRoot]
  by_cases v : Active a
  · rw [e v]
  exact Classical.byContradiction fun bad => v ⟨_,_,_,_,bad⟩

noncomputable def extendSignal (q : Q) (a : Signal Q R n) : Behavior Q R (n+1) :=
  ⟨value (issue q a),issue q a,fun r => fitsCode (a r),rfl⟩

theorem idle [Nonempty R] (s : Signal Q R n) :
    ¬ Active s ↔ ∃ b, s = fun _ => constant b := by
  constructor
  · intro h
    obtain ⟨r⟩ := ‹Nonempty R›
    refine ⟨(s r).val (fun _ _ => r),?_⟩
    funext x
    apply Subtype.ext
    funext t
    exact Classical.byContradiction fun k => h ⟨x,r,t,fun _ _ => r,k⟩
  rintro ⟨b,rfl⟩ ⟨_,_,_,_,k⟩
  exact k rfl

end Koto.Sextant
