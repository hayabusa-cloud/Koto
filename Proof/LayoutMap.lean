import Proof.BehavioralRelocation
import Proof.EndpointImage

/-! A functional map of instruction addresses determines every resume row. -/
namespace Koto.LayoutMap

open Branch (Code Instruction Program Represents)
open BehavioralRelocation (edge follow Eligible table)

def translate (f : Nat → Nat) : Instruction → Instruction
  | .ret v => .ret v
  | .action a j => .action a (f j)
  | .receive y n => .receive (f y) (f n)

def checks (old new : Code) (f : Nat → Nat) : Bool :=
  f 0 == 0 && (List.range old.length).all fun i => (old[i]?).map (translate f) == new[f i]?

private theorem atRow (ok : checks old new f = true) (row : old[i]? = some op) :
    new[f i]? = some (translate f op) := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp row
  simp only [checks, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  have h := ok.2 i bound
  simpa [row] using h.symm

private theorem carries (ok : checks old new f = true) (rep : Represents old i p) :
    Represents new (f i) p := by
  induction rep with
  | pure row => exact .pure (atRow ok row)
  | seq row _ ih => exact .seq (atRow ok row) ih
  | receive row _ _ iy ino => exact .receive (atRow ok row) iy ino

private theorem move_edge (ok : checks old new f = true) (h : edge old i a b = some j) :
    edge new (f i) a b = some (f j) := by
  cases row : old[i]? with
  | none => simp [edge,row] at h
  | some op =>
    have dst := atRow ok row
    cases op with
    | ret => simp [edge,row] at h
    | action act k =>
      by_cases eq : act = a <;> simp_all [edge,translate]
    | receive y n =>
      by_cases eq : a = .recv .bool <;> cases b <;> simp_all [edge,translate]

private theorem move_word (ok : checks old new f = true) (word : List (Sequence.Action × Bool))
    (arrives : follow old i word = some j) : follow new (f i) word = some (f j) := by
  induction word generalizing i with
  | nil => simpa [follow] using congrArg (Option.map f) arrives
  | cons ab rest ih =>
    obtain ⟨k,step,tail⟩ := Option.bind_eq_some_iff.mp arrives
    simpa [follow,move_edge ok step] using ih tail

private theorem reachable (rep : Represents old i p) (hit : pc ∈ EndpointImage.addresses old i p) :
    ∃ word rest, follow old i word = some pc ∧ Represents old pc rest := by
  induction rep with
  | pure row =>
    simp only [EndpointImage.addresses,List.mem_singleton] at hit
    cases hit
    exact ⟨[],_,rfl,.pure row⟩
  | @seq i k p a row tail ih =>
    simp only [EndpointImage.addresses,row,List.mem_cons] at hit
    rcases hit with rfl | child
    · exact ⟨[],_,rfl,.seq row tail⟩
    · obtain ⟨w,r,arrival,rep⟩ := ih child
      exact ⟨(a,false)::w,r,by simpa [follow,edge,row] using arrival,rep⟩
  | @receive i y p n q row yes no iy ino =>
    simp only [EndpointImage.addresses,row,List.mem_cons,List.mem_append] at hit
    rcases hit with rfl | left | right
    · exact ⟨[],_,rfl,.receive row yes no⟩
    · obtain ⟨w,r,arrival,rep⟩ := iy left
      exact ⟨(.recv .bool,true)::w,r,by simpa [follow,edge,row] using arrival,rep⟩
    · obtain ⟨w,r,arrival,rep⟩ := ino right
      exact ⟨(.recv .bool,false)::w,r,by simpa [follow,edge,row] using arrival,rep⟩

/-- A covered address has one eligible destination, even if several paths
arrive there or several old addresses share the same destination. -/
theorem eligible (left : Represents old 0 p) (right : Represents new 0 q)
    (ok : checks old new f = true) (hit : pc ∈ EndpointImage.addresses old 0 p) :
    Eligible old new p q pc dst ↔ dst = f pc := by
  have entry : f 0 = 0 := by
    simp only [checks, Bool.and_eq_true, beq_iff_eq] at ok
    exact ok.1
  rw [BehavioralRelocation.eligible_iff left right]
  constructor
  · rintro ⟨w,_,_,l,r,_,_,_⟩
    have h := move_word ok w l
    rw [entry, r] at h
    exact Option.some.inj h
  · rintro rfl
    obtain ⟨w,r,arrival,rep⟩ := reachable left hit
    exact ⟨w,r,r,arrival,by simpa only [entry] using move_word ok w arrival,
      rep,carries ok rep,fun _ => rfl⟩

/-- Rendering the checked map gives exactly the exhaustive ordered table. -/
theorem table_eq (left : Represents old 0 p) (right : Represents new 0 q)
    (ok : checks old new f = true) (covered : EndpointImage.covers old p = true) :
    (List.range old.length).map (fun i => some (f i)) = table old new p q := by
  have length : (table old new p q).length = old.length := by simp [table]
  apply List.ext_getElem?
  intro i
  by_cases h : i < old.length
  · have row := eligible (dst := f i) left right ok (EndpointImage.covers_iff.mp covered i h)
    have bound : i < (table old new p q).length := length ▸ h
    have found := List.getElem?_eq_getElem bound
    cases val : (table old new p q)[i] with
    | none =>
      rw [val] at found
      exact False.elim ((BehavioralRelocation.missing_iff h |>.mp found) (f i) (row.mpr rfl))
    | some dst =>
      rw [val] at found
      have eq := (eligible left right ok (EndpointImage.covers_iff.mp covered i h)).mp
        (BehavioralRelocation.selected found)
      simp [found,h,eq]
  · simp [List.getElem?_eq_none (by omega : (table old new p q).length ≤ i),h]

end Koto.LayoutMap
