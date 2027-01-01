import WeirCut

/-! Even at a single fixed receiver, with no side information and one
common permutation schedule, achievable handoff alphabets realize
ordinary graph coloring for arbitrary edge lists. -/
namespace Koto.WeirGraph
open WeirWindow WeirRepair WeirCut WeirReport RippleClock RippleWidth

variable {V : Type} [DecidableEq V] {m : Nat} (edge : Fin m → V × V)

def incident (v : V) (i : Fin m) := v = (edge i).1 ∨ v = (edge i).2

def mark (v : V) (i : Fin m) : Pin :=
  (2*i.val,2*i.val + if v = (edge i).1 then 0 else 1)

def pins (v : V) : List Pin :=
  ((List.finRange m).filter (fun i => decide (v = (edge i).1 ∨ v = (edge i).2))).map (mark edge v)

theorem member (v : V) (x : Pin) :
    x ∈ pins edge v ↔ ∃ i, incident edge v i ∧ mark edge v i = x := by
  simp [pins,incident]

abbrev low (m : Nat) := left (route (2*m)) none

theorem locked (v : V) (x : Pin) (h : x ∈ pins edge v) :
    Locks (low m) 0 (2*m) (2*m) x := by
  obtain ⟨i,_,rfl⟩ := (member edge v x).mp h
  refine ⟨⟨Nat.zero_le _,?_⟩,?_,?_⟩
  · simp only [mark]; omega
  · exact Nat.le_of_eq (noRead _ _ (by simp only [mark];omega))
  simp only [mark]
  split <;> omega

theorem overlap (v w : V) (i j : Fin m)
    (hv : incident edge v i) (hw : incident edge w j)
    (bad : ¬ Twin (mark edge v i) (mark edge w j)) :
    (edge i = (v,w) ∨ edge i = (w,v)) := by
  by_cases e : i = j
  · subst j
    unfold Twin mark at bad
    simp only [Nat.add_left_cancel_iff,true_iff] at bad
    unfold incident at hv hw
    split at bad <;> split at bad <;> simp_all [Prod.ext_iff]
  have ne : i.val ≠ j.val := fun eq => e (Fin.ext eq)
  apply False.elim
  apply bad
  simp only [Twin,mark]
  split <;> split <;> omega

theorem color (tag : V → Nat) (proper : ∀ i, tag (edge i).1 ≠ tag (edge i).2) :
    ∀ v w, Conflict id (fun _ => ()) (pins edge) v w → tag v ≠ tag w := by
  rintro v w ⟨x,y,a,b,rfl,rfl,_,u,h,bad⟩
  obtain ⟨i,s,rfl⟩ := (member edge _ _).mp u
  obtain ⟨j,t,rfl⟩ := (member edge _ _).mp h
  have ne := proper i
  rcases overlap edge _ _ _ _ s t bad with eq|eq <;> rw [eq] at ne
  · exact ne
  exact Ne.symm ne

theorem force (simple : ∀ i, (edge i).1 ≠ (edge i).2) (i : Fin m) :
    Conflict id (fun _ => ()) (pins edge) (edge i).1 (edge i).2 := by
  refine ⟨_,_,_,_,rfl,rfl,rfl,(member _ _ _).mpr ⟨i,.inl rfl,rfl⟩,
    (member _ _ _).mpr ⟨i,.inr rfl,rfl⟩,?_⟩
  simp [Twin,mark,Ne.symm (simple i)]


def wanted (v : V) (r : Nat) := ∃ u, (r,u) ∈ pins edge v

theorem feasibleOld (v : V) :
    ∃ old, Works (low m) 0 (2*m) (2*m) (pins edge v) old ∧
      ∀ r, pending (route (2*m)) none (seen (2*m) (wanted edge v)) r ↔
        (r,old r) ∈ pins edge v := by
  have ok : Agree (pins edge v) := by
    intro x hx y hy
    obtain ⟨i,u,rfl⟩ := (member edge _ _).mp hx
    obtain ⟨j,w,rfl⟩ := (member edge _ _).mp hy
    by_cases e : i = j
    · subst j; simp [Twin]
    have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
    simp only [Twin,mark]
    split <;> split <;> omega
  have cap := RippleLine.saturated (low m) (2*m) (noRead _)
  have run := (construct _ _ _ _ _ (locked edge v) (Nat.le_of_eq cap) ok).1
  refine ⟨_,run,?_⟩
  intro r
  rw [active]
  constructor
  · rintro ⟨_,u,b⟩
    have fixed := run.2.2 _ b
    change rebuild _ _ _ _ r = u at fixed
    rwa [fixed]
  intro h
  exact ⟨(locked edge v _ h).1.2,_,h⟩

theorem universal [Nonempty V] (simple : ∀ i, (edge i).1 ≠ (edge i).2) (limit : Nat) :
    (∃ tag bind, (∀ v, tag v < limit) ∧
      Implements id (fun _ => ()) (pins edge) (low m) 0 (2*m) (2*m) tag bind) ↔
    ∃ paint : V → Nat, (∀ v, paint v < limit) ∧ ∀ i, paint (edge i).1 ≠ paint (edge i).2 := by
  rw [spectrum id (fun _ => ()) (pins edge) (low m) 0 (2*m) (2*m)
    (fun i => bounded (route (2*m)) none i _) (locked edge) limit]
  constructor
  · rintro ⟨_,tag,small,h⟩
    exact ⟨tag,small,fun i => h _ _ (force edge simple i)⟩
  rintro ⟨paint,small,proper⟩
  exact ⟨Nat.le_of_eq (RippleLine.saturated _ _ (noRead _)),paint,small,color edge paint proper⟩

end Koto.WeirGraph
