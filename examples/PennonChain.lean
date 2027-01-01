import PennonPrice

namespace Koto.Pennon.Tree
open Skiff
variable {m h : Nat}

abbrev Readers (m h : Nat) := Fin (m+1 + m*h)
abbrev Nodes (m h : Nat) := Readers m h ⊕ Fin (h+1)

def name : Nodes m h → Option (Option (Readers m h))
  | .inl j => some (some j)
  | .inr k => if k.val = 0 then some none else none

theorem unique : Owners (@name m h) := by
  intro i j p a b
  cases i <;> cases j <;> simp [name] at a b ⊢ <;> grind

def silent (m h) : List (Nodes m h) := (List.finRange h).map (fun i => .inr i.succ)

theorem cover (x : Nodes m h) (e : name x = none) : x ∈ silent m h := by
  cases x with
  | inl => contradiction
  | inr k =>
    simp [name] at e
    have nz : k.val ≠ 0 := fun z => e (Fin.ext z)
    exact List.mem_map.mpr ⟨⟨k.val-1,by omega⟩,List.mem_finRange _,
      congrArg Sum.inr (Fin.ext (by simp;omega))⟩

/-- Each level spends m slots on readers and one on the next level.
At the end the last slot also goes to a reader. -/
def prior (k : Fin (h+1)) (w : Fin (m+1)) : Nodes m h :=
  if a : w.val = m ∧ k.val < h then .inr ⟨k.val+1,by omega⟩
  else .inl ⟨m*k.val + w.val,by
    have := Nat.mul_le_mul_left m (show k.val ≤ h by omega)
    omega⟩

theorem other (k : Fin (h+1)) (w : Fin (m+1)) : prior k w ≠ .inr k := by
  unfold prior
  split <;> simp [Fin.ext_iff]

def d (m h) : Law (Nodes m h) Unit (Fin (m+1))
  | .inl _, _, _, _, _ => True
  | .inr k, _, w, j, b => j = prior k w → b = true

abbrev net (m h) := expose (d m h) name

theorem ready {k : Fin (h+1)} {u} : (net m h).ready (.inr k) u ↔
    ∃ w : Fin (m+1), u (prior k w) := by
  constructor
  · intro r
    obtain ⟨w,g⟩ := r ()
    exact ⟨w,Classical.byContradiction fun n => Bool.false_ne_true
      ((g _).2 (fun z => n (z.resolve_left (other k w))) rfl)⟩
  rintro ⟨w,g⟩ _
  exact ⟨w,fun j => ⟨fun _ => rfl,fun no e => (no (Or.inr (e.symm ▸ g))).elim⟩⟩

theorem reader {j : Readers m h} {u} : (net m h).ready (.inl j) u :=
  fun _ => ⟨0,fun _ => ⟨trivial,fun _ => trivial⟩⟩

theorem present {u} (t : (net m h).Reach u) {k} (x : u (.inr k)) :
    ∃ j, u (.inl j) := by
  induction t generalizing k with
  | stop => contradiction
  | @more s i _ g ih =>
    have visible : ∃ j, s (.inl j) := by
      rcases x with rfl|z
      · obtain ⟨w,r⟩ := ready.mp g
        unfold prior at r
        split at r
        · exact ih r
        exact ⟨_,r⟩
      exact ih z
    obtain ⟨j,b⟩ := visible
    exact ⟨j,Or.inr b⟩

theorem source (j : Readers m h) (k : Fin (h+1)) (l : m*k.val ≤ j.val) :
    ∃ w : Fin (m+1), prior k w = .inl j ∨
      ∃ z : Fin (h+1), k.val < z.val ∧ m*z.val ≤ j.val ∧ prior k w = .inr z := by
  by_cases b : m*k.val + m ≤ j.val ∧ k.val < h
  · exact ⟨⟨m,by omega⟩,Or.inr ⟨⟨k.val+1,by omega⟩,Nat.lt_succ_self _,
      by simp [Nat.mul_succ,b.1],by simp [prior,b.2]⟩⟩
  have t : j.val ≤ m*k.val + m := by
    by_cases e : k.val < h
    · omega
    rw [show k.val = h by omega];omega
  refine ⟨⟨j.val - m*k.val,by omega⟩,Or.inl ?_⟩
  unfold prior; split
  · rename_i bad; change j.val - m*k.val = m ∧ k.val < h at bad; omega
  exact congrArg Sum.inl (Fin.ext (by simp;omega))

theorem climb (j : Readers m h) (k : Fin (h+1)) (l : m*k.val ≤ j.val)
    {u : Mark (Nodes m h)} (start : u (.inl j)) :
    ∃ v, (net m h).Run u v ∧ v (.inr k) ∧
      ∀ x, v x → u x ∨ ∃ y, x = .inr y := by
  obtain ⟨w,s|⟨z,t,p,s⟩⟩ := source j k l
  · have g : (net m h).ready (.inr k) u := ready.mpr ⟨w,s.symm ▸ start⟩
    exact ⟨_,.more (.stop _) g,Or.inl rfl,fun x a =>
      a.elim (fun e => Or.inr ⟨k,e⟩) Or.inl⟩
  obtain ⟨v,q,r,e⟩ := climb j z p start
  exact ⟨_,q.more (ready.mpr ⟨w,s.symm ▸ r⟩),Or.inl rfl,fun x a =>
    a.elim (fun d => Or.inr ⟨k,d⟩) (e x)⟩
termination_by h-k.val
decreasing_by omega

end Koto.Pennon.Tree
