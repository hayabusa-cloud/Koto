import PilotSharp

/-! A route is an observable symbol. At a forced handoff to any of r
named destinations, m private letters per destination provide exactly
r*m usable alternatives, including for infinite source populations. -/
namespace Koto.Pilot
open Mosaic
variable {S H : Type} {n k : Nat}

def evacuate (home : Fin k) (m : Nat) : Goal k
  | [] => True
  | a::_ => a.dst ≠ home ∧ a.width ≤ m

variable {r m : Nat} {b : Block S n} {f : Move S n} {P : S → Prop}

theorem splitRank (i : Nat) (h : i < r*m) (pos : 0 < r) :
    i % r < r ∧ i / r < m := by
  exact ⟨Nat.mod_lt _ pos,(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])⟩

theorem joinRank {d i : Nat} (h : d < r) (a : i < m) : d + r*i < r*m := by
  have le := Nat.mul_le_mul_left r (show i + 1 ≤ m from a)
  rw [Nat.mul_succ] at le
  omega

theorem uniqueRank {d e i j : Nat} (h : d < r) (a : e < r)
    (z : d + r*i = e + r*j) : d = e ∧ i = j := by
  have same : i = j := by
    rcases Nat.lt_trichotomy i j with l|l|l
    · have w := joinRank h l
      omega
    · exact l
    have w := joinRank a l
    omega
  subst j
  exact ⟨Nat.add_right_cancel z,rfl⟩

def splitDest (r i : Nat) (pos : 0 < r) : Fin (r+1) :=
  ⟨i % r,Nat.lt_succ_of_lt (Nat.mod_lt i pos)⟩

theorem channels [NeZero n] (pos : 0 < r) :
    Can (f::b) P (Fin.last r) (evacuate (Fin.last r) m) ↔ Encodes (f::b) P (r*m) := by
  constructor
  · intro h
    cases h with
    | node o _ ok more =>
      have fit (q) (u : P q) : (o.dest q).val < r ∧ o.send q < m := by
        let a := f q 0
        have l := now (more (o.dest q) a.1 ⟨a.2,q,u,rfl,0,rfl⟩)
        change o.dest q ≠ Fin.last r ∧ width (Fin.last r) (o.dest q) (o.size (o.dest q)) ≤ m at l
        have ne : (o.dest q).val ≠ r := fun e => l.1 (Fin.ext e)
        refine ⟨by omega,Nat.lt_of_lt_of_le (ok.1 q u (Ne.symm l.1)) ?_⟩
        simpa [width,Ne.symm l.1] using l.2
      refine ⟨fun q => (o.dest q).val + r*o.send q,
        fun q a => joinRank (fit q a).1 (fit q a).2,?_⟩
      intro q a y c eq
      obtain ⟨d,e⟩ := uniqueRank (fit q a).1 (fit y c).1 eq
      exact ok.2 q a y c (fun h => Nat.ne_of_lt (fit q a).1 (congrArg Fin.val h.symm))
        (Fin.ext d) e
  rintro ⟨enc,fit,ok⟩
  let pick := fun q => splitDest r (enc q) pos
  refine .node ⟨pick,fun _ => m,fun q => enc q / r⟩ trivial ⟨?_,?_⟩ ?_
  · exact fun q a _ => (splitRank _ (fit q a) pos).2
  · intro q a y c _ eq same
    have modEq : enc q % r = enc y % r := congrArg Fin.val eq
    apply ok q a y c
    change enc q / r = enc y / r at same
    have e := Nat.mod_add_div (enc q) r
    rw [modEq,same,Nat.mod_add_div] at e
    exact e.symm
  rintro d v ⟨_,q,_,e,_⟩
  change pick q = d at e
  subst d
  have ne : pick q ≠ Fin.last r := fun e =>
    Nat.ne_of_lt (Nat.mod_lt (enc q) pos) (congrArg Fin.val e)
  apply (idle b (following f P pick (pick q) v) (pick q)).weaken
  exact fun _ _ => ⟨ne,by simp [mark,width,Ne.symm ne]⟩

end Koto.Pilot
