import LoomBoundary
import FacetSynthesis
import TelltaleTables
import BraidTable

namespace Koto.Loom

open Chain

/-- Offers are the public transmission and relay opportunities of a
placement. The rows describe local readings, disclosure and answers. -/
structure Circuit (r m n : Nat) where
  rank : Fin m → Nat
  past : Fin m → List (Fin m)
  earlier : ∀ e a, a ∈ past e → rank a < rank e
  sensor : Fin m → Fin n → Fin n
  release : Fin m → Fin n → Fin n
  inbox : Fin r → List (Fin m)
  side : Fin r → Fin n → Fin n
  answer : Fin r → Fin n → Fin n

abbrev Rows (m n b : Nat) := Fin m → Fin n → Fin b

namespace Circuit

variable {r m n b : Nat} (p : Circuit r m n)

def network (b : Nat) : Network (Fin r) (Fin m) (Fin n) (Fin b) where
  stage := p.rank
  past := p.past
  before := p.earlier
  raw e x y := p.sensor e x = p.sensor e y
  hold e x y := p.release e x = p.release e y
  menu _ := List.finRange b
  fixed _ := False
  want i q := q.inputs = p.inbox i ∧ p.side i q.left = p.side i q.right ∧
    p.answer i q.left ≠ p.answer i q.right

def row (c : Rows m n b) : Code (Fin m) (Fin n) (Fin b) := fun a => c a.1 a.2

def same (c : Rows m n b) (l : List (Fin m)) (x y : Fin n) :=
  ∀ e ∈ l, c e x = c e y

def Valid (c : Rows m n b) :=
  (∀ e x y, (p.release e x = p.release e y ∨
    (p.sensor e x = p.sensor e y ∧ same c (p.past e) x y)) → c e x = c e y) ∧
  ∀ i x y, p.side i x = p.side i y → same c (p.inbox i) x y → p.answer i x = p.answer i y

theorem bridge (c : Rows m n b) :
    p.Valid c ↔ (p.network b).Legal (row c) ∧ ∀ i, (p.network b).service (row c) i := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨fun _ _ => List.mem_finRange _,h,fun _ i => False.elim i⟩,?_⟩
    intro i q u
    obtain ⟨eq,m,d⟩ := u
    apply Classical.byContradiction
    intro no
    apply d
    refine k i _ _ m ?_
    intro e a
    exact Classical.byContradiction fun l => no ⟨e,eq.symm ▸ a,l⟩
  rintro ⟨h,k⟩
  refine ⟨h.2.1,?_⟩
  intro i x y m a
  apply Classical.byContradiction
  intro d
  obtain ⟨e,v,z⟩ := k i ⟨p.inbox i,x,y⟩ ⟨rfl,m,d⟩
  exact z (a e v)

theorem realizes : (p.network b).admits (fun _ => True) ↔ ∃ c : Rows m n b, p.Valid c := by
  constructor
  · rintro ⟨c,h,k⟩
    exact ⟨fun e x => c (e,x),(p.bridge _).mpr ⟨h,fun i => k i trivial⟩⟩
  rintro ⟨c,h⟩
  obtain ⟨u,v⟩ := (p.bridge c).mp h
  exact ⟨row c,u,fun i _ => v i⟩

def check (c : Rows m n b) : Bool :=
  let agree := fun (l : List (Fin m)) x y => l.all fun e => c e x == c e y
  ((List.finRange m).all fun e => (List.finRange n).all fun x => (List.finRange n).all fun y =>
    decide ((p.release e x = p.release e y ∨
      (p.sensor e x = p.sensor e y ∧ agree (p.past e) x y = true)) → c e x = c e y)) &&
  ((List.finRange r).all fun i => (List.finRange n).all fun x => (List.finRange n).all fun y =>
    decide (p.side i x = p.side i y → agree (p.inbox i) x y = true → p.answer i x = p.answer i y))

theorem reflect (c : Rows m n b) : p.check c = true ↔ p.Valid c := by
  simp only [check, Valid, same, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, beq_iff_eq]

end Circuit
end Koto.Loom
