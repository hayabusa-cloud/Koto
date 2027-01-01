import PennonResult

namespace Koto.Pennon
open Skiff
variable {E P K W : Type} {a : Plant E P} {f : Family P}

abbrev Negative (f : Family P) (i : P) := {u // Block f i u}
abbrev Positive (f : Family P) (i : P) := {v // f v ∧ v i}

/-- A two-message monotone search on reachable cuts. The questioner
sees only the negative input. The responder sees the positive input
and the key. All positive inputs giving the same reply must share
a usable output coordinate. Unused answers need no decoder. -/
def Search (f : Family P) (K W : Type) :=
  ∃ (ask : ∀ i, Negative f i → K) (answer : ∀ i, K → Positive f i → W),
    ∀ i (u : Negative f i) (v : Positive f i), ∃ j, ¬add i u.val j ∧
      ∀ y : Positive f i, answer i (ask i u) y = answer i (ask i u) v → y.val j

theorem extract (d : Law P K W) : Search (direct d).Public K W := by
  classical
  have fail (i) (u : Negative (direct d).Public i) :
      ∃ k, ¬∃ w, Good d i (add i u.val) k w :=
    Classical.not_forall.mp fun q =>
      u.property.2.2 (plain.mpr (.more (plain.mp u.property.1) q))
  have pass (i) (k) (v : Positive (direct d).Public i) :=
    entered (d := d) (plain.mp v.property.1) v.property.2 k
  refine ⟨fun i u => (fail i u).choose, fun i k v => (pass i k v).choose,?_⟩
  intro i u v
  let k := (fail i u).choose
  let w := (pass i k v).choose
  have bad : ¬Good d i (add i u.val) k w :=
    fun h => (fail i u).choose_spec ⟨_,h⟩
  obtain ⟨j,no⟩ := Classical.not_forall.mp bad
  have old : ¬(¬add i u.val j → d i k w j false) :=
    fun o => no ⟨((pass i k v).choose_spec j).1,o⟩
  refine ⟨j,fun z => old (fun t => (t z).elim),?_⟩
  intro y eq
  change (pass i k y).choose = w at eq
  have g : Good d i y.val k w := by rw [← eq]; exact (pass i k y).choose_spec
  exact Classical.byContradiction fun n => old (fun _ => (g j).2 n)

/-- A used answer waits exactly for the common coordinates of its
positive inputs. An unused answer cannot be issued. -/
def fromAnswers (reply : ∀ i, K → Positive f i → W) : Law P K W :=
  fun i k w j phase =>
    (∃ v, reply i k v = w) ∧ (phase = true ∨ ∃ y, reply i k y = w ∧ ¬y.val j)

theorem represent (s : Search a.Public K W) :
    ∃ d : Law P K W, (direct d).Public = a.Public := by
  classical
  obtain ⟨ask,reply,find⟩ := s
  let d := fromAnswers reply
  refine ⟨d,?_⟩
  funext t
  apply propext
  constructor
  · intro r
    apply r.induct a.beginAt
    intro u i _ fresh moved before
    apply Classical.byContradiction
    intro bad
    let x : Negative a.Public i := ⟨u,before,fresh,bad⟩
    obtain ⟨w,h⟩ := entered (d := d) (plain.mp moved) (Or.inl rfl) (ask i x)
    obtain ⟨v,e⟩ := (h i).1.1
    obtain ⟨j,away,hit⟩ := find i x v
    obtain ⟨y,q,n⟩ := ((h j).2 away).2.resolve_left (by decide)
    exact n (hit y (q.trans e.symm))
  intro r
  apply r.induct (Plant.beginAt _)
  intro u i _ _ next prev
  apply plain.mpr
  refine .more (plain.mp prev) ?_
  intro k
  let v : Positive a.Public i := ⟨_,next,Or.inl rfl⟩
  exact ⟨reply i k v, fun _ =>
    ⟨⟨⟨v,rfl⟩,Or.inl rfl⟩,fun n => ⟨⟨v,rfl⟩,Or.inr ⟨v,rfl,n⟩⟩⟩⟩

theorem fixed :
    (∃ d : Law P K W, Same (direct d) a) ↔ Search a.Public K W := by
  constructor
  · rintro ⟨d,h⟩
    rw [← same.mp h]
    exact extract d
  intro h
  obtain ⟨d,e⟩ := represent h
  exact ⟨d,same.mpr e⟩

end Koto.Pennon
