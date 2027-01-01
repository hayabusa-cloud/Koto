import PennonTest

namespace Koto.Pennon
open Skiff
variable {P K W E : Type}

/-- A local key may stand for many worlds. The law quantifies over
all these worlds before the issuer can select its one word. -/
abbrev Law (P K W : Type) := P → K → W → P → Bool → Prop
def Good (d : Law P K W) (i : P) (u : Mark P) (k : K) (w : W) :=
  ∀ j, d i k w j true ∧ (¬u j → d i k w j false)

variable {d : Law P K W} {u v : Mark P} {i : P} {k : K} {w : W}

theorem Good.grow (g : Good d i u k w) (l : Sub u v) : Good d i v k w :=
  fun j => ⟨(g j).1,fun t => (g j).2 (fun q => t (l j q))⟩

def direct (d : Law P K W) : Plant P P where
  name := some
  ready i u := ∀ k, ∃ w, Good d i (add i u) k w
  mono := by
    intro i u v h g k
    obtain ⟨w,b⟩ := g k
    exact ⟨w,b.grow fun j z => Or.imp id (h j) z⟩

theorem plain : (direct d).Public u ↔ (direct d).Reach u := by
  constructor
  · rintro ⟨v,h,rfl⟩
    rwa [identity (p := direct d) rfl]
  exact fun h => ⟨_,h,identity (p := direct d) rfl _⟩

theorem entered (h : (direct d).Reach v) (e : v i) (k : K) : ∃ w, Good d i v k w := by
  induction h with
  | stop => contradiction
  | @more v j _ g ih =>
    rcases e with rfl|e
    · exact g k
    obtain ⟨w,z⟩ := ih e
    exact ⟨w,z.grow fun _ y => Or.inr y⟩

abbrev Family (P : Type) := Mark P → Prop
def Block (f : Family P) (i : P) (u : Mark P) := f u ∧ ¬u i ∧ ¬f (add i u)

/-- At most one veto per word. A useless word has no witness. No
self-reference, and all vetoes are outside the tested prefix. -/
def Hit (f : Family P) (i : P) (u : Mark P) (r : W → Option P) :=
  ∀ v, f v → v i → ∃ w j, r w = some j ∧ ¬add i u j ∧ v j

def Width (f : Family P) (W : Type) :=
  ∀ i u, Block f i u → ∃ r : W → Option P, Hit f i u r

theorem lower (d : Law P K W) : Width (direct d).Public W := by
  classical
  intro i u h
  obtain ⟨r,_,bad⟩ := h
  have no : ¬∀ k, ∃ w, Good d i (add i u) k w :=
    fun g => bad (plain.mpr (.more (plain.mp r) g))
  obtain ⟨k,t⟩ := Classical.not_forall.mp no
  have one (w : W) : ∃ x : Option P,
      ∀ v, Good d i v k w → ∃ j, x = some j ∧ ¬add i u j ∧ v j := by
    by_cases usable : ∀ j, d i k w j true
    · have miss : ¬∀ j, ¬add i u j → d i k w j false :=
        fun a => t ⟨w,fun j => ⟨usable j,a j⟩⟩
      obtain ⟨j,b⟩ := Classical.not_forall.mp miss
      exact ⟨some j,fun v g => ⟨j,rfl,fun z => b (fun e => (e z).elim),
        Classical.byContradiction fun e => b (fun _ => (g j).2 e)⟩⟩
    exact ⟨none,fun _ g => (usable fun j => (g j).1).elim⟩
  refine ⟨fun w => (one w).choose,?_⟩
  intro v q y
  obtain ⟨w,g⟩ := entered (plain.mp q) y k
  exact ⟨w,(one w).choose_spec v g⟩

/-- One key for each potential obstruction. At that key each word
either has one legacy reader to wait for, or is permanently unusable. -/
noncomputable def synthesis {f : Family P} (h : Width f W) : Law P (Mark P) W :=
  fun i u w j phase => ∀ d : Block f i u,
    ∃ x, (h i u d).choose w = some x ∧ ¬add i u x ∧ (phase = true ∨ x ≠ j)

variable {a : Plant E P}

theorem join_add {s t} (r : a.Public s) (q : a.Public t) (m : t i)
    (l : Sub t (add i s)) : a.Public (add i s) := by
  have e : SumOf s t = add i s := by
    funext j; apply propext
    exact ⟨fun x => x.elim Or.inr (l j),
      fun x => x.elim (fun e => Or.inr (e.symm ▸ m)) Or.inl⟩
  exact e ▸ r.join q

theorem compile [Nonempty W] (h : Width a.Public W) :
    (direct (synthesis h)).Public = a.Public := by
  classical
  funext s; apply propext
  constructor
  · intro r
    apply r.induct a.beginAt
    intro u i _ f q g
    apply Classical.byContradiction
    intro d
    have t : Block a.Public i u := ⟨g,f,d⟩
    obtain ⟨w,b⟩ := entered (plain.mp q) (Or.inl rfl) u
    obtain ⟨j,e,no,_⟩ := (b i).1 t
    obtain ⟨x,z,_,o⟩ := (b j).2 no t
    have k := Option.some.inj (z.symm.trans e)
    exact (o.resolve_left (by decide)) k
  intro r
  apply r.induct (Plant.beginAt _)
  intro u i _ _ q g
  apply plain.mpr
  refine .more (plain.mp g) ?_
  intro k
  by_cases d : Block a.Public i k
  · obtain ⟨w,j,m,away,v⟩ := (h i k d).choose_spec _ q (Or.inl rfl)
    exact ⟨w,fun l => ⟨fun _ => ⟨j,m,away,Or.inl rfl⟩,fun n _ =>
      ⟨j,m,away,Or.inr fun e => n (e ▸ v)⟩⟩⟩
  exact ⟨Classical.choice (inferInstance : Nonempty W),fun _ => ⟨fun z => (d z).elim,fun _ z => (d z).elim⟩⟩

theorem eliminate [Nonempty W] :
    (∃ d : Law P (Mark P) W, (direct d).Public = a.Public) ↔ Width a.Public W := by
  constructor
  · rintro ⟨d,h⟩; rw [← h]; exact lower d
  exact fun h => ⟨_,compile h⟩

end Koto.Pennon
