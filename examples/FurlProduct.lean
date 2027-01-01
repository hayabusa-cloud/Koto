import FurlSpace

/-! Capacity constraints from arbitrarily many streams sharing host
events. From a live cut, one complete schedule guarantees completion
for every maximal prefix aiming at the same finite target. -/
namespace Koto.FurlProduct
open RippleCut FurlSpace

variable {E P I : Type} {d : Edge E} (net : I → Pipe d P)

def allows (s : Seen E) (a : E) :=
  Ready d s a ∧ ∀ r j, a = (net r).face.emit j → ¬ Full (net r) s j

def link (a b : E) := d a b ∨ ∃ r i j,
  a = (net r).face.take i ∧ b = (net r).face.emit j ∧ Credit (net r) i j

inductive Run : Seen E → List E → Seen E → Prop where
  | nil (s) : Run s [] s
  | cons {s xs t a} : allows net s a → Run (RippleCut.insert s a) xs t → Run s (a::xs) t

variable {s t u : Seen E} {xs : List E}

theorem enabled (cl : Closed d s) (a) : allows net s a ↔ Ready (link net) s a := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m.1,?_⟩
    rintro e (g|⟨r,i,j,rfl,rfl,c⟩)
    · exact m.2 _ g
    exact (free _ _ cl j m).mp (h _ _ rfl) _ c
  intro h
  have r : Ready d s a := ⟨h.1,fun i e => h.2 i (.inl e)⟩
  refine ⟨r,?_⟩
  rintro i j rfl
  exact (free _ _ cl j r).mpr (fun k e => h.2 _ (.inr ⟨i,k,j,rfl,rfl,e⟩))

theorem compile (cl : Closed d s) : Run net s xs t ↔ Steps (link net) s xs t := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | cons a _ ih => exact .cons ((enabled net cl _).mp a) (ih (extend cl a.1))
  intro h
  induction h with
  | nil => exact .nil _
  | cons a _ ih =>
    have m := (enabled net cl _).mpr a
    exact .cons m (ih (extend cl m.1))

/-- No nonempty set of outstanding events can block itself. -/
def Open (s t : Seen E) := ∀ b : Seen E, (∀ i, b i → t i ∧ ¬ s i) →
  (∃ i, b i) → ∃ i, b i ∧ ∀ j, link net j i → ¬ b j

theorem necessary (e : Steps (link net) s xs t) : Open net s t := by
  intro b
  induction e with
  | nil =>
    rintro m ⟨i,g⟩
    exact False.elim ((m i g).2 (m i g).1)
  | @cons s xs t a r _ ih =>
    intro m ne
    by_cases k : b a
    · exact ⟨a,k,fun j dep u => (m _ u).2 (r.2 _ dep)⟩
    apply ih _ ne
    intro i g
    refine ⟨(m i g).1,?_⟩
    rintro (rfl|h)
    · exact k g
    exact (m i g).2 h

theorem complete {s : Seen E} (cl : Closed (link net) t) (sub : Sub s t) (ok : Open net s t)
    (pool : List E) (finite : ∀ i, t i → ¬ s i → i ∈ pool) :
    ∃ xs, Steps (link net) s xs t := by
  classical
  by_cases done : ∀ i, t i → s i
  · have e : s = t := funext fun i => propext ⟨sub i,done i⟩
    exact ⟨[],e ▸ Steps.nil _⟩
  obtain ⟨i,h⟩ := Classical.not_forall.mp done
  have m : t i := Classical.byContradiction fun no => h fun x => False.elim (no x)
  obtain ⟨a,⟨y,n⟩,l⟩ := ok (fun j => t j ∧ ¬ s j) (fun _ g => g)
    ⟨i,m,fun z => h fun _ => z⟩
  have r : Ready (link net) s a :=
    ⟨n,fun j e => Classical.byContradiction fun z => l _ e ⟨cl _ _ y e,z⟩⟩
  have inc : Sub (RippleCut.insert s a) t := by
    rintro j (rfl|p)
    · exact y
    exact sub j p
  have tail : Open net (RippleCut.insert s a) t :=
    fun b v => ok b (fun j w => ⟨(v j w).1,fun z => (v j w).2 (.inr z)⟩)
  have cover (j) (u : t j) (v : ¬ RippleCut.insert s a j) : j ∈ pool.erase a :=
    (List.mem_erase_of_ne (show j ≠ a from fun e => v (.inl e))).mpr
      (finite j u (fun z => v (.inr z)))
  obtain ⟨ys,g⟩ := complete cl inc tail (pool.erase a) cover
  exact ⟨a::ys,.cons r g⟩
termination_by pool.length
decreasing_by
  classical
  have h := finite a y n
  rw [List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

theorem exact (start : Closed (link net) s) (sub : Sub s t)
    (pool : List E) (finite : ∀ i, t i → ¬ s i → i ∈ pool) :
    (∃ xs, Run net s xs t) ↔ Closed (link net) t ∧ Open net s t := by
  have cl : Closed d s := fun _ _ m e => start _ _ m (.inl e)
  simp only [compile net cl]
  exact ⟨fun ⟨_,e⟩ => ⟨closed start e,necessary _ e⟩,
    fun h => complete net h.1 sub h.2 pool finite⟩

theorem extendAll (start : Closed (link net) s) (e : Run net s xs t)
    (ys) (part : Run net s ys u) (bound : Sub u t) :
    ∃ zs, Run net u zs t ∧ zs.length + ys.length = xs.length := by
  have c : Closed d s := fun _ _ m h => start _ _ m (.inl h)
  have a := (compile net c).mp e
  have b := (compile net c).mp part
  have grow {p q : Seen E} {l} (h : Steps (link net) p l q) : Sub p q := by
    induction h with
    | nil => exact fun _ a => a
    | cons _ _ ih => exact fun i g => ih i (.inr g)
  have so := grow b
  have m : Open net u t :=
    fun v l => necessary net a v (fun i z => ⟨(l i z).1,fun g => (l i z).2 (so _ g)⟩)
  obtain ⟨zs,r⟩ := complete net (closed start a) bound m xs
    (fun i g z => (items a i).mpr ⟨g,fun h => z (so _ h)⟩)
  have k := append b r
  have l : xs ⊆ ys ++ zs := fun {i} g => (items k i).mpr ((items a i).mp g)
  have u' : ys ++ zs ⊆ xs := fun {i} g => (items a i).mpr ((items k i).mp g)
  have x := (once a).length_le_of_subset l
  have y := (once k).length_le_of_subset u'
  rw [List.length_append] at x y
  exact ⟨zs,(compile net (fun i j g h => closed start b i j g (.inl h))).mpr r,by omega⟩

end Koto.FurlProduct
