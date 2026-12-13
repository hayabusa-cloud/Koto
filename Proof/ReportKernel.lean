import Std

/-! One local message per publisher. A request can admit several decisions.
The installer sees the context and the reports, never the hidden history. -/
namespace Koto.ReportKernel

variable {I X W C D Y : Type}

structure Task (I X W C D : Type) where
  read : W → I → X
  context : W → C
  accepts : W → D → Prop

abbrev Kernel (I X : Type) := I → X → X → Prop

def Valid (r : Kernel I X) : Prop := ∀ i, Equivalence (r i)

/-- Finer reports convey at least as much information at each site. -/
def Refines (r s : Kernel I X) : Prop := ∀ i a b, r i a b → s i a b

def ker (emit : I → X → Y) : Kernel I X := fun i a b => emit i a = emit i b

theorem valid_ker (emit : I → X → Y) : Valid (ker emit) :=
  fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Equality of local messages is the only relevant property of their
representation. Each valid kernel can itself be sent as a class. -/
theorem representable {r : Kernel I X} (valid : Valid r) :
    ∃ emit : I → X → X → Prop, ker emit = r := by
  refine ⟨r, ?_⟩
  funext i a b
  apply propext
  constructor
  · intro eq
    exact (congrFun eq b).mpr ((valid i).refl _)
  · intro h
    funext x
    exact propext ⟨(valid i).trans ((valid i).symm h), (valid i).trans h⟩

variable (p : Task I X W C D)

/-- One choice must work on the entire fiber. Pairwise intersection
of allowed decisions does not suffice. -/
def Works (r : Kernel I X) : Prop :=
  ∀ w, ∃ d, ∀ v, p.context w = p.context v →
    (∀ i, r i (p.read w i) (p.read v i)) → p.accepts v d

theorem finer {r s : Kernel I X} (h : Refines r s) (ok : Works p s) : Works p r := by
  intro w
  obtain ⟨d,hd⟩ := ok w
  exact ⟨d, fun v ctx same => hd v ctx (fun i => h i _ _ (same i))⟩

/-- A decoder is defined on every reachable transcript. Its value outside
the image may be absent. This also decides feasibility after erasure. -/
theorem decoder (emit : I → X → Y) :
    Works p (ker emit) ↔ ∃ run : C → (I → Y) → Option D,
      ∀ w, ∃ d, run (p.context w) (fun i => emit i (p.read w i)) = some d ∧ p.accepts w d := by
  classical
  let view := fun w => (p.context w, fun i => emit i (p.read w i))
  constructor
  · intro ok
    let good := fun t d => ∀ w, t = view w → p.accepts w d
    have existsGood (w : W) : ∃ d, good (view w) d := by
      obtain ⟨d,hd⟩ := ok w
      exact ⟨d, fun v h => hd v (congrArg Prod.fst h) (fun i => congrFun (congrArg Prod.snd h) i)⟩
    refine ⟨fun c y => if h : ∃ d, good (c,y) d then some h.choose else none, fun w => ?_⟩
    exact ⟨(existsGood w).choose, dite_eq_left (existsGood w), (existsGood w).choose_spec w rfl⟩
  · rintro ⟨run,ok⟩ w
    obtain ⟨d,hd,_⟩ := ok w
    refine ⟨d, fun v ctx same => ?_⟩
    obtain ⟨e,he,allowed⟩ := ok v
    have eq : (fun i => emit i (p.read w i)) = fun i => emit i (p.read v i) := funext same
    rw [ctx,eq,he] at hd
    exact Option.some.inj hd ▸ allowed

/-- Retain the distinctions in old and make the fewest additional
distinctions in the local information order. -/
def Least (old r : Kernel I X) : Prop :=
  Valid r ∧ Refines r old ∧ Works p r ∧
  ∀ s, Valid s → Refines s old → Works p s → Refines s r

def merge (i : I) (a b : X) : Kernel I X :=
  fun j x y => x = y ∨ (j = i ∧ (x = a ∨ x = b) ∧ (y = a ∨ y = b))

private theorem valid_merge (i : I) (a b : X) : Valid (merge i a b) := by
  intro j
  refine ⟨fun _ => .inl rfl, ?_, ?_⟩
  · rintro x y (rfl | ⟨h,x,y⟩)
    · exact .inl rfl
    · exact .inr ⟨h,y,x⟩
  · rintro x y z (rfl | ⟨h,x,y⟩) yz
    · exact yz
    rcases yz with rfl | ⟨_,_,z⟩
    · exact .inr ⟨h,x,y⟩
    · exact .inr ⟨h,x,z⟩

private theorem merge_finer {r : Kernel I X} (valid : Valid r) {i a b} (ab : r i a b) :
    Refines (merge i a b) r := by
  rintro j x y (rfl | ⟨rfl, xa | xb, ya | yb⟩)
  · exact (valid j).refl _
  all_goals subst x y
  all_goals first | exact (valid j).refl _ | exact ab | exact (valid j).symm ab

/-- A test using only one possible loss of information. -/
def possible (old : Kernel I X) : Kernel I X :=
  fun i a b => old i a b ∧ Works p (merge i a b)

theorem possible_iff {old : Kernel I X} (v : Valid old) (i a b) :
    possible p old i a b ↔
      ∃ r, Valid r ∧ Refines r old ∧ Works p r ∧ r i a b := by
  constructor
  · rintro ⟨ab,ok⟩
    exact ⟨merge i a b, valid_merge i a b, merge_finer v ab, ok, .inr ⟨rfl,.inl rfl,.inr rfl⟩⟩
  · rintro ⟨r,vr,le,ok,ab⟩
    exact ⟨le i a b ab, finer p (merge_finer vr ab) ok⟩

theorem build {old : Kernel I X} (v : Valid old) (valid : Valid (possible p old))
    (works : Works p (possible p old)) : Least p old (possible p old) :=
  ⟨valid,fun _ _ _ h => h.1,works,
    fun r vr le ok i a b h => (possible_iff p v i a b).mpr ⟨r,vr,le,ok,h⟩⟩

/-- Test the union of individually permissible merges, without enumerating
report partitions. Taking a transitive closure would hide forced distinctions. -/
theorem least_iff {old : Kernel I X} (v : Valid old) :
    (∃ r, Least p old r) ↔ Valid (possible p old) ∧ Works p (possible p old) := by
  constructor
  · rintro ⟨r,vr,le,ok,minimal⟩
    have eq : possible p old = r := by
      funext i a b
      apply propext
      rw [possible_iff p v]
      constructor
      · rintro ⟨s,vs,ls,hs,e⟩
        exact minimal s vs ls hs i a b e
      · exact fun h => ⟨r,vr,le,ok,h⟩
    exact eq.symm ▸ And.intro vr ok
  · rintro ⟨valid,works⟩
    exact ⟨_, build p v valid works⟩

/-- Two decisions from one observation. Both are required, so a report
prepared before the choice must work for each separately. -/
def both (q : W → Y → Prop) : Task I X W C (D × Y) :=
  ⟨p.read, p.context, fun w d => p.accepts w d.1 ∧ q w d.2⟩

def meet (r s : Kernel I X) : Kernel I X := fun i a b => r i a b ∧ s i a b

theorem compose {q : W → Y → Prop} {old r s : Kernel I X}
    (hr : Least p old r) (hs : Least ⟨p.read,p.context,q⟩ old s) :
    Least (both p q) old (meet r s) := by
  refine ⟨fun i => ⟨fun a => ⟨(hr.1 i).refl a,(hs.1 i).refl a⟩,
    fun h => ⟨(hr.1 i).symm h.1,(hs.1 i).symm h.2⟩,
    fun h k => ⟨(hr.1 i).trans h.1 k.1,(hs.1 i).trans h.2 k.2⟩⟩,
    fun i x y h => hr.2.1 i x y h.1,?_,?_⟩
  · intro w
    obtain ⟨d,hd⟩ := hr.2.2.1 w
    obtain ⟨e,he⟩ := hs.2.2.1 w
    exact ⟨(d,e),fun v ctx h => ⟨hd v ctx (fun i => (h i).1),he v ctx (fun i => (h i).2)⟩⟩
  · intro t vt le ok i x y h
    constructor
    · apply hr.2.2.2 t vt le _ i x y h
      intro w
      obtain ⟨d,hd⟩ := ok w
      exact ⟨d.1,fun v c a => (hd v c a).1⟩
    · apply hs.2.2.2 t vt le _ i x y h
      intro w
      obtain ⟨d,hd⟩ := ok w
      exact ⟨d.2,fun v c a => (hd v c a).2⟩

end Koto.ReportKernel
