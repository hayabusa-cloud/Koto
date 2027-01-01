import AtlasLink

/-! A tight local code uses every symbol. Local answers name coordinates.
A reader can recover its coordinate after a common publication precisely
when the names can be aligned on all shared keys. -/
namespace Koto.Atlas

variable {X A I : Type}

/-- Only the alphabet must be finite. A list of all letters is a witness. -/
structure Alphabet (A : Type) where
  names : List A
  once : names.Nodup
  all : ∀ a, a ∈ names

theorem Alphabet.onto (alphabet : Alphabet A) (f : A → A) (inj : Function.Injective f) :
    Function.Surjective f := by
  classical
  intro a
  have dup : (alphabet.names.map f).Nodup :=
    List.pairwise_map.mpr (alphabet.once.imp (fun h e => h (inj e)))
  apply Classical.byContradiction
  intro miss
  have more : (a :: alphabet.names.map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,dup⟩
    exact fun h => let ⟨x,_,eq⟩ := List.mem_map.mp h; miss ⟨x,eq⟩
  have bad := more.length_le_of_subset (l₂ := alphabet.names) (fun {x} _ => alphabet.all x)
  simp at bad
  omega

def Full (r : Law I X A) := ∀ i a, ∃ x, r i x a

/-- Reading a saturated code recovers every local name. -/
theorem orient {r : Law I X A} (alphabet : Alphabet A) (full : Full r)
    {e : X → A} {d : I → A → A} (ok : Implements r e d) :
    ∃ f : I → A → A, (∀ i a, d i (f i a) = a) ∧ (∀ i w, f i (d i w) = w) ∧
      ∀ i x a, r i x a → f i a = e x := by
  let f := fun i a => e (full i a).choose
  have left : ∀ i a, d i (f i a) = a := fun i a => ok i _ a (full i a).choose_spec
  have onto (i : I) := alphabet.onto (f i) (fun {a b} h =>
    (left i a).symm.trans ((congrArg (d i) h).trans (left i b)))
  have right (i w) : f i (d i w) = w := by
    obtain ⟨a,rfl⟩ := onto i w
    rw [left]
  exact ⟨f,left,right,fun i x a h => (congrArg (f i) (ok i x a h).symm).trans (right i _)⟩

/-- Unrelated pairs may choose any transport. Only actual overlaps constrain
its entries. Triangles express independence from the chosen intermediate port. -/
structure Alignment (r : Law I X A) where
  via : I → I → A → A
  same : ∀ i a, via i i a = a
  triangle : ∀ i j k a, via j k (via i j a) = via i k a
  agree : ∀ i j x a b, r i x a → r j x b → via i j a = b

variable {r : Law I X A}

theorem Alignment.emit [Nonempty A] (p : Alignment r) (root : I) :
    ∃ e : X → A, Implements r e (p.via root) := by
  classical
  let active := fun x => ∃ i a, r i x a
  let e := fun x => if h : active x then p.via h.choose root h.choose_spec.choose
                     else Classical.choice ‹Nonempty A›
  refine ⟨e,fun i x a u => ?_⟩
  have h : active x := ⟨i,a,u⟩
  dsimp [e]
  rw [dite_eq_left h,p.triangle]
  exact p.agree _ _ _ _ _ h.choose_spec.choose_spec u

theorem glue [Nonempty A] (alphabet : Alphabet A) (full : Full r) (root : I) :
    Feasible A r ↔ Nonempty (Alignment r) := by
  unfold Feasible
  rw [extract]
  constructor
  · rintro ⟨e,d,ok⟩
    obtain ⟨f,left,right,cover⟩ := orient alphabet full ok
    exact ⟨⟨fun i j a => d j (f i a),left,fun i j k a =>
      congrArg (d k) (right j (f i a)),fun i j x a b h g => by
        rw [cover i x a h,ok j x b g]⟩⟩
  · rintro ⟨p⟩
    obtain ⟨e,h⟩ := p.emit root
    exact ⟨e,_,h⟩

/-- A path uses actual overlaps. A different history may justify each hop. -/
inductive Path (r : Law I X A) : I → A → I → A → Prop where
  | here : Path r i a i a
  | hop : Path r i a j b → r j x b → r k x c → Path r i a k c

theorem Path.force (p : Alignment r) {i j a b} (u : Path r i a j b) :
    p.via i j a = b := by
  induction u with
  | here => exact p.same _ _
  | hop _ h g ih => rw [← p.triangle,ih]; exact p.agree _ _ _ _ _ h g

/-- In a connected network of names, paths alone determine the translations.
Only reachability from one chart is needed. -/
def Spans (r : Law I X A) (root : I) := ∀ a j, ∃ b, Path r root a j b

def Consistent (r : Law I X A) := ∀ i a b, Path r i a i b → a = b

theorem Path.follow {i j k a b c} (h : Path r i a j b) (g : Path r j b k c) :
    Path r i a k c := by
  induction g with
  | here => exact h
  | hop _ u v ih => exact ih.hop u v

theorem Path.back {i j a b} (h : Path r i a j b) : Path r j b i a := by
  induction h with
  | here => exact .here
  | hop _ u v ih => exact (Path.hop .here v u).follow ih

theorem cycles [Nonempty A] (alphabet : Alphabet A) (full : Full r)
    {root : I} (spans : Spans r root) : Feasible A r ↔ Consistent r := by
  rw [glue alphabet full root]
  constructor
  · rintro ⟨p⟩ i a b path
    exact (p.same i a).symm.trans (path.force p)
  · intro ok
    let f := fun i a => (spans a i).choose
    have route : ∀ i a, Path r root a i (f i a) := fun i a => (spans a i).choose_spec
    have onto i := alphabet.onto (f i) (fun {a b} h =>
      ok root a b ((route i a).follow ((show Path r root b i (f i a) by rw [h]; exact route i b).back)))
    have across (i j : I) (a : A) : ∃ b, Path r i a j b := by
      obtain ⟨x,rfl⟩ := onto i a
      exact ⟨_,(route i x).back.follow (route j x)⟩
    let g := fun i j a => (across i j a).choose
    have path : ∀ i j a, Path r i a j (g i j a) := fun i j a => (across i j a).choose_spec
    exact ⟨⟨g, fun i a => ok _ _ _ (path i i a).back,
      fun i j k a => ok _ _ _ (((path i j a).follow (path j k _)).back.follow (path i k a)),
      fun i j x a b h q => ok _ _ _ ((path i j a).back.hop h q)⟩⟩

end Koto.Atlas
