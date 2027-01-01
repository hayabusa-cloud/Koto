import SoundingSharp

namespace Koto.Sounding
variable {X Q R C S M : Type}

/-- A cut relates a receiving context, a sender view and a live state.
The context may become known only after the sender has left. -/
abbrev Cut (C S X : Type) := C → S → X → Prop

def cell (a : Cut C S X) (f : S → M) (c : C) (m : M) :=
  fun x => ∃ s, a c s x ∧ f s = m

def Works (g : Game X Q R) (n : Nat) (a : Cut C S X) (f : S → M) :=
  ∀ c m, Win g n (cell a f c m)

def Installed (g : Game X Q R) (n : Nat) (a : Cut C S X) (f : S → M) :=
  ∃ table : C → M → Code Q R, (∀ c m, Fits n (table c m)) ∧
    ∀ c s x, a c s x → Safe g (table c (f s)) x

def edges (g : Game X Q R) (n : Nat) (a : Cut C S X) (u : Index Q n → S) :=
  ∃ c w, Conflict g n w ∧ ∀ i, a c (u i) (w i)

def Colors {I : Type} (e : (I → S) → Prop) (f : S → M) :=
  ∀ u, e u → ∃ i j, f (u i) ≠ f (u j)

variable {g : Game X Q R} {n : Nat} {a : Cut C S X} {f : S → M}

theorem install : Installed g n a f ↔ Works g n a f := by
  constructor
  · rintro ⟨t,b,h⟩ c m
    refine ⟨t c m,b c m,?_⟩
    rintro x ⟨s,k,rfl⟩
    exact h c s x k
  intro w
  refine ⟨fun c m => Classical.choose (w c m),fun c m => (Classical.choose_spec (w c m)).1,?_⟩
  exact fun c s x h => (Classical.choose_spec (w c (f s))).2 x ⟨s,h,rfl⟩

theorem handoff [Nonempty Q] : Works g n a f ↔ Colors (edges g n a) f := by
  classical
  constructor
  · rintro yes u ⟨c,w,k,h⟩
    obtain ⟨i,_⟩ := k.both false
    apply Classical.byContradiction
    intro bad
    exact k.refute (B:=cell a f c (f (u i)))
      (fun j => ⟨u j,h j,Classical.byContradiction fun e => bad ⟨j,i,e⟩⟩) (yes _ _)
  intro colors c m
  apply Classical.byContradiction
  intro bad
  obtain ⟨w,k,h⟩ := extract bad
  let u := fun i => Classical.choose (h i)
  have e : ∀ i, a c (u i) (w i) ∧ f (u i) = m := fun i => Classical.choose_spec (h i)
  obtain ⟨i,j,t⟩ := colors u ⟨c,w,k,fun i => (e i).1⟩
  exact t ((e i).2.trans (e j).2.symm)

/-- A unilateral change of format or routing is safe whenever the
new initial observation refines the old observation. -/
theorem refineWord {N : Type} {f' : S → N} (k : Works g n a f)
    (e : ∀ s t, f' s = f' t → f s = f t) : Works g n a f' := by
  intro c m
  by_cases h : ∃ s, f' s = m
  · obtain ⟨s,rfl⟩ := h
    apply (k c (f s)).smaller
    rintro x ⟨t,l,d⟩
    exact ⟨t,l,e t s d⟩
  exact give ⟨false,fun _ ⟨s,_,l⟩ => (h ⟨s,l⟩).elim⟩

/-- Clients chosen publicly after publication require the union of
their constraints. Hidden choice instead takes a union of worlds. -/
theorem publicChoice [Nonempty Q] {D Y R' : Type} {g' : Game Y Q R'}
    {b : Cut D S Y} :
    Installed g n a f ∧ Installed g' n b f ↔
      Colors (fun u => edges g n a u ∨ edges g' n b u) f := by
  rw [install,install,handoff,handoff]
  exact ⟨fun ⟨l,r⟩ u h => h.elim (l u) (r u),
    fun h => ⟨fun u k => h u (.inl k),fun u k => h u (.inr k)⟩⟩

/-- An intermediate transfer after a fixed probe can use a new
encoding. All remaining uncertainties must follow the actual reply. -/
def advance (g : Game X Q R) (a : Cut C S X) (f : S → M)
    (q : C → M → Q) (view : X → S) : Cut (C × M × R) S X :=
  fun h s y => view y = s ∧ after g (cell a f h.1 h.2.1) (q h.1 h.2.1) h.2.2 y

theorem resume {N : Type} {q : C → M → Q} {view : X → S} {next : S → N}
    (h : Installed g n (advance g a f q view) next) :
    ∃ k : C → M → R → N → Code Q R,
      (∀ c m r z, Fits n (k c m r z)) ∧
      ∀ c s x r y, a c s x → g.step x (q c (f s)) r y →
        Safe g (k c (f s) r (next (view y))) y := by
  obtain ⟨t,b,w⟩ := h
  exact ⟨fun c m r => t (c,m,r),fun c m r => b (c,m,r),
    fun c s x r y h u => w (c,f s,r) _ y ⟨rfl,x,⟨s,h,rfl⟩,u⟩⟩
end Koto.Sounding
