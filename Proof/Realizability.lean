import Proof.History

/-! A representation theorem for partial deterministic workers. The
    state space may be infinite. The criterion concerns semantic
    realizability, without assuming equality of languages is decidable. -/
namespace Koto.Observation
variable {X Y E : Type} {S : Machine X E} {x u : X} {k : Nat} {es : List E}

def Height (S : Machine X E) (u : X) (n : Nat) : Prop :=
  (∃ v, Delay S u n v) ∧ ∀ {i v}, Delay S u i v → i ≤ n

private theorem maximum (bound : ∀ {i v}, Delay S u i v → i ≤ k) :
    ∃ n, Height S u n := by
  induction k with
  | zero => exact ⟨0,⟨_,.nil⟩,bound⟩
  | succ k ih =>
    by_cases atTop : ∃ v, Delay S u (k+1) v
    · exact ⟨k+1,atTop,bound⟩
    apply ih
    intro i v d
    have le := bound d
    have ne : i ≠ k+1 := by rintro rfl; exact atTop ⟨v,d⟩
    omega

/-- Derivation by one visible event. Missing transitions stay missing. -/
def derive (decode : Y → Language E) (encode : Language E → Y) : Action Y E :=
  fun y e z => decode y [e] ∧ z = encode (fun rest => decode y (e :: rest))

theorem derive_deterministic (decode : Y → Language E) (encode : Language E → Y) :
    Deterministic (derive decode encode) :=
  fun _ _ _ _ a b => a.2.trans b.2.symm

def Admits (S : Machine X E) (x : X) (es : List E) := ∃ u, Cut S x es u

/-- A state name for each admitted prefix. Names outside the language
    have no obligations. -/
structure Coding (L : Language E) (T : Action Y E) (f : List E → Y) : Prop where
  follow : ∀ {es e}, L (es ++ [e]) → T (f es) e (f (es ++ [e]))
  reflect : ∀ {es e y}, L es → T (f es) e y → L (es ++ [e])

variable {T : Action Y E} {R : X → Y → Nat → Prop} {y : Y} {n : Nat}

theorem Ranked.coding (sim : Ranked S T R k) (det : Deterministic T) (rel : R x y n) :
    ∃ f, f [] = y ∧ Coding (Admits S x) T f := by
  classical
  let f := fun es => if h : ∃ z, Path T y es z then h.choose else y
  have path {es} (admit : Admits S x es) : Path T y es (f es) := by
    obtain ⟨_,cut⟩ := admit
    obtain ⟨_,_,p,_⟩ := sim.cut rel cut
    have available : ∃ z, Path T y es z := ⟨_,p⟩
    simp only [f,dite_eq_left available]
    exact available.choose_spec
  refine ⟨f,Path.unique (T := T) det (path ⟨_,.start⟩) .nil,?_,?_⟩
  · rintro es e ⟨u,seen⟩
    obtain ⟨_,_,prev,_⟩ := Cut.last seen
    have one := (path ⟨_,prev⟩).cancel det (path ⟨_,seen⟩)
    cases one with
    | cons step tail => cases tail; exact step
  · intro es e z seen step
    obtain ⟨_,_,run,_⟩ := sim.lift_path rel ((path seen).append (.cons step .nil))
    exact ⟨_,Cut.start.extend run⟩

def Witness (S : Machine X E) (x : X) (f : List E → Y) (u : X) (y : Y) (n : Nat) :=
  ∃ es, Cut S x es u ∧ f es = y ∧ Height S u n

theorem Coding.ranked {f : List E → Y} (name : Coding (Admits S x) T f)
    (det : Deterministic T) (locality : Local S x k) :
    Ranked S T (Witness S x f) k where
  bound := by
    rintro _ _ _ ⟨_,path,_,⟨_,longest⟩,_⟩
    exact locality.bound path longest
  decrease := by
    rintro _ y n u ⟨es,path,eq,_,bound⟩ silent
    have next := path.silent silent
    obtain ⟨m,high⟩ := maximum (locality.bound next)
    obtain ⟨_,delay⟩ := high.1
    exact ⟨m,bound (.cons silent delay),es,next,eq,high⟩
  progress := by
    rintro _ _ _ ⟨_,_,_,⟨_,delay⟩,_⟩
    cases delay with | cons step => exact ⟨_,step⟩
  forward := by
    rintro _ _ _ e u ⟨es,path,rfl,_⟩ act
    have next := path.event act
    obtain ⟨m,high⟩ := maximum (locality.bound next)
    exact ⟨_,m,name.follow ⟨_,next⟩,_,next,rfl,high⟩
  backward := by
    rintro u _ e y ⟨es,path,rfl,_,bound⟩ act
    have permit := name.reflect ⟨_,path⟩ act
    have eq := det (name.follow permit) act
    obtain ⟨_,seen⟩ := permit
    obtain ⟨_,_,prev,first⟩ := Cut.last seen
    obtain ⟨v,move⟩ := locality.uniform prev path ⟨_,.act first⟩
    obtain ⟨m,high⟩ := maximum (locality.bound (path.weak move))
    refine ⟨v,m,?_,_,path.weak move,eq,high⟩
    cases move with
    | act h => exact h
    | silent h => exact False.elim (Nat.not_succ_le_zero _ (bound (.cons h .nil)))

theorem Coding.realize {f : List E → Y} (name : Coding (Admits S x) T f)
    (det : Deterministic T) (locality : Local S x k) :
    ∃ n, Ranked S T (Witness S x f) k ∧ Witness S x f x (f []) n := by
  obtain ⟨n,high⟩ := maximum (locality.bound .start)
  exact ⟨n,name.ranked det locality,[],.start,rfl,high⟩

private theorem derivative (decode : Y → Language E) (encode : Language E → Y)
    (read : ∀ {es u}, Cut S x es u → decode (encode (future S x es)) = future S x es) :
    Coding (Admits S x) (derive decode encode) (fun es => encode (future S x es)) where
  follow := by
    rintro es e ⟨u,seen⟩
    obtain ⟨_,_,prev,_⟩ := Cut.last seen
    simp only [derive,read prev]
    refine ⟨⟨u,seen⟩,?_⟩
    apply congrArg encode
    funext rest
    simp [future]
  reflect := by
    rintro _ _ _ ⟨_,seen⟩ ⟨allow,_⟩
    rw [read seen] at allow
    exact allow

/-- Equal next offers at all cuts suffice. Future agreement need not
    be an extra premise. The only size condition is whether Y can name
    all reachable continuation languages. -/
theorem realizable_iff :
    Realizable S x Y k ↔ Local S x k ∧ Covers S x Y := by
  constructor
  · rintro ⟨_,_,_,_,det,sim,rel⟩
    exact ⟨sim.local_tests det rel,sim.covers det rel⟩
  · rintro ⟨locality,decode,cover⟩
    classical
    obtain ⟨y,_⟩ := cover .start
    let encode := fun (L : Language E) =>
      if h : ∃ z, decode z = L then h.choose else y
    have read {es u} (cut : Cut S x es u) :
        decode (encode (future S x es)) = future S x es := by
      have existsName := cover cut
      simp only [encode,dite_eq_left existsName]
      exact existsName.choose_spec
    have det := derive_deterministic decode encode
    obtain ⟨_,sim,rel⟩ := (derivative decode encode read).realize det locality
    exact ⟨derive decode encode,_,_,_,det,sim,rel⟩

theorem canonical_iff :
    Realizable S x (Language E) k ↔ Local S x k := by
  rw [realizable_iff]
  exact ⟨And.left,fun localOk => ⟨localOk,id,fun {_ _} _ => ⟨_,rfl⟩⟩⟩

end Koto.Observation
