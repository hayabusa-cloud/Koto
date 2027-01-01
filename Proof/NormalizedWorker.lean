import Proof.Inspection

/-! A concrete realization on source states. Its implementation needs a
    normalizer, with no equality test on continuation languages. -/
namespace Koto.Observation.Inspection

variable {X E Q : Type} {S : Machine X E} {x u v y : X}
  {k n : Nat} {es : List E} {test : Q → X → Prop} {norm : X → X}

def Normalizes (S : Machine X E) (x : X) (norm : X → X) :=
  ∀ {es u}, Cut S x es u → Later S u (norm u) ∧ Stable S (norm u)

/-- Read the normalized state directly. A real command runs once and
    then normalizes its successor. -/
def worker (S : Machine X E) (test : Q → X → Prop) (norm : X → X) : Action X (E ⊕ Q) :=
  fun a c b => match c with
  | .inl e => ∃ z, S.act a e z ∧ norm z = b
  | .inr q => test q a ∧ a = b

theorem deterministic (d : Commutes S) : Deterministic (worker S test norm) := by
  intro a c b z p q
  cases c with
  | inl e =>
    obtain ⟨_,run,rfl⟩ := (show ∃ u, S.act a e u ∧ norm u = b from p)
    obtain ⟨_,other,rfl⟩ := (show ∃ u, S.act a e u ∧ norm u = z from q)
    exact congrArg norm (d.next run other)
  | inr i =>
    exact (show test i a ∧ a = b from p).2.symm.trans (show test i a ∧ a = z from q).2

def Distance (S : Machine X E) (x u y : X) (n : Nat) :=
  (∃ es, Cut S x es u) ∧ Delay S u n y ∧ Stable S y

theorem initial (normal : Normalizes S x norm) : ∃ n, Distance S x x (norm x) n := by
  obtain ⟨⟨n,path⟩,done⟩ := normal .start
  exact ⟨n,⟨_,.start⟩,path,done⟩

theorem arrive (cut : Cut S x es u) (path : Delay S u n y) : Cut S x es y := by
  induction path with
  | nil => exact cut
  | cons step _ ih => exact ih (cut.silent step)

/-- The simulation retains the exact number of source reductions still
    possible before the target's current state. -/
theorem ranked (d : Commutes S) (bound : Bounded S x k)
    (obs : Recovers S test x) (normal : Normalizes S x norm) :
    Ranked (observe S test) (worker S test norm) (Distance S x) k where
  bound := by
    rintro u y n ⟨⟨_,cut⟩,p,_⟩
    exact bound cut p
  decrease := by
    rintro u y n v ⟨⟨_,cut⟩,p,done⟩ step
    cases p with
    | nil => exact (done _ step).elim
    | cons a tail =>
      cases d.unique a step
      exact ⟨_,Nat.lt_succ_self _,⟨_,cut.silent a⟩,tail,done⟩
  progress := by
    rintro u y n ⟨_,p,_⟩
    cases p with
    | cons a => exact ⟨_,a⟩
  forward := by
    rintro u y n c v ⟨⟨es,cut⟩,p,done⟩ a
    cases c with
    | inl e =>
      have step : S.act u e v := a
      obtain ⟨z,b,path⟩ := follow d ⟨n,p⟩ step
      obtain ⟨tail,last⟩ := normal ((arrive cut p).event b)
      obtain ⟨m,dist⟩ := path.trans tail
      exact ⟨norm z,m,⟨z,b,rfl⟩,⟨_,cut.event step⟩,dist,last⟩
    | inr q =>
      obtain ⟨ok,rfl⟩ := (show test q u ∧ u = v from a)
      have ok' := (normal_iff (test := test) d bound).mp obs cut ⟨_,p⟩ done ok
      exact ⟨y,n,⟨ok',rfl⟩,⟨_,cut⟩,p,done⟩
  backward := by
    rintro u y c v ⟨⟨_,cut⟩,p,done⟩ a
    cases p
    cases c with
    | inl e =>
      obtain ⟨z,b,rfl⟩ := (show ∃ z, S.act u e z ∧ norm z = v from a)
      obtain ⟨⟨m,tail⟩,last⟩ := normal (cut.event b)
      exact ⟨z,m,b,⟨_,cut.event b⟩,tail,last⟩
    | inr q =>
      obtain ⟨ok,rfl⟩ := (show test q u ∧ u = v from a)
      exact ⟨u,0,⟨ok,rfl⟩,⟨_,cut⟩,.nil,done⟩

end Koto.Observation.Inspection
