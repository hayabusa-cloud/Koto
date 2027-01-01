import Proof.Realizability
import Proof.Synchronization

/-! Synthesis from local observations and state budgets. Each site
    reads a projection of an event, or sees nothing and stays put.
    An event occurs exactly when every site admits its part. -/
namespace Koto.Observation
variable {I X E : Type} {A Y : I → Type}

abbrev Views (E : Type) (A : I → Type) := ∀ i, E → Option (A i)
abbrev Family (Y A : I → Type) := ∀ i, Action (Y i) (A i)

def together (view : Views E A) (part : Family Y A) : Action (∀ i, Y i) E :=
  fun y e z => ∀ i, Optional (part i) (y i) (view i e) (z i)

/-- Each visible occurrence in an admitted history forces one local edge
    between the proposed names. This defines the least possible tables. -/
def required (L : Language E) (view : Views E A) (name : List E → ∀ i, Y i) :
    Family Y A :=
  fun i y a z => ∃ es e, L (es ++ [e]) ∧ view i e = some a ∧
    name es i = y ∧ name (es ++ [e]) i = z

structure Assignment (L : Language E) (view : Views E A) (name : List E → ∀ i, Y i) : Prop where
  hidden : ∀ {es e i}, L (es ++ [e]) → view i e = none → name es i = name (es ++ [e]) i
  unique : ∀ i, Deterministic (required L view name i)
  exclude : ∀ {es e}, L es →
    (∀ i, ∃ z, Optional (required L view name i) (name es i) (view i e) z) →
    L (es ++ [e])

variable {view : Views E A} {part : Family Y A} {L : Language E}
  {name : List E → ∀ i, Y i} {S : Machine X E} {x : X} {k : Nat}

theorem together_deterministic (det : ∀ i, Deterministic (part i)) :
    Deterministic (together view part) := by
  intro y e u v first second
  funext i
  have a := first i
  have b := second i
  cases proj : view i e <;> rw [proj] at a b
  · exact Eq.trans (Eq.symm a) b
  · exact det i a b

theorem Coding.required_subset (code : Coding L (together view part) name)
    (edge : required L view name i y a z) : part i y a z := by
  obtain ⟨_,_,allow,vis,rfl,rfl⟩ := edge
  have seen := code.follow allow i
  rw [vis] at seen
  exact seen

theorem Optional.mono {B C : Action X E} (sub : ∀ {x e y}, B x e y → C x e y)
    (step : Optional B x a y) : Optional C x a y := by
  cases a with
  | none => exact step
  | some => exact sub step

theorem Coding.assignment (code : Coding L (together view part) name)
    (det : ∀ i, Deterministic (part i)) : Assignment L view name where
  hidden := by
    intro es e i allow absent
    have seen := code.follow allow i
    rw [absent] at seen
    exact seen
  unique := by
    intro i y e u v a b
    exact det i (code.required_subset a) (code.required_subset b)
  exclude := by
    intro es e admitted enabled
    apply code.reflect (y := fun i => (enabled i).choose) admitted
    intro i
    exact Optional.mono (fun h => code.required_subset h) (enabled i).choose_spec

theorem Assignment.coding (ok : Assignment L view name) :
    Coding L (together view (required L view name)) name where
  follow := by
    intro es e allow i
    cases vis : view i e with
    | none => exact ok.hidden allow vis
    | some => exact ⟨es,e,allow,vis,rfl,rfl⟩
  reflect := fun seen step => ok.exclude seen (fun i => ⟨_,step i⟩)

def Distributed (S : Machine X E) (x : X) (view : Views E A) (Y : I → Type) (k : Nat) :=
  ∃ (part : Family Y A) (y : ∀ i, Y i) (R : X → (∀ i, Y i) → Nat → Prop) (n : Nat),
    (∀ i, Deterministic (part i)) ∧ Ranked S (together view part) R k ∧ R x y n

/-- No global program counter, concrete transition tables or simulation
    invariant is needed on the right. Each state budget can be a different
    type. In particular one site can retain an unbounded physical history. -/
theorem distributed_iff :
    Distributed S x view Y k ↔ Local S x k ∧
      ∃ name : List E → ∀ i, Y i, Assignment (Admits S x) view name := by
  constructor
  · rintro ⟨part,_,_,_,det,sim,rel⟩
    have whole : Deterministic (together view part) := together_deterministic det
    obtain ⟨f,_,code⟩ := sim.coding whole rel
    exact ⟨sim.local_tests whole rel,f,code.assignment det⟩
  · rintro ⟨locality,name,ok⟩
    obtain ⟨_,sim,rel⟩ := ok.coding.realize (together_deterministic ok.unique) locality
    exact ⟨required _ view name,_,_,_,ok.unique,sim,rel⟩

/-- An observation map is sufficient exactly when each forbidden
    extension is distinguishable at some participating site. A site
    cannot reject an event it does not see. -/
def Separable (L : Language E) (view : Views E A) : Prop :=
  ∀ {es e}, L es → (∀ i, view i e = none ∨
    ∃ fs b, L (fs ++ [b]) ∧ fs.filterMap (view i) = es.filterMap (view i) ∧
      view i b = view i e) → L (es ++ [e])

def history (view : Views E A) (es : List E) (i : I) := es.filterMap (view i)

theorem Coding.projected (code : Coding (Admits S x) (together view part) name)
    (cut : Cut S x es u) (i : I) :
    Path (part i) (name [] i) (history view es i) (name es i) := by
  induction cut with
  | start => exact .nil
  | silent _ _ ih => exact ih
  | @event _ _ e _ path step ih =>
    have act := code.follow ⟨_,path.event step⟩ i
    unfold history at *
    rw [List.filterMap_append]
    cases vis : view i e with
    | none =>
      rw [vis] at act
      simp only [List.filterMap_cons,vis,List.filterMap_nil,List.append_nil]
      exact (show _ = _ from act) ▸ ih
    | some =>
      rw [vis] at act
      simp only [List.filterMap_cons,vis,List.filterMap_nil]
      exact ih.append (.cons act .nil)

theorem Assignment.separable (ok : Assignment (Admits S x) view name) :
    Separable (Admits S x) view := by
  intro es e seen tests
  apply ok.exclude seen
  intro i
  rcases tests i with invisible | ⟨fs,b,⟨_,cut⟩,equal,obs⟩
  · rw [invisible]
    exact ⟨_,rfl⟩
  obtain ⟨_,_,prev,_⟩ := cut.last
  have first := ok.coding.projected prev i
  have second := ok.coding.projected seen.choose_spec i
  unfold history at first second
  rw [equal] at first
  have same := Path.unique (T := required _ _ name i) (ok.unique i) first second
  rw [← same,← obs]
  exact ⟨_,ok.coding.follow ⟨_,cut⟩ i⟩

theorem Separable.histories (sep : Separable L view) :
    Assignment L view (history view) where
  hidden := by
    intro es e i _ absent
    simp [history,absent]
  unique := by
    rintro i y a u v ⟨es,e,_,left,rfl,rfl⟩ ⟨fs,b,_,right,same,rfl⟩
    unfold history at *
    simp [left,right,same]
  exclude := by
    intro es e seen enabled
    apply sep seen
    intro i
    obtain ⟨_,step⟩ := enabled i
    cases vis : view i e with
    | none => exact .inl rfl
    | some =>
      rw [vis] at step
      obtain ⟨fs,b,allow,obs,equal,_⟩ := step
      exact .inr ⟨fs,b,allow,equal,obs⟩

/-- When state size is free, remembering the local observation history
    suffices whenever any implementation under those projections exists. -/
theorem histories_iff :
    Distributed S x view (fun i => List (A i)) k ↔ Local S x k ∧ Separable (Admits S x) view := by
  rw [distributed_iff]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,ok⟩ => ok.separable,fun sep => ⟨_,sep.histories⟩⟩

/-- No implementation can distinguish two candidate events whose
    projections agree everywhere at the same history. -/
theorem Assignment.relabel (ok : Assignment L view name) (seen : L es)
    (equal : ∀ i, view i e = view i f) (step : L (es ++ [e])) : L (es ++ [f]) := by
  apply ok.exclude seen
  intro i
  rw [← equal i]
  exact ⟨_,ok.coding.follow step i⟩

/-- If only one site observes a proposed event, its state determines
    permission after every admitted history, regardless of the other sites. -/
theorem Assignment.exclusive (ok : Assignment L view name)
    (only : ∀ i, i ≠ j → view i e = none)
    (src : L (es ++ [e])) (dst : L fs) (same : name es j = name fs j) :
    L (fs ++ [e]) := by
  apply ok.exclude dst
  intro i
  by_cases eq : i = j
  · subst i
    rw [← same]
    exact ⟨_,ok.coding.follow src _⟩
  · rw [only i eq]
    exact ⟨_,rfl⟩

/-- A family of histories separated by tests that only site j can
    observe must inject into the state space of j alone. -/
theorem Assignment.memory {D : Type} {encode : D → List E}
    (ok : Assignment L view name) (allowed : ∀ d, L (encode d))
    (separate : ∀ d f, (∀ e, (∀ i, i ≠ j → view i e = none) →
      (L (encode d ++ [e]) ↔ L (encode f ++ [e]))) → d = f) :
    Function.Injective (fun d => name (encode d) j) := by
  intro d f same
  exact separate d f fun _ only =>
    ⟨fun src => ok.exclusive only src (allowed f) same,
     fun dst => ok.exclusive only dst (allowed d) same.symm⟩

end Koto.Observation
