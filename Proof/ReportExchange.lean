import Proof.ReportSearch

/-! Which distinctions must survive every future regrouping?
A menu lists the cuts available after reading a saved report. A cut
chooses the marked positions from the first input and the others from
the second. All combinations are admitted. -/
namespace Koto.ReportExchange

abbrev Mask (I : Type) := I → Bool
variable {I X Y R : Type}

def mix (m : Mask I) (x y : I → X) : I → X :=
  fun i => if m i then x i else y i

/-- One input hole, with arbitrary partners at each subsequent exchange. -/
inductive Test (p : List (Mask I)) (X : Type) where
  | hole
  | left (m : Mask I) (ok : m ∈ p) (other : I → X) (child : Test p X)
  | right (m : Mask I) (ok : m ∈ p) (other : I → X) (child : Test p X)

variable {p : List (Mask I)}

def Test.run (x : I → X) : Test p X → I → X
  | .hole => x
  | .left m _ z t => mix m (t.run x) z
  | .right m _ z t => mix m z (t.run x)

def Test.depth : Test p X → Nat
  | .hole => 0
  | .left _ _ _ t | .right _ _ _ t => t.depth + 1

/-- Positions with the same signature always travel together. -/
def cell (p : List (Mask I)) (i : I) : Mask I :=
  fun j => p.all fun m => m i == m j

theorem cell_iff (i j : I) :
    cell p i j = true ↔ ∀ m ∈ p, m i = m j := by
  simp [cell,List.all_eq_true]

/-- Keep the side containing i, using the same partner at each cut. -/
def isolate (i : I) (z : I → X) (ms : List (Mask I)) (sub : ms ⊆ p) : Test p X :=
  match ms with
  | [] => .hole
  | m :: rest =>
    let t := isolate i z rest (List.subset_cons_of_subset _ (List.Subset.refl _) |>.trans sub)
    if m i then .left m (sub List.mem_cons_self) z t
    else .right m (sub List.mem_cons_self) z t

theorem isolate_depth (i : I) (z : I → X) (ms : List (Mask I)) (sub : ms ⊆ p) :
    (isolate i z ms sub).depth = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases e : m i <;> simp [isolate,e,Test.depth,ih]

theorem isolate_run (i : I) (x z : I → X) (ms : List (Mask I)) (sub : ms ⊆ p) :
    (isolate i z ms sub).run x = mix (cell ms i) x z := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    funext j
    cases e : m i <;> cases d : m j <;>
      simp [isolate,e,Test.run,ih,mix,cell,d]

variable (f : (I → X) → Y)

def profile (p : List (Mask I)) (x : I → X) (i : I) (z : I → X) :=
  f (mix (cell p i) x z)

/-- Every profile of an exchange comes directly from one parent. -/
theorem select {m : Mask I} (ok : m ∈ p) (x y : I → X) :
    profile f p (mix m x y) = mix m (profile f p x) (profile f p y) := by
  funext i z
  have use : mix (cell p i) (mix m x y) z = mix (cell p i) (if m i then x else y) z := by
    funext j
    by_cases h : cell p i j = true
    · cases e : m i <;> simp [mix,h,← (cell_iff i j).mp h m ok,e]
    · simp [mix,h]
  unfold profile
  rw [use]
  cases e : m i <;> simp [mix,e]

private def Agrees (m : Mask I) (x y : I → X) :=
  ∀ z, f (mix m x z) = f (mix m y z)

private theorem split {m c : Mask I} {x y : I → X}
    (l : Agrees f (fun i => m i && c i) x y)
    (r : Agrees f (fun i => m i && !c i) x y) : Agrees f m x y := by
  intro z
  have first := l (mix m x z)
  have second := r (mix m y z)
  have same : mix (fun i => m i && c i) y (mix m x z) =
      mix (fun i => m i && !c i) x (mix m y z) := by
    funext i
    cases a : m i <;> cases b : c i <;> simp [mix,a,b]
  rw [same] at first
  have hit (a : Mask I) (w : I → X) :
      mix (fun i => m i && a i) w (mix m w z) = mix m w z := by
    funext i
    cases u : m i <;> cases v : a i <;> simp [mix,u,v]
  rw [hit] at first
  rw [hit (fun i => !c i) y] at second
  exact first.trans second

private theorem collect (ms : List (Mask I)) (m : Mask I) (x y : I → X)
    (h : ∀ i, m i = true → Agrees f (fun j => m j && cell ms i j) x y) :
    Agrees f m x y := by
  induction ms generalizing m with
  | nil =>
    by_cases any : ∃ i, m i = true
    · obtain ⟨i,hi⟩ := any
      simpa [cell] using h i hi
    · have off : ∀ i, m i = false := fun i => Bool.eq_false_iff.mpr fun e => any ⟨i,e⟩
      intro z
      exact congrArg f (funext fun i => by simp [mix,off i])
  | cons c ms ih =>
    apply split f (c := c)
    · apply ih
      intro i hi
      obtain ⟨enabled,side⟩ := Bool.and_eq_true_iff.mp hi
      simpa [cell,side,Bool.and_assoc] using h i enabled
    · apply ih
      intro i hi
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
      simpa [cell,hi.2,Bool.and_assoc] using h i hi.1

theorem determines {x y : I → X} (same : profile f p x = profile f p y) : f x = f y := by
  have h : Agrees f (fun _ => true) x y := by
    apply collect f p
    intro i _
    simpa [Agrees,profile] using funext_iff.mp (congrFun same i)
  exact h x

theorem all_tests {x y : I → X} (same : profile f p x = profile f p y)
    (t : Test p X) : f (t.run x) = f (t.run y) := by
  apply determines f (p := p)
  induction t with
  | hole => exact same
  | left _ ok _ _ ih | right _ ok _ _ ih => simp only [Test.run,select f ok,ih]

def Supports (p : List (Mask I)) (save : (I → X) → R) : Prop :=
  ∀ x y, save x = save y → ∀ t : Test p X, f (t.run x) = f (t.run y)

theorem supports_iff (p : List (Mask I)) (save : (I → X) → R) :
    Supports f p save ↔ ∀ x y, save x = save y → profile f p x = profile f p y := by
  constructor
  · intro h x y eq
    funext i z
    have trial := h x y eq (isolate i z p (List.Subset.refl _))
    rwa [isolate_run,isolate_run] at trial
  · exact fun h x y eq => all_tests f (h x y eq)

theorem bounded (p : List (Mask I)) (save : (I → X) → R) :
    Supports f p save ↔ ∀ x y, save x = save y →
      ∀ t : Test p X, t.depth ≤ p.length → f (t.run x) = f (t.run y) := by
  constructor
  · exact fun h x y eq t _ => h x y eq t
  · rw [supports_iff]
    intro h x y eq
    funext i z
    have short := h x y eq (isolate i z p (List.Subset.refl _)) (by simp [isolate_depth])
    rwa [isolate_run,isolate_run] at short

/-- An experiment mentions only a subfamily of the menu. -/
private theorem trace {A : Type} {cut : A → Mask I} {menu : List A}
    (t : Test (menu.map cut) X) :
    ∃ q : List A, q ⊆ menu ∧ q.length = t.depth ∧
      ∀ (r : List (Mask I)), q.map cut ⊆ r →
        ∃ u : Test r X, ∀ x, u.run x = t.run x := by
  induction t with
  | hole => exact ⟨[],List.nil_subset _,rfl,fun _ _ => ⟨.hole,fun _ => rfl⟩⟩
  | left m ok z _ ih | right m ok z _ ih =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ok
    obtain ⟨q,sub,len,rerun⟩ := ih
    refine ⟨a :: q,List.cons_subset.mpr ⟨ha,sub⟩,by simp [Test.depth,len],?_⟩
    intro r hr
    rw [List.map_cons,List.cons_subset] at hr
    obtain ⟨u,eq⟩ := rerun r hr.2
    first
    | exact ⟨.left (cut a) hr.1 z u,fun x => congrArg (fun w => mix (cut a) w z) (eq x)⟩
    | exact ⟨.right (cut a) hr.1 z u,fun x => congrArg (mix (cut a) z) (eq x)⟩

/-- The shortest failing experiment has the size of the smallest
unsupported subfamily. The statement also covers unlimited reuse. -/
theorem horizon {A : Type} (cut : A → Mask I) (menu : List A) (save : (I → X) → R) (k : Nat) :
    (∀ x y, save x = save y → ∀ t : Test (menu.map cut) X,
      t.depth ≤ k → f (t.run x) = f (t.run y)) ↔
    ∀ q : List A, q ⊆ menu → q.length ≤ k → Supports f (q.map cut) save := by
  constructor
  · intro h q sub le
    rw [supports_iff]
    intro x y eq
    funext i z
    have trial := h x y eq (isolate i z (q.map cut) (List.map_subset cut sub))
      (by simpa only [isolate_depth,List.length_map] using le)
    rwa [isolate_run,isolate_run] at trial
  · intro h x y eq t le
    obtain ⟨q,sub,len,rerun⟩ := trace t
    obtain ⟨u,hu⟩ := rerun _ (List.Subset.refl _)
    rw [← hu,← hu]
    exact h q sub (by rw [len]; exact le) x y eq u

/-- Arbitrarily nested exchanges of a family of rooms. The leaves
identify the owners of the original observations. -/
inductive Plan (p : List (Mask I)) (K : Type) where
  | leaf (k : K)
  | exchange (m : Mask I) (ok : m ∈ p) (l r : Plan p K)

variable {K : Type}

def Plan.eval (rooms : K → I → X) : Plan p K → I → X
  | .leaf k => rooms k
  | .exchange m _ l r => mix m (l.eval rooms) (r.eval rooms)

def Plan.origin (i : I) : Plan p K → K
  | .leaf k => k
  | .exchange m _ l r => if m i then l.origin i else r.origin i

theorem compose (tree : Plan p K) (save : (I → X) → R)
    (ok : Supports f p save) {rooms other : K → I → X}
    (same : ∀ k, save (rooms k) = save (other k)) :
    f (tree.eval rooms) = f (tree.eval other) := by
  apply determines f (p := p)
  induction tree with
  | leaf k => exact (supports_iff f p save).mp ok _ _ (same k)
  | exchange m mem l r hl hr => rw [Plan.eval,Plan.eval,select f mem,select f mem,hl,hr]

/- A single label at a position names its row over all partners.
Positions in the same cell have equal rows. -/
section Finite
open ReportKernel
variable [DecidableEq Y] (worlds : Domain (I → X))

private def row (p : List (Mask I)) (i : I) (x : I → X) :=
  worlds.elems.map (profile f p x i)

def label (p : List (Mask I)) (x : I → X) (i : I) : Nat :=
  (worlds.elems.map (row f worlds p i)).eraseDups.idxOf (row f worlds p i x)

private theorem atLabel (p : List (Mask I)) (x : I → X) (i : I) :
    (worlds.elems.map (row f worlds p i)).eraseDups[label f worlds p x i]? =
      some (row f worlds p i x) := by
  have mem : row f worlds p i x ∈ (worlds.elems.map (row f worlds p i)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem (worlds.covers x))
  have lt := List.idxOf_lt_length_of_mem mem
  exact (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt))

theorem label_iff (p : List (Mask I)) (i : I) (x y : I → X) :
    label f worlds p x i = label f worlds p y i ↔ profile f p x i = profile f p y i := by
  constructor
  · intro h
    have l := atLabel f worlds p x i
    rw [h,atLabel] at l
    funext z
    exact List.map_inj_left.mp (Option.some.inj l.symm) z (worlds.covers z)
  · intro h
    unfold label row
    rw [h]

theorem least (p : List (Mask I)) (save : (I → X) → R) :
    Supports f p save ↔ ∀ x y, save x = save y → label f worlds p x = label f worlds p y := by
  rw [supports_iff]
  simp only [funext_iff (f := label f worlds _ _) (g := label f worlds _ _),label_iff]
  exact ⟨fun h x y eq i => congrFun (h x y eq) i,fun h x y eq => funext (h x y eq)⟩

/-- The direct implementation for each output position is the same
parent selection as on the raw data. It evaluates no response row. -/
theorem zero_overhead {m : Mask I} (ok : m ∈ p) (x y : I → X) :
    label f worlds p (mix m x y) = mix m (label f worlds p x) (label f worlds p y) := by
  funext i
  have h := congrFun (select f ok x y) i
  change _ = if m i then _ else _
  change _ = if m i then _ else _ at h
  split <;> rename_i e <;> rw [label_iff] <;> simpa [e] using h

/-- For a fixed plan, compile every output to one source address.
The direct read takes no intermediate exchange or observation. -/
theorem direct (tree : Plan p K) (rooms : K → I → X) (i : I) :
    label f worlds p (tree.eval rooms) i =
      label f worlds p (rooms (tree.origin i)) i := by
  induction tree with
  | leaf => rfl
  | exchange m ok l r hl hr =>
    rw [Plan.eval,zero_overhead f worlds ok,Plan.origin]
    cases e : m i <;> simp only [mix,e,Bool.false_eq_true,ite_false,ite_true,hl,hr]

variable [DecidableEq R]

def check (sites : Domain I) (p : List (Mask I)) (save : (I → X) → R) : Bool :=
  worlds.elems.all fun x => worlds.elems.all fun y =>
    decide (save x = save y) == false ||
    sites.elems.all fun i => label f worlds p x i == label f worlds p y i

theorem check_iff (sites : Domain I) (p : List (Mask I)) (save : (I → X) → R) :
    check f worlds sites p save = true ↔ Supports f p save := by
  rw [least f worlds]
  simp only [check,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_false_iff_not]
  constructor
  · intro h x y eq
    funext i
    exact ((h x (worlds.covers x) y (worlds.covers y)).resolve_left (fun ne => ne eq)) i (sites.covers i)
  · intro h x _ y _
    by_cases e : save x = save y
    · exact .inr (fun i _ => congrFun (h x y e) i)
    · exact .inl e
end Finite

end Koto.ReportExchange
