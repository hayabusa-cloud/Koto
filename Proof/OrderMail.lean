import Init

/-! An unknown boundary between stale and current FIFO traffic. Lists
are newest first. Neither the cut nor an end marker is an observation. -/
namespace Koto.OrderMail

variable {E W X Y : Type}

abbrev Mail (E : Type) := List (E × Prop)

structure Plan (E : Type) where
  sub : E → Prop
  fresh : E → Prop
  before : E → E → Prop

def Has (m : Mail E) (i : E) := ∃ v, (i,v) ∈ m

inductive Run (p : Plan E) (b : E → Prop) : Mail E → Prop
  | nil : Run p b []
  | push {i l} : Run p b l → p.sub i → ¬Has l i →
      (∀ j, p.before j i → Has l j) → Run p b ((i,b i)::l)

def Old (p : Plan E) (m : Mail E) := ∀ i, Has m i → ¬p.fresh i

def Wire (p : Plan E) (b : E → Prop) (m : Mail E) :=
  ∃ l r, m = l ++ r ∧ Run p b l ∧ Old p r

/-- Every prefix from the newest end containing j also contains i. -/
def Newer (m : Mail E) (i j : E) :=
  ∀ a t, m = a ++ t → Has a j → Has a i

inductive Must (p : Plan E) (m : Mail E) : E → Prop
  | seed {i} : p.fresh i → Has m i → Must p m i
  | pred {i j} : p.before i j → Must p m j → Must p m i
  | later {i j} : Newer m i j → Must p m j → Must p m i

open scoped Classical in
noncomputable def latest (m : Mail E) (i : E) : Prop :=
  match m with
  | [] => False
  | (j,v)::l => if i = j then v else latest l i

variable {p : Plan E} {m l r : Mail E} {b c : E → Prop} {i j : E}

@[simp] private theorem empty : ¬Has ([] : Mail E) i := by simp [Has]

private theorem cons {v : Prop} : Has ((j,v)::l) i ↔ i = j ∨ Has l i := by
  simp only [Has,List.mem_cons,Prod.mk.injEq,exists_or]
  exact or_congr ⟨fun ⟨_,e,_⟩ => e,fun h => ⟨_,h,rfl⟩⟩ Iff.rfl

private theorem join : Has (l ++ r) i ↔ Has l i ∨ Has r i := by
  simp [Has, exists_or]

private theorem scope (s : Run p b l) (h : Has l i) : p.sub i := by
  induction s with
  | nil => exact (empty h).elim
  | push _ a _ _ ih => exact (cons.mp h).elim (fun e => e.symm ▸ a) ih

private theorem past (s : Run p b l) (e : p.before i j) (h : Has l j) : Has l i := by
  induction s with
  | nil => exact (empty h).elim
  | push _ _ _ a ih =>
    apply cons.mpr
    right
    rcases cons.mp h with rfl|t
    · exact a i e
    exact ih t

theorem forced (s : Run p b l) (o : Old p r) (h : Must p (l ++ r) i) : Has l i := by
  induction h with
  | seed a m => exact (join.mp m).resolve_right (fun t => o _ t a)
  | pred e _ ih => exact past s e ih
  | later e _ ih => exact e l r rfl ih

theorem read (s : Run p b l) (h : Has l i) : latest (l ++ r) i ↔ b i := by
  induction s with
  | nil => exact (empty h).elim
  | @push j l _ _ _ _ ih =>
    by_cases e : i = j
    · simp [latest,e]
    simpa [latest,e] using ih ((cons.mp h).resolve_left e)

private theorem head {v : Prop} : Newer ((i,v)::l) i j := by
  rintro (_|⟨⟨k,w⟩,a⟩) t eq h
  · exact (empty h).elim
  cases eq
  exact cons.mpr (.inl rfl)

private theorem liftNewer {k : E} {v : Prop} (e : Newer l i j) (ne : j ≠ k) :
    Newer ((k,v)::l) i j := by
  rintro (_|⟨⟨x,w⟩,a⟩) t eq h
  · exact (empty h).elim
  obtain ⟨eq',eq''⟩ := List.cons.inj eq
  cases eq'
  exact cons.mpr (.inr (e a t eq'' ((cons.mp h).resolve_left ne)))

theorem ordered (s : Run p b l) (e : p.before i j) (h : Has l j) :
    Newer (l ++ r) j i := by
  induction s with
  | nil => exact (empty h).elim
  | @push k l t _ no _ ih =>
    rcases cons.mp h with rfl|a
    · exact head
    exact liftNewer (ih a) (fun eq => no (eq ▸ past t e a))

/-- One cut works simultaneously for every bit outside the closure. -/
private theorem shrink {d : E → Prop} (s : Run p b l)
    (down : ∀ i j, p.before i j → d j → d i)
    (up : ∀ i j, Has l j → d j → Newer (l ++ r) i j → d i)
    (same : ∀ i, d i → (b i ↔ c i)) :
    ∃ a t, l = a ++ t ∧ Run p c a ∧ (∀ j, Has t j → ¬d j) := by
  induction s with
  | nil => exact ⟨[],[],rfl,.nil,by simp⟩
  | @push k l s sub no pre ih =>
    by_cases dk : d k
    · obtain ⟨a,t,eq,v,out⟩ := ih (fun i j h y n =>
        up i j (cons.mpr (.inr h)) y (liftNewer n (fun e => no (e ▸ h))))
      subst l
      refine ⟨(k,c k)::a,t,by simp [propext (same k dk)],.push v sub ?_ ?_,out⟩
      · exact fun h => no (join.mpr (.inl h))
      exact fun i e => (join.mp (pre i e)).resolve_right (fun u => out i u (down i k e dk))
    refine ⟨[],_,rfl,.nil,?_⟩
    exact fun j h dj => dk (up k j h dj head)

/-- Exact knowledge at any prefix. The payload of every unforced
sender can be varied jointly, including under an external source law. -/
theorem explanations (w : Wire p b m) :
    Wire p c m ↔ ∀ i, Must p m i → (latest m i ↔ c i) := by
  constructor
  · rintro ⟨l,r,rfl,s,o⟩ i a
    exact read s (forced s o a)
  intro h
  obtain ⟨l,r,rfl,s,o⟩ := w
  obtain ⟨a,t,eq,v,out⟩ := shrink (c := c) (d := Must p (l ++ r)) (r := r) s
    (fun _ _ e z => .pred e z) (fun _ _ _ z e => .later e z)
    (fun i z => (read s (forced s o z)).symm.trans (h i z))
  refine ⟨a,t ++ r,by rw [eq,List.append_assoc],v,?_⟩
  intro i x f
  rcases join.mp x with y|y
  · exact out i y (.seed f (join.mpr (.inl (eq.symm ▸ (join.mpr (.inr y))))))
  exact o i y f

/-- Connectivity in the undirected graph on subscriptions. -/
inductive Reach (p : Plan E) : E → Prop
  | root {i : E} : p.sub i → p.fresh i → Reach p i
  | step {i j : E} : Reach p i → p.sub j → (p.before i j ∨ p.before j i) → Reach p j

theorem subscribed (h : Reach p i) : p.sub i := by
  cases h with
  | root a _ | step _ a _ => exact a

/-- Characterization without paths, useful for proving placement lower bounds. -/
theorem cut (p : Plan E) (i : E) : Reach p i ↔
    ∀ d : E → Prop, d i → (∀ j k, d j → p.sub j → p.sub k →
      p.before j k ∨ p.before k j → d k) → ∃ j, d j ∧ p.sub j ∧ p.fresh j := by
  constructor
  · intro h d mem closed
    induction h with
    | root sub f => exact ⟨_,mem,sub,f⟩
    | step r sub e ih => exact ih (closed _ _ mem sub (subscribed r) e.symm)
  intro h
  apply Classical.byContradiction
  intro no
  obtain ⟨j,out,sub,f⟩ := h (fun k => ¬Reach p k) no
    (fun _ _ a x _ e y => a (.step y x e.symm))
  exact out (.root sub f)

def Covers (l : Mail E) (xs : List E) := ∀ i ∈ xs, Has l i
def From (s : E → Prop) (xs : List E) := ∀ i ∈ xs, s i
def Feasible (p : Plan E) := ∀ b xs, From p.sub xs → ∃ l, Run p b l ∧ Covers l xs

private theorem combine {d : E → Prop} {xs ys : List E}
    (a : From d xs) (b : From d ys) : From d (xs ++ ys) :=
  fun i h => (List.mem_append.mp h).elim (a i) (b i)

theorem support (h : Reach p i) :
    ∃ xs, From p.sub xs ∧ ∀ b l r, Run p b l → Covers l xs → Must p (l ++ r) i := by
  induction h with
  | @root k x f =>
    refine ⟨[k],by simpa [From] using x,?_⟩
    exact fun _ _ _ _ all => .seed f (join.mpr (.inl (all _ (by simp))))
  | @step j k _ sub e ih =>
    obtain ⟨xs,a,h⟩ := ih
    refine ⟨k::xs,fun i t => (List.mem_cons.mp t).elim (fun eq => eq.symm ▸ sub) (a i),?_⟩
    intro b l r s all
    have known := h b l r s (fun i t => all i (List.mem_cons_of_mem _ t))
    rcases e with e|e
    · exact .later (ordered s e (all k (by simp))) known
    exact .pred e known

theorem finiteSupport {xs : List E} (h : From (Reach p) xs) :
    ∃ ys, From p.sub ys ∧ ∀ b l r, Run p b l → Covers l ys → From (Must p (l ++ r)) xs := by
  induction xs with
  | nil => exact ⟨[],by simp [From],by simp [From]⟩
  | cons k xs ih =>
    obtain ⟨a,x,u⟩ := support (h k (by simp))
    obtain ⟨t,y,v⟩ := ih (fun i z => h i (List.mem_cons_of_mem _ z))
    refine ⟨a ++ t,combine x y,?_⟩
    intro b l r s all i z
    rcases List.mem_cons.mp z with rfl|w
    · exact u b l r s (fun j m => all j (List.mem_append_left _ m))
    exact v b l r s (fun j m => all j (List.mem_append_right _ m)) i w

private theorem selectRun (d : E → Prop) (s : Run p b l)
    (closed : ∀ i j, p.sub i → p.sub j → p.before i j → d j → d i) :
    ∃ t, Run p b t ∧ ∀ i, Has t i ↔ Has l i ∧ d i := by
  induction s with
  | nil => exact ⟨[],.nil,by simp⟩
  | @push k l s sub no pre ih =>
    obtain ⟨t,u,h⟩ := ih
    by_cases e : d k
    · refine ⟨(k,b k)::t,.push u sub (fun y => no ((h k).mp y).1) ?_,?_⟩
      · exact fun i z => (h i).mpr ⟨pre i z,closed i k (scope s (pre i z)) sub z e⟩
      intro i
      by_cases eq : i = k
      · simp [cons,eq,e]
      simp [cons,eq,h]
    refine ⟨t,u,?_⟩
    intro i
    by_cases eq : i = k
    · simp [cons,eq,e,h]
    simp [cons,eq,h]

private theorem appendRun (s : Run p b l) (t : Run p b r)
    (dis : ∀ i, Has l i → ¬Has r i) : Run p b (l ++ r) := by
  induction s with
  | nil => exact t
  | push _ sub no pre ih =>
    exact .push (ih (fun i h => dis i (cons.mpr (.inr h)))) sub
      (fun h => (join.mp h).elim no (dis _ (cons.mpr (.inl rfl))))
      (fun i e => join.mpr (.inl (pre i e)))

/-- Put every unrooted component first in time. This is still a legal
execution, but an alternative execution can explain the entire part as old. -/
theorem obscure (s : Run p b l) :
    ∃ a t, Run p b (a ++ t) ∧ (∀ i, Has l i → Has (a ++ t) i) ∧
      Run p b a ∧ Old p t ∧ ∀ i, Has a i → Reach p i := by
  obtain ⟨a,u,x⟩ := selectRun (Reach p) s (fun _ _ sub _ e h => .step h sub (.inr e))
  obtain ⟨t,v,y⟩ := selectRun (fun i => ¬Reach p i) s
    (fun _ _ _ sub e h z => h (.step z sub (.inl e)))
  refine ⟨a,t,appendRun u v (fun i h g => ((y i).mp g).2 ((x i).mp h).2),?_,u,?_,
    fun i h => ((x i).mp h).2⟩
  · intro i z
    exact join.mpr ((Classical.em (Reach p i)).imp
      (fun h => (x i).mpr ⟨z,h⟩) (fun h => (y i).mpr ⟨z,h⟩))
  exact fun i h f => ((y i).mp h).2 (.root (scope v h) f)

abbrev Rule (E X Y : Type) := X → Mail E → Y → Prop
abbrev Law (W Y : Type) := W → Y → Prop

structure Input (E W X : Type) where
  view : W → X
  bits : W → E → Prop

variable {d : Input E W X} {f g : Law W Y} {rule : Rule E X Y}

/-- A rule may withhold an answer. Once a finite set of senders has
arrived it must offer the specified answer under every schedule. -/
structure Fits (p : Plan E) (d : Input E W X) (f : Law W Y) (rule : Rule E X Y) : Prop where
  safe : ∀ w m y, Wire p (d.bits w) m → rule (d.view w) m y → f w y
  service : ∀ w y, f w y → ∃ xs, From p.sub xs ∧ ∀ l r, Run p (d.bits w) l →
    Covers l xs → Old p r → rule (d.view w) (l ++ r) y

def Evidence (p : Plan E) (d : Input E W X) (f : Law W Y) :=
  ∀ w y, f w y → ∃ xs, From (Reach p) xs ∧
    ∀ u, d.view u = d.view w → (∀ i ∈ xs, d.bits u i ↔ d.bits w i) → f u y

def permit (p : Plan E) (d : Input E W X) (f : Law W Y) : Rule E X Y :=
  fun x m y => ∀ u, d.view u = x →
    (∀ i, Must p m i → (latest m i ↔ d.bits u i)) → f u y

theorem greatest (a : Fits p d f rule) {w : W} {y : Y} (v : Wire p (d.bits w) m)
    (ok : rule (d.view w) m y) : permit p d f (d.view w) m y :=
  fun u eq h => a.safe u m y ((explanations v).mpr h) (eq.symm ▸ ok)

theorem realize (h : Evidence p d f) : Fits p d f (permit p d f) where
  safe := fun w _ _ v act => act w rfl ((explanations v).mp v)
  service := by
    intro w y z
    obtain ⟨xs,sub,law⟩ := h w y z
    obtain ⟨ys,ok,all⟩ := finiteSupport sub
    refine ⟨ys,ok,?_⟩
    intro l r s t old u eq a
    apply law u eq
    intro i e
    have k := all _ l r s t i e
    exact (a i k).symm.trans (read s (forced s old k))

theorem necessary (live : Feasible p) (a : Fits p d f rule) : Evidence p d f := by
  intro w y z
  obtain ⟨xs,sub,all⟩ := a.service w y z
  obtain ⟨l,s,ok⟩ := live (d.bits w) xs sub
  obtain ⟨m,t,both,inc,v,o,re⟩ := obscure s
  have yes := all _ [] both (fun i e => inc i (ok i e)) (by simp [Old])
  rw [List.append_nil] at yes
  refine ⟨m.map Prod.fst,?_,?_⟩
  · intro i e
    obtain ⟨⟨j,x⟩,mem,rfl⟩ := List.mem_map.mp e
    exact re j ⟨x,mem⟩
  intro u eq same
  have obs : Wire p (d.bits w) (m ++ t) := ⟨_,_,rfl,v,o⟩
  apply a.safe u _ y _ (eq.symm ▸ yes : rule (d.view u) (m ++ t) y)
  apply (explanations obs).mpr
  intro i h
  have known := forced v o h
  obtain ⟨x,mem⟩ := known
  exact (read v ⟨x,mem⟩).trans (same i (List.mem_map.mpr ⟨_,mem,rfl⟩)).symm

theorem synthesis (live : Feasible p) :
    (∃ rule, Fits p d f rule) ↔ Evidence p d f :=
  ⟨fun ⟨_,a⟩ => necessary live a,fun h => ⟨_,realize h⟩⟩

theorem meet (a : Evidence p d f) (b : Evidence p d g) :
    Evidence p d (fun w y => f w y ∧ g w y) := by
  intro w y h
  obtain ⟨xs,x,s⟩ := a w y h.1
  obtain ⟨ys,t,r⟩ := b w y h.2
  exact ⟨xs ++ ys,combine x t,fun u eq ok =>
    ⟨s u eq (fun i z => ok i (List.mem_append_left _ z)),
     r u eq (fun i z => ok i (List.mem_append_right _ z))⟩⟩

/-- If the new plan keeps reachability, every previously implementable
law remains implementable, even with entirely different edges and roots. -/
theorem migrate {q : Plan E} (live : Feasible p) (a : Fits p d f rule)
    (inc : ∀ i, Reach p i → Reach q i) : Fits q d f (permit q d f) := by
  apply realize
  intro w y h
  obtain ⟨xs,sub,z⟩ := necessary live a w y h
  exact ⟨xs,fun i e => inc i (sub i e),z⟩

/-- Universal migration is equivalent to preserving the rooted region.
For the converse it suffices to test single-coordinate reads. -/
theorem migration_iff {q : Plan E} (a : Feasible p) (b : Feasible q) :
    (∀ (d : Input E (E → Prop) Unit) (f : Law (E → Prop) Prop),
      (∃ r, Fits p d f r) → ∃ r, Fits q d f r) ↔ (∀ i, Reach p i → Reach q i) := by
  constructor
  · intro tr i h
    let obs : Input E (E → Prop) Unit := ⟨fun _ => (),id⟩
    let test : Law (E → Prop) Prop := fun w y => w i ↔ y
    have good : Evidence p obs test := by
      intro w y z
      exact ⟨[i],by simpa [From] using h,fun _ _ eq => (eq i (by simp)).trans z⟩
    obtain ⟨xs,sub,k⟩ := (synthesis b).mp (tr obs test ⟨_,realize good⟩)
      (fun _ => True) True Iff.rfl
    apply Classical.byContradiction
    intro no
    have got : (i ≠ i) ↔ True := k (fun j => j ≠ i) rfl (fun j e =>
      ⟨fun _ => trivial,fun _ eq => no (eq ▸ sub j e)⟩)
    exact got.mpr trivial rfl
  rintro inc d f ⟨r,ok⟩
  exact ⟨_,migrate a ok inc⟩

end Koto.OrderMail
