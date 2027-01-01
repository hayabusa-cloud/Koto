import Proof.Vane

/-! A reply carries only a sender and a final bit. The receiver can use
arbitrary private computation on the ordered mail it has received. -/
namespace Koto.DecisionMail
open Vane (Set Edge)
variable {E : Type}

abbrev Spec (E : Type) := Set E → Set E
abbrev Mail (E : Type) := List (E × Prop)
abbrev Rule (E : Type) := E → Prop → Mail E → Prop → Prop

def Routed (d : Edge E) (i : E) (m : Mail E) := ∀ a ∈ m, d i a.1
def Matches (v : Set E) (m : Mail E) := ∀ a ∈ m, v a.1 ↔ a.2
def Done (l : Mail E) (i : E) := ∃ y, (i,y) ∈ l

/-- The global log is proof state. Each local inbox is an arbitrary
ordered list of previously sent messages on the permitted wires. -/
inductive Run (d : Edge E) (r : Rule E) (b : Set E) : Mail E → Prop
  | start : Run d r b []
  | send {l m i y} : Run d r b l → ¬Done l i → Routed d i m →
      m ⊆ l → r i (b i) m y → Run d r b ((i,y)::l)

def Correct (f : Spec E) (d : Edge E) (r : Rule E) :=
  ∀ b l, Run d r b l → Matches (f b) l
def Complete (d : Edge E) (r : Rule E) :=
  ∀ b (xs : List E), ∃ l, Run d r b l ∧ ∀ i ∈ xs, Done l i
def Ranked (d : Edge E) (rank : E → Nat) :=
  ∀ i j, d i j → rank j < rank i

def decideBy (f : Spec E) : Rule E :=
  fun i x m y => ∀ b, (b i ↔ x) → Matches (f b) m → (f b i ↔ y)

/-- Inputs may use different certificates, even with infinite fan-in. -/
def FiniteEvidence (f : Spec E) (d : Edge E) :=
  ∀ b i, ∃ m, Routed d i m ∧ Matches (f b) m ∧ decideBy f i (b i) m (f b i)

variable {d : Edge E} {r : Rule E} {b : Set E} {l m : Mail E}
  {i : E} {x y : Prop} {rank : E → Nat} {f : Spec E}

theorem safe (f : Spec E) (d : Edge E) : Correct f d (decideBy f) := by
  intro b l h
  induction h with
  | start => simp [Matches]
  | send _ _ _ inc law ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl|t
    · exact law b Iff.rfl (fun a z => ih a (inc z))
    exact ih a t

/-- Strip later senders without needing to preserve their inputs.
This is where the strict order on channels is used. -/
theorem restrictRank (lower : Ranked d rank) (h : Run d r b l) (n : Nat) :
    Run d r b (l.filter fun a => rank a.1 < n) := by
  induction h with
  | start => exact .start
  | @send l m i y _ fresh wire inc law ih =>
    by_cases e : rank i < n
    · simp only [List.filter,decide_eq_true e]
      refine .send ih (fun ⟨z,t⟩ => fresh ⟨z,(List.mem_filter.mp t).1⟩) wire ?_ law
      exact fun a t => List.mem_filter.mpr ⟨inc t,decide_eq_true
        (Nat.lt_trans (lower _ _ (wire a t)) e)⟩
    simpa [e] using ih

theorem replay (lower : Ranked d rank) (ok : Correct f d r) (live : Complete d r)
    (wire : Routed d i m) (seen : Matches (f b) m) (out : r i (b i) m y) :
    f b i ↔ y := by
  obtain ⟨l,h,all⟩ := live b (m.map Prod.fst)
  have cut := restrictRank lower h (rank i)
  have inc : m ⊆ l.filter (fun a => rank a.1 < rank i) := by
    rintro ⟨j,z⟩ mem
    obtain ⟨q,t⟩ := all j (List.mem_map.mpr ⟨_,mem,rfl⟩)
    have same : q = z := propext ((ok b l h _ t).symm.trans (seen _ mem))
    exact List.mem_filter.mpr ⟨same ▸ t,decide_eq_true (lower i j (wire _ mem))⟩
  have fresh : ¬Done (l.filter fun a => rank a.1 < rank i) i := by
    rintro ⟨q,t⟩
    simp at t
  exact ok b _ (.send cut fresh wire inc out) _ List.mem_cons_self

/-- Even a history-sensitive rule cannot answer on an ambiguous view.
The construction permits a different complete run for each alternative. -/
theorem necessary (lower : Ranked d rank) (ok : Correct f d r) (live : Complete d r)
    (wire : Routed d i m) (out : r i x m y) : decideBy f i x m y := by
  intro b eq h
  exact replay lower ok live wire h ((propext eq).symm ▸ out)

theorem evidence (lower : Ranked d rank) (ok : Correct f d r) (live : Complete d r) :
    FiniteEvidence f d := by
  intro b i
  obtain ⟨l,h,all⟩ := live b [i]
  have done := all i List.mem_cons_self
  clear all
  induction h with
  | start => simp [Done] at done
  | @send l m j y h _ wire inc out ih =>
    by_cases eq : i = j
    · subst j
      have seen : Matches (f b) m := fun a t => ok b l h a (inc t)
      have law := necessary lower ok live wire out
      exact ⟨_,wire,seen,(propext (law b Iff.rfl seen)).symm ▸ law⟩
    obtain ⟨z,t⟩ := done
    exact ih ⟨z,(List.mem_cons.mp t).resolve_left fun e => eq (congrArg Prod.fst e)⟩

/-- Extension retains the actual prefix of outputs (newest first). -/
def CanFinish (d : Edge E) (r : Rule E) (b : Set E) (i : E) :=
  ∀ l, Run d r b l → ∃ z, Run d r b (z ++ l) ∧ Done (z ++ l) i

theorem together (h : Run d r b l) (xs : List E)
    (each : ∀ i ∈ xs, CanFinish d r b i) :
    ∃ z, Run d r b (z ++ l) ∧ ∀ i ∈ xs, Done (z ++ l) i := by
  induction xs with
  | nil => exact ⟨[],h,by simp⟩
  | cons i xs ih =>
    obtain ⟨z,g,a⟩ := ih fun j t => each j (List.mem_cons_of_mem _ t)
    obtain ⟨w,q,p⟩ := each i List.mem_cons_self _ g
    refine ⟨w ++ z,?_⟩
    rw [List.append_assoc]
    refine ⟨q,?_⟩
    intro j t
    rcases List.mem_cons.mp t with rfl|m
    · exact p
    obtain ⟨y,mem⟩ := a j m
    exact ⟨y,List.mem_append_right _ mem⟩

theorem supplied (s : Matches (f b) l) (a : Matches (f b) m)
    (h : ∀ i ∈ m.map Prod.fst, Done l i) : m ⊆ l := by
  rintro ⟨i,y⟩ t
  obtain ⟨z,k⟩ := h i (List.mem_map.mpr ⟨_,t,rfl⟩)
  have eq : z = y := propext ((s _ k).symm.trans (a _ t))
  exact eq ▸ k

theorem progress (lower : Ranked d rank) (c : FiniteEvidence f d) (b : Set E) (i : E) :
    CanFinish d (decideBy f) b i := by
  suffices ∀ n j, rank j < n → CanFinish d (decideBy f) b j from
    this (rank i + 1) i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ a => (Nat.not_lt_zero _ a).elim
  | succ n ih =>
    intro j lt l run
    obtain ⟨m,wire,a,law⟩ := c b j
    have each : ∀ k ∈ m.map Prod.fst, CanFinish d (decideBy f) b k := by
      intro k t
      obtain ⟨u,v,rfl⟩ := List.mem_map.mp t
      exact ih _ (Nat.lt_of_lt_of_le (lower j _ (wire u v)) (Nat.le_of_lt_succ lt))
    obtain ⟨z,g,h⟩ := together run _ each
    by_cases done : Done (z ++ l) j
    · exact ⟨z,g,done⟩
    exact ⟨(j,f b j)::z,.send g done wire (supplied (safe f d b _ g) a h) law,
      _,List.mem_cons_self⟩

theorem complete (lower : Ranked d rank) (c : FiniteEvidence f d) :
    Complete d (decideBy f) := by
  intro b xs
  obtain ⟨_,a,h⟩ := together (.start (b := b) (d := d) (r := decideBy f)) xs
    (fun i _ => progress lower c b i)
  exact ⟨_,a,h⟩

theorem synthesis (lower : Ranked d rank) :
    (∃ r, Correct f d r ∧ Complete d r) ↔ FiniteEvidence f d :=
  ⟨fun ⟨_,ok,live⟩ => evidence lower ok live,
   fun c => ⟨_,safe f d,complete lower c⟩⟩

/-- A local action is eventually serviced if all of its finite evidence
has been published and stays available. This includes channel service. -/
def Served (d : Edge E) (r : Rule E) (b : Set E) (logs : Nat → Mail E) :=
  ∀ i m y, Routed d i m → r i (b i) m y →
    (∃ n, ∀ t, n ≤ t → m ⊆ logs t) → ∃ n, Done (logs n) i

theorem eventual (lower : Ranked d rank) (c : FiniteEvidence f d)
    (logs : Nat → Mail E) (runs : ∀ t, Run d (decideBy f) b (logs t))
    (grows : ∀ t u, t ≤ u → logs t ⊆ logs u)
    (service : Served d (decideBy f) b logs) (i : E) : ∃ n, Done (logs n) i := by
  suffices ∀ k j, rank j < k → ∃ n, Done (logs n) j from
    this (rank i + 1) i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro j lt
    obtain ⟨m,wire,a,law⟩ := c b j
    apply service _ _ _ wire law
    have all : ∀ xs : List E, (∀ q ∈ xs, rank q < k) →
        ∃ n, ∀ t, n ≤ t → ∀ q ∈ xs, Done (logs t) q := by
      intro xs
      induction xs with
      | nil => exact fun _ => ⟨0,by simp⟩
      | cons q xs tail =>
        intro h
        obtain ⟨v,y,w⟩ := ih q (h _ List.mem_cons_self)
        obtain ⟨u,p⟩ := tail (fun j z => h j (List.mem_cons_of_mem _ z))
        refine ⟨max u v,fun t le j mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl|m'
        · exact ⟨_,grows v t (Nat.le_trans (Nat.le_max_right u v) le) w⟩
        exact p t (Nat.le_trans (Nat.le_max_left u v) le) _ m'
    obtain ⟨n,h⟩ := all (m.map Prod.fst) (by
      intro q mem
      obtain ⟨u,v,rfl⟩ := List.mem_map.mp mem
      exact Nat.lt_of_lt_of_le (lower _ _ (wire u v)) (Nat.le_of_lt_succ lt))
    exact ⟨n,fun t le => supplied (safe f d b _ (runs t)) a (h t le)⟩

end Koto.DecisionMail
