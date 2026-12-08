import Proof.BufferedCheck

/-! Finite evidence for every allocation of directed FIFO slots. -/
namespace Koto.Link.Buffered.Placement

structure Demand where
  route : Route
  slots : Nat
  deriving DecidableEq, Repr

abbrev Plan := List Demand
abbrev Below (a b : Capacity) := ∀ r, a r ≤ b r

/-- Unmentioned routes need no slots. Repeated requirements take their maximum. -/
def assigned : Plan → Capacity
  | [], _ => 0
  | d :: rest, r => if r = d.route then max d.slots (assigned rest r) else assigned rest r

def Meets (cap : Capacity) (p : Plan) : Prop := ∀ d ∈ p, d.slots ≤ cap d.route
def Hits (cap : Capacity) (clause : List Demand) : Prop := ∃ d ∈ clause, d.slots ≤ cap d.route
def Satisfies (cap : Capacity) (clauses : List (List Demand)) : Prop :=
  ∀ c ∈ clauses, Hits cap c

theorem assigned_le (p : Plan) (b : Capacity) : Below (assigned p) b ↔ Meets b p := by
  induction p with
  | nil => simp [Below, assigned, Meets]
  | cons d rest ih =>
    simp only [Meets, List.forall_mem_cons] at ih ⊢
    constructor
    · intro le
      have atRoute := le d.route
      simp [assigned] at atRoute
      refine ⟨by omega, ih.mp (fun r => ?_)⟩
      by_cases same : r = d.route
      · subst r; omega
      · simpa [assigned, same] using le r
    · rintro ⟨slots, more⟩ r
      have bound := ih.mpr more r
      by_cases same : r = d.route
      · subst r; simp only [assigned, ite_true]; omega
      · simpa [assigned, same] using bound

private theorem meets_mono {a b : Capacity} (le : Below a b) {p} (fits : Meets a p) : Meets b p :=
  fun d mem => Nat.le_trans (fits d mem) (le d.route)

theorem return_mono {a b} {s : Room n} (le : Below a b) :
    CanReturn a s → CanReturn b s := by
  rintro ⟨h,f,run,returns,clear⟩
  exact ⟨h,f,run_enlarge run le,returns,clear⟩

/-- The only capacity changes that can enable a new turn at this stopped
    state are sends that now have room for one more actual payload. -/
def demandsAt (old : Capacity) (s : Room n) : List Demand :=
  (List.finRange n).filterMap fun i =>
    match (s.roles i).offer with
    | some (.send peer _) =>
      let r : Route := (i, peer)
      let depth := (s.queues r).length
      if old r ≤ depth then some ⟨r, depth + 1⟩ else none
    | _ => none

/-- Even a capacity which shrinks other queues and cannot reach this cut
    must meet one of its demands to finish. The pointwise maximum lets both
    histories run in a single room with a unique maximal result. -/
theorem stall_requires {old next} {s t : Room n} {w}
    (run : Run old s w t) (stopped : Stopped old t)
    (unfinished : ¬ ((∀ i, (t.roles i).returned = true) ∧ t.queues = empty))
    (success : CanReturn next s) : Hits next (demandsAt old t) := by
  apply Classical.byContradiction
  intro miss
  let both : Capacity := fun r => max (old r) (next r)
  have still : Stopped both t := by
    intro e u step
    apply stopped e u
    apply step.change
    cases e with
    | localAction | recv => trivial
    | send a b v =>
      let i : Fin n := ⟨a, (Turn.send a b v).actor_lt step.legal⟩
      have offer : (t.roles i).offer = some (.send b v) := offer_of_tick step.active
      change (t.queues (a,b)).length < old (a,b)
      by_cases space : (t.queues (a,b)).length < old (a,b)
      · exact space
      · have full := Nat.le_of_not_gt space
        have room : (t.queues (a,b)).length < max (old (a,b)) (next (a,b)) := step.permit
        have mem : (⟨(a,b), (t.queues (a,b)).length + 1⟩ : Demand) ∈ demandsAt old t := by
          apply List.mem_filterMap.mpr
          exact ⟨i, List.mem_finRange i, by simp [offer, i, full]⟩
        exact (miss ⟨_, mem, by dsimp; omega⟩).elim
  obtain ⟨h,f,other,ret,clear⟩ := success
  have eq := (maximal_result (run_enlarge run (fun r => Nat.le_max_left _ (next r))) still
    (run_enlarge other (fun r => Nat.le_max_right (old r) _)) (stopped_of_returns ret)).1
  exact unfinished (eq ▸ And.intro ret clear)

/-- Once a layout can finish, every stopped execution in that layout agrees
    with a completed reference, including each role's ordered payloads. -/
theorem same_result {a b} {s f t : Room n} (ref : Run a s w f)
    (returned : ∀ i, (f.roles i).returned = true) (possible : CanReturn b s)
    (run : Run b s h t) (stopped : Stopped b t) :
    t = f ∧ ∀ i : Fin n, localWord i h = localWord i w := by
  obtain ⟨z,u,other,ret,_⟩ := possible
  obtain ⟨rfl, first⟩ := maximal_result run stopped other (stopped_of_returns ret)
  let both : Capacity := fun r => max (a r) (b r)
  have oldRun : Run both s w f := run_enlarge ref (fun r => Nat.le_max_left ..)
  have newRun : Run both s z t := run_enlarge other (fun r => Nat.le_max_right ..)
  obtain ⟨eq, last⟩ := maximal_result newRun (stopped_of_returns ret) oldRun (stopped_of_returns returned)
  exact ⟨eq, fun i => (first i).trans (last i)⟩

def fitsPlan (cap : Capacity) (p : Plan) : Bool := p.all (fun d => decide (d.slots ≤ cap d.route))

private theorem fits_iff {cap p} : fitsPlan cap p = true ↔ Meets cap p := by
  simp [fitsPlan, Meets]

/-- Branch on one witness for each necessary clause. A branch closes
    immediately when the accumulated demands already contain a working plan. -/
def covered (plans : List Plan) (known : Plan) : List (List Demand) → Bool
  | [] => plans.any (fitsPlan (assigned known))
  | c :: cs => plans.any (fitsPlan (assigned known)) ||
      c.all (fun d => covered plans (d :: known) cs)

theorem covered_iff (plans : List Plan) (known : Plan) (clauses : List (List Demand)) :
    covered plans known clauses = true ↔ ∀ b, Meets b known → Satisfies b clauses →
      ∃ p ∈ plans, Meets b p := by
  have yes {k : Plan} (h : plans.any (fitsPlan (assigned k)) = true) {b}
      (inputs : Meets b k) : ∃ p ∈ plans, Meets b p := by
    obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp h
    exact ⟨p,mem,meets_mono ((assigned_le ..).mpr inputs) (fits_iff.mp ok)⟩
  induction clauses generalizing known with
  | nil =>
    constructor
    · exact fun ok _ inputs _ => yes ok inputs
    · intro h
      obtain ⟨p,mem,fit⟩ := h (assigned known)
        ((assigned_le ..).mp (fun _ => Nat.le_refl _)) (by simp [Satisfies])
      exact List.any_eq_true.mpr ⟨p,mem,fits_iff.mpr fit⟩
  | cons c cs ih =>
    simp only [covered, Bool.or_eq_true, List.all_eq_true]
    constructor
    · rintro (done_ | more) b inputs tests
      · exact yes done_ inputs
      · obtain ⟨d,mem,bound⟩ := tests c (by simp)
        exact (ih _).mp (more d mem) b (by simpa [Meets] using And.intro bound inputs)
          (fun x hx => tests x (by simp [hx]))
    · intro h
      right
      intro d mem
      apply (ih _).mpr
      intro b inputs tests
      obtain ⟨bound,rest⟩ := List.forall_mem_cons.mp inputs
      apply h b rest
      exact List.forall_mem_cons.mpr ⟨⟨d,mem,bound⟩, tests⟩

/-- Finite checked successes and stalled cuts characterize completion at every
    natural capacity, including assignments to routes absent from the input. -/
theorem placements_iff {s : Room n} {plans clauses}
    (works : ∀ p ∈ plans, CanReturn (assigned p) s)
    (needed : ∀ b, CanReturn b s → Satisfies b clauses)
    (cover : covered plans [] clauses = true) (b : Capacity) :
    CanReturn b s ↔ ∃ p ∈ plans, Meets b p := by
  constructor
  · exact fun run => (covered_iff ..).mp cover b (by simp [Meets]) (needed b run)
  · rintro ⟨p,mem,fit⟩
    exact return_mono ((assigned_le ..).mpr fit) (works p mem)

def irredundant (plans : List Plan) : Bool :=
  decide plans.Nodup && plans.all fun p =>
    plans.all fun q => decide (p = q) || !(fitsPlan (assigned p) q)

def Minimal (s : Room n) (b : Capacity) : Prop :=
  CanReturn b s ∧ ∀ a, CanReturn a s → Below a b → a = b

theorem minimal_iff {s : Room n} {plans : List Plan}
    (exact_ : ∀ b, CanReturn b s ↔ ∃ p ∈ plans, Meets b p)
    (unique : irredundant plans = true) (b : Capacity) :
    Minimal s b ↔ ∃ p ∈ plans, b = assigned p := by
  have separate {p q} (hp : p ∈ plans) (hq : q ∈ plans)
      (fits : Meets (assigned p) q) : p = q := by
    have pairs := (Bool.and_eq_true_iff.mp unique).2
    have pair := List.all_eq_true.mp (List.all_eq_true.mp pairs p hp) q hq
    simpa [fits_iff.mpr fits] using pair
  have returns {p} (mem : p ∈ plans) := (exact_ (assigned p)).mpr
    ⟨p,mem,(assigned_le ..).mp (fun _ => Nat.le_refl _)⟩
  constructor
  · rintro ⟨works,smallest⟩
    obtain ⟨p,mem,fit⟩ := (exact_ b).mp works
    exact ⟨p,mem,(smallest _ (returns mem) ((assigned_le ..).mpr fit)).symm⟩
  · rintro ⟨p,mem,rfl⟩
    refine ⟨returns mem, ?_⟩
    intro a works le
    obtain ⟨q,hq,fit⟩ := (exact_ a).mp works
    cases separate mem hq (meets_mono le fit)
    exact funext (fun r => Nat.le_antisymm (le r) ((assigned_le ..).mpr fit r))

/-- Any monotone price can be minimized on the same finite list. -/
theorem budget_iff {s : Room n} {plans : List Plan}
    (exact_ : ∀ b, CanReturn b s ↔ ∃ p ∈ plans, Meets b p)
    (price : Capacity → Nat) (mono : ∀ a b, Below a b → price a ≤ price b) (budget : Nat) :
    (∃ b, CanReturn b s ∧ price b ≤ budget) ↔ ∃ p ∈ plans, price (assigned p) ≤ budget := by
  constructor
  · rintro ⟨b,works,cost⟩
    obtain ⟨p,mem,fit⟩ := (exact_ b).mp works
    exact ⟨p,mem,Nat.le_trans (mono _ _ ((assigned_le ..).mpr fit)) cost⟩
  · rintro ⟨p,mem,cost⟩
    exact ⟨_,(exact_ (assigned p)).mpr ⟨p,mem,(assigned_le ..).mp (fun _ => Nat.le_refl _)⟩,cost⟩

end Koto.Link.Buffered.Placement
