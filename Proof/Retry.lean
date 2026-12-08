import Proof.RelocationTable

/-! A logical key identifies one deterministic operation, including its input.
    Durable state and the first answer are observable. Crashes can occur on
    either side of one atomic publication of that state. -/
namespace Koto.Retry

variable {K S A : Type}

abbrev Op (K S A : Type) := K → S → S × A

def run (op : Op K S A) : List K → S → S × List A
  | [], s => (s, [])
  | k::ks, s =>
    let first := op k s
    let rest := run op ks first.1
    (rest.1, first.2 :: rest.2)

def cached [DecidableEq K] (op : Op K S A) : Op K (S × (K → Option A)) A := fun k (s, log) =>
  match log k with
  | some a => ((s, log), a)
  | none =>
    let (next, a) := op k s
    ((next, fun j => if j = k then some a else log j), a)

def Agrees [DecidableEq K] (op : Op K S A) (s : S) (keys : List K) :=
  let ref := run (cached op) keys (s, fun _ => none)
  run op keys s = (ref.1.1, ref.2)

/-- One operation can answer its original request using the surviving state alone. -/
def Settled (op : Op K S A) (k : K) (a : A) (s : S) := op k s = (s, a)

structure Laws (op : Op K S A) : Prop where
  first : ∀ k s, Settled op k (op k s).2 (op k s).1
  later : ∀ k a s j, Settled op k a s → Settled op k a (op j s).1

theorem survives (h : Laws op) (done : Settled op k a s) (keys : List K) :
    Settled op k a (run op keys s).1 := by
  induction keys generalizing s with
  | nil => exact done
  | cons j js ih => exact ih (h.later k a s j done)

private theorem simulate [DecidableEq K] (h : Laws op) (keys : List K) (s : S) (log : K → Option A)
    (valid : ∀ k a, log k = some a → Settled op k a s) :
    let ref := run (cached op) keys (s, log)
    run op keys s = (ref.1.1, ref.2) := by
  induction keys generalizing s log with
  | nil => rfl
  | cons k ks ih =>
    cases seen : log k with
    | some a =>
      have unchanged := valid k a seen
      unfold Settled at unchanged
      simp only [run,cached,seen]
      rw [unchanged]
      exact congrArg (fun r : S × List A => (r.1, a :: r.2)) (ih s log valid)
    | none =>
      generalize result : op k s = pair
      obtain ⟨z,a⟩ := pair
      let next := fun j => if j = k then some a else log j
      have ok (j : K) (v : A) (stored : next j = some v) : Settled op j v z := by
        by_cases eq : j = k
        · subst j; simp [next] at stored; subst v
          simpa only [result] using h.first k s
        · have old : log j = some v := by simpa [next,eq] using stored
          simpa only [result] using h.later j v s k (valid j v old)
      have tail := congrArg (fun r : S × List A => (r.1, a :: r.2)) (ih z next ok)
      simpa only [run,cached,seen,result,next] using tail

theorem full [DecidableEq K] (h : Laws op) (s : S) (keys : List K) : Agrees op s keys :=
  simulate h keys s (fun _ => none) (by simp)

/-- Across all admitted starting states, a two-delivery retry and an intervening
    single delivery suffice to characterize arbitrary histories, including outputs. -/
theorem short_iff [DecidableEq K] (op : Op K S A) :
    (∀ s k, Agrees op s [k,k]) ∧ (∀ s k j, Agrees op s [k,j,k]) ↔ Laws op := by
  constructor
  · rintro ⟨two,three⟩
    constructor
    · intro k s
      have test := two s k
      simp [Agrees,run,cached] at test
      exact Prod.ext test.1 test.2
    · intro k a s j done
      unfold Settled at done ⊢
      by_cases eq : j = k
      · subst j; rw [done]; exact done
      · have test := three s k j
        simp [Agrees,run,cached,done,eq,Ne.symm eq] at test
        exact Prod.ext test.1 test.2
  · intro h; exact ⟨fun s k => full h s [k,k], fun s k j => full h s [k,j,k]⟩

theorem exact [DecidableEq K] (op : Op K S A) :
    (∀ s keys, Agrees op s keys) ↔ Laws op :=
  ⟨fun all => (short_iff op).mp ⟨fun s k => all s [k,k], fun s k j => all s [k,j,k]⟩, full⟩

/-- One module's operations preserve the first answers already settled by another. -/
def Preserves (left : Op K S A) (right : Op J S A) :=
  ∀ k a s j, Settled left k a s → Settled left k a (right j s).1

def combine (left : Op K S A) (right : Op J S A) : Op (Sum K J) S A :=
  Sum.elim left right

theorem composition (left : Op K S A) (right : Op J S A) :
    Laws (combine left right) ↔
      Laws left ∧ Laws right ∧ Preserves left right ∧ Preserves right left := by
  constructor
  · intro h
    exact ⟨⟨fun k s => h.first (.inl k) s, fun k a s j => h.later (.inl k) a s (.inl j)⟩,
      ⟨fun k s => h.first (.inr k) s, fun k a s j => h.later (.inr k) a s (.inr j)⟩,
      fun k a s j => h.later (.inl k) a s (.inr j), fun k a s j => h.later (.inr k) a s (.inl j)⟩
  · rintro ⟨l,r,lr,rl⟩
    constructor
    · intro k s; cases k with | inl k => exact l.first k s | inr k => exact r.first k s
    · intro k a s j
      cases k with
      | inl k => cases j with | inl j => exact l.later k a s j | inr j => exact lr k a s j
      | inr k => cases j with | inl j => exact rl k a s j | inr j => exact r.later k a s j

/-- Finite installation check. A rejected trial records the starting durable
    state and the exact deliveries that distinguish the two executions. -/
def trials (states : List S) (keys : List K) : List (S × List K) :=
  states.flatMap fun s => keys.flatMap fun k => (s,[k,k]) :: keys.map (fun j => (s,[k,j,k]))

instance [DecidableEq K] [DecidableEq S] [DecidableEq A] (op : Op K S A) (s : S) (ks : List K) :
    Decidable (Agrees op s ks) := inferInstanceAs (Decidable (_ = _))

def counterexample [DecidableEq K] [DecidableEq S] [DecidableEq A]
    (states : List S) (keys : List K) (op : Op K S A) : Option (S × List K) :=
  (trials states keys).find? (fun (s,ks) => decide (¬Agrees op s ks))

theorem witness [DecidableEq K] [DecidableEq S] [DecidableEq A] {op : Op K S A}
    {states : List S} {keys : List K} {x : S × List K}
    (found : counterexample states keys op = some x) :
    x ∈ trials states keys ∧ ¬Agrees op x.1 x.2 := by
  have fails := List.find?_some (p := fun t : S × List K => decide (¬Agrees op t.1 t.2)) found
  exact ⟨List.mem_of_find?_eq_some found, of_decide_eq_true fails⟩

theorem install [DecidableEq K] [DecidableEq S] [DecidableEq A] (op : Op K S A)
    (states : List S) (keys : List K) (allS : ∀ s, s ∈ states) (allK : ∀ k, k ∈ keys) :
    counterexample states keys op = none ↔ ∀ s ks, Agrees op s ks := by
  simp only [counterexample,List.find?_eq_none]
  constructor
  · intro pass
    apply full
    apply (short_iff op).mp
    constructor
    · intro s k
      have hit : (s,[k,k]) ∈ trials states keys := by
        exact List.mem_flatMap.mpr ⟨s,allS s,List.mem_flatMap.mpr ⟨k,allK k,List.mem_cons_self⟩⟩
      simpa using pass _ hit
    · intro s k j
      have hit : (s,[k,j,k]) ∈ trials states keys := by
        exact List.mem_flatMap.mpr ⟨s,allS s,List.mem_flatMap.mpr
          ⟨k,allK k,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,allK j,rfl⟩)⟩⟩
      simpa using pass _ hit
  · intro all x _
    simpa using all x.1 x.2

/-- After an accepted operation and arbitrary later deliveries, the recovered
    Boolean drives the original typed receive in the successor's layout. -/
theorem relocated {op : Op K S Bool} (h : Laws op) (s : S) (k : K) (others : List K)
    (specialized : Surface.specialize source env = some p)
    (entry : Branch.Represents old 0 p)
    (row : (RelocationTable.table old new p)[pc]? = some (some dst))
    (pre : Branch.MachineRun old ⟨0,initial⟩ past ⟨pc,endpoint⟩)
    (fetch : new[dst]? = some (.receive yes no))
    (commit : (Sequence.Action.recv .bool).Valid endpoint after)
    (post : Branch.MachineRun new ⟨if (op k (run op others (op k s).1).1).2 then yes else no,after⟩ future last) :
    let current := (run op others (op k s).1).1
    (op k current).1 = current ∧ ∃ q env' rest, Surface.Run ⟨source,env,initial⟩
      (past ++ (⟨⟨progress,.ok⟩,(op k s).2⟩ :: future)) ⟨q,env',last.state⟩ ∧
      Surface.Specializes q env' rest ∧ Branch.Represents new last.position rest := by
  have same := survives h (h.first k s) others
  unfold Settled at same
  rw [same] at post
  exact ⟨congrArg Prod.fst same, RelocationTable.switched_source specialized entry row pre
    (.cons (.receive fetch commit) post)⟩

end Koto.Retry
