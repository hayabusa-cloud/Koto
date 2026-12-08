import Proof.CapacityMonitor

/-! Which commitment counts must a desk distinguish when reporting to a worker? -/
namespace Koto.BallotReports

open Link Link.Buffered Link.Buffered.Resize Link.Buffered.Resize.Reports
open Lifetime.Causal (Below)

abbrev Entry (n : Nat) := Option (Clause n)

/-- A missing requirement passes at entry. An empty clause can never be met. -/
def answer (e : Entry n) (x : Fin n → Nat) := permits e.toList x

def merge (x y : Fin n → Nat) (i : Fin n) := max (x i) (y i)

theorem answer_merge (e : Entry n) (x y : Fin n → Nat) :
    answer e (merge x y) = (answer e x || answer e y) := by
  cases e with
  | none => simp [answer, permits]
  | some c =>
    apply Bool.eq_iff_iff.mpr
    simp only [answer, permits, Option.toList_some, List.all_cons, List.all_nil,
      Bool.and_true, Bool.or_eq_true, List.any_eq_true, Prod.exists, decide_eq_true_eq, merge]
    constructor
    · rintro ⟨i, k, mem, le⟩
      have bound : k ≤ max (x i) (y i) := of_decide_eq_true le
      rcases (show k ≤ x i ∨ k ≤ y i by omega) with h | h
      · exact Or.inl ⟨i,k,mem,h⟩
      · exact Or.inr ⟨i,k,mem,h⟩
    · rintro (⟨i,k,mem,h⟩ | ⟨i,k,mem,h⟩)
      · exact ⟨i,k,mem,decide_eq_true (Nat.le_trans h (Nat.le_max_left ..))⟩
      · exact ⟨i,k,mem,decide_eq_true (Nat.le_trans h (Nat.le_max_right ..))⟩

/-- At most one published requirement is active for each proposed width. -/
def requirement (m : Monitor n) (old width : Nat) : Entry n :=
  if width ≤ old then m.depths[width]?.join else m.growth

theorem answer_width (m : Monitor n) (size : m.depths.length ≤ old) (width : Nat) (x : Fin n → Nat) :
    m.accepts x old width = answer (requirement m old width) x := by
  by_cases small : width ≤ old
  · simp [Monitor.accepts, Monitor.pending, requirement, answer, small]
  · have outside : m.depths[width]? = none := List.getElem?_eq_none (by omega)
    simp [Monitor.accepts, Monitor.pending, requirement, answer, small, outside, permits]

/-- A count is represented by the greatest listed threshold it has reached. -/
def phase : List Nat → Nat → Nat
  | [], _ => 0
  | t :: ts, x => max (if t ≤ x then t else 0) (phase ts x)

theorem phase_le (ts : List Nat) (x : Nat) : phase ts x ≤ x := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih => simp only [phase, Nat.max_le]; split <;> omega

theorem threshold (ts : List Nat) (mem : t ∈ ts) (x : Nat) : t ≤ phase ts x ↔ t ≤ x := by
  refine ⟨fun h => Nat.le_trans h (phase_le ts x), ?_⟩
  intro reached
  induction ts with
  | nil => simp at mem
  | cons u us ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · simpa [phase,reached] using Nat.le_max_left t (phase us x)
    · exact Nat.le_trans (ih rest) (Nat.le_max_right ..)

theorem phase_value (ts : List Nat) (x : Nat) : phase ts x = 0 ∨ phase ts x ∈ ts := by
  induction ts with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
    by_cases h : t ≤ x
    · simp only [phase,h,↓reduceIte]
      rcases Nat.le_total t (phase ts x) with le | ge
      · rw [Nat.max_eq_right le]
        exact ih.imp_right (List.mem_cons_of_mem t)
      · simp [Nat.max_eq_left ge]
    · simpa [phase,h] using ih.imp_right (List.mem_cons_of_mem t)

theorem phase_eq (ts : List Nat) (x y : Nat) :
    phase ts x = phase ts y ↔ ∀ t ∈ ts, (t ≤ x ↔ t ≤ y) := by
  constructor
  · intro eq t mem
    rw [← threshold ts mem x, eq, threshold ts mem y]
  · intro same
    have le (a b : Nat) (h : ∀ t ∈ ts, t ≤ a → t ≤ b) : phase ts a ≤ phase ts b := by
      rcases phase_value ts a with z | mem
      · simp [z]
      · exact (threshold ts mem b).2 (h _ mem (phase_le ts a))
    exact Nat.le_antisymm (le x y (fun t mem => (same t mem).mp))
      (le y x (fun t mem => (same t mem).mpr))

theorem phase_merge (ts : List Nat) (x y : Nat) :
    phase ts (max x y) = max (phase ts x) (phase ts y) := by
  have mono (a b : Nat) (le : a ≤ b) : phase ts a ≤ phase ts b := by
    rcases phase_value ts a with h | mem
    · simp [h]
    · exact (threshold _ mem _).2 (Nat.le_trans (phase_le ts a) le)
  rcases Nat.le_total x y with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (mono _ _ h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (mono _ _ h)]

def levels (qs : List (Entry n)) (i : Fin n) : List Nat :=
  qs.flatMap fun e => e.toList.flatMap fun c => c.filterMap fun (j,k) => if j = i then some k else none

theorem mem_levels {qs : List (Entry n)} {i t} :
    t ∈ levels qs i ↔ ∃ c, some c ∈ qs ∧ (i,t) ∈ c := by
  simp only [levels, List.mem_flatMap, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨e,he,c,hc,j,k,hk,h⟩
    split at h
    next eq =>
      cases eq; cases h; cases e with
      | none => simp at hc
      | some k => exact ⟨k,he,by simp_all⟩
    next => contradiction
  · rintro ⟨c,hc,ht⟩
    exact ⟨some c,hc,c,by simp,i,t,ht,by simp⟩

/-- The sparse clauses produced by the linker use one positive, reachable
    threshold per role in a clause. The same threshold can serve many questions. -/
def WellFormed (qs : List (Entry n)) (ceiling : Fin n → Nat) : Prop :=
  ∀ c, some c ∈ qs → ∀ i t, (i,t) ∈ c →
    0 < t ∧ t ≤ ceiling i ∧ ∀ u, (i,u) ∈ c → u = t

theorem phase_answers {qs : List (Entry n)} {e} (mem : e ∈ qs) (x : Fin n → Nat) :
    answer e (fun i => phase (levels qs i) (x i)) = answer e x := by
  cases e with
  | none => rfl
  | some c =>
    apply Bool.eq_iff_iff.mpr
    simp only [answer,permits,Option.toList_some,List.all_cons,List.all_nil,Bool.and_true,
      List.any_eq_true,Prod.exists,decide_eq_true_eq]
    constructor <;> rintro ⟨i,t,hit,h⟩
    · exact ⟨i,t,hit,Nat.le_trans h (phase_le ..)⟩
    · exact ⟨i,t,hit,(threshold _ (mem_levels.mpr ⟨c,mem,hit⟩) _).2 h⟩

def solo (i : Fin n) (k : Nat) (j : Fin n) := if j = i then k else 0

private theorem solo_threshold {qs : List (Entry n)} {ceiling} (wf : WellFormed qs ceiling)
    (mem : some c ∈ qs) (hit : (i,t) ∈ c) (x : Nat) :
    answer (some c) (solo i x) = true ↔ t ≤ x := by
  simp only [answer,permits,Option.toList_some,List.all_cons,List.all_nil,Bool.and_true,
    List.any_eq_true,Prod.exists,decide_eq_true_eq]
  constructor
  · rintro ⟨j,u,entry,ok⟩
    by_cases eq : j = i
    · subst j
      simpa [solo,(wf _ mem _ _ hit).2.2 u entry] using ok
    · have := (wf _ mem _ _ entry).1
      simp [solo,eq] at ok
      omega
  · intro reached
    exact ⟨i,t,hit,by simpa [solo] using reached⟩

/-- Each participant independently chooses one symbol. The worker may use
    any decoder and can choose a question after receiving the symbols. -/
def Exact (qs : List (Entry n)) (ceiling : Fin n → Nat) {Message : Fin n → Type}
    (encode : (i : Fin n) → Nat → Message i)
    (decode : Entry n → ((i : Fin n) → Message i) → Bool) : Prop :=
  ∀ x, Below x ceiling → ∀ e ∈ qs, decode e (fun i => encode i (x i)) = answer e x

theorem separates {qs : List (Entry n)} {ceiling} (wf : WellFormed qs ceiling)
    {Message : Fin n → Type} {encode : (i : Fin n) → Nat → Message i} {decode}
    (correct : Exact qs ceiling encode decode) (i : Fin n) {x y : Nat}
    (hx : x ≤ ceiling i) (hy : y ≤ ceiling i) (equal : encode i x = encode i y) :
    phase (levels qs i) x = phase (levels qs i) y := by
  apply (phase_eq ..).2
  intro t mem
  obtain ⟨c,member,hit⟩ := mem_levels.mp mem
  have bounded (z : Nat) (h : z ≤ ceiling i) : Below (solo i z) ceiling := by
    intro j
    by_cases eq : j = i <;> simp_all [solo]
  have inputs : (fun j => encode j (solo i x j)) = fun j => encode j (solo i y j) := by
    funext j
    by_cases eq : j = i
    · subst j; simpa [solo] using equal
    · simp [solo,eq]
  have same := ((correct _ (bounded x hx) _ member).symm.trans (congrArg (decode (some c)) inputs)).trans
    (correct _ (bounded y hy) _ member)
  rw [← solo_threshold wf member hit x, same, solo_threshold wf member hit y]

/-- Each distinct threshold, and zero, is an attained symbol. -/
theorem phase_fixed {ts : List Nat} {t : Nat} (symbol : t = 0 ∨ t ∈ ts) : phase ts t = t := by
  rcases symbol with rfl | mem
  · exact Nat.eq_zero_of_le_zero (phase_le ts 0)
  · exact Nat.le_antisymm (phase_le ..) ((threshold _ mem _).2 (Nat.le_refl t))

/-- With only a stream of commitments, the desk must also answer after
    each common legal suffix. The greatest threshold determines this memory. -/
theorem future_iff (ts : List Nat) (last ceiling x y : Nat) (symbol : last = 0 ∨ last ∈ ts)
    (top : ∀ t ∈ ts, t ≤ last) (fits : last ≤ ceiling) (hx : x ≤ ceiling) (hy : y ≤ ceiling) :
    (∀ d, x+d ≤ ceiling → y+d ≤ ceiling → phase ts (x+d) = phase ts (y+d)) ↔
      min x last = min y last := by
  constructor
  · intro future
    rcases symbol with rfl | mem
    · simp
    · have no (a b : Nat) (ha : a ≤ ceiling) (hb : b ≤ ceiling)
          (h : ∀ d, a+d ≤ ceiling → b+d ≤ ceiling → phase ts (a+d) = phase ts (b+d)) :
          ¬ min a last < min b last := by
        intro different
        have same := (phase_eq ..).1 (h (last-b) (by omega) (by omega)) last mem
        omega
      have ab := no x y hx hy future
      have ba := no y x hy hx (fun d h1 h2 => (future d h2 h1).symm)
      omega
  · intro same d _ _
    apply (phase_eq ..).2
    intro t mem
    have := top t mem
    omega

/-- Any exact independent protocol has a different message for each
    representative. The phase encoder itself attains exactly these values. -/
theorem symbols_injective {qs : List (Entry n)} {ceiling} (wf : WellFormed qs ceiling)
    {Message : Fin n → Type} {encode : (i : Fin n) → Nat → Message i} {decode}
    (correct : Exact qs ceiling encode decode) (i : Fin n) :
    Function.Injective (fun s : {t : Nat // t = 0 ∨ t ∈ levels qs i} => encode i s.val) := by
  intro a b eq
  have bounded (v : {t : Nat // t = 0 ∨ t ∈ levels qs i}) : v.val ≤ ceiling i := by
    rcases v.property with z | h
    · simp [z]
    · obtain ⟨c,member,hit⟩ := mem_levels.mp h
      exact (wf c member i v.val hit).2.1
  apply Subtype.ext
  simpa only [phase_fixed a.property,phase_fixed b.property] using
    separates wf correct i (bounded a) (bounded b) eq

theorem subscribed_together (qs more : List (Entry n)) (i : Fin n) (x y : Nat) :
    phase (levels (qs ++ more) i) x = phase (levels (qs ++ more) i) y ↔
      phase (levels qs i) x = phase (levels qs i) y ∧
      phase (levels more i) x = phase (levels more i) y := by
  simp only [phase_eq,levels,List.flatMap_append,List.mem_append]
  grind

#print axioms answer_merge
#print axioms phase_answers
#print axioms phase_merge
#print axioms separates
#print axioms symbols_injective
#print axioms subscribed_together
#print axioms future_iff

/-- On an increasing threshold list the wire symbol is a zero-based rank. -/
def ordinal : List Nat → Nat → Nat
  | [], _ => 0
  | t :: ts, x => if t ≤ x then ordinal ts x + 1 else 0

/-- Consecutive positive thresholds have a direct arithmetic implementation. -/
theorem ordinal_interval (offset count x : Nat) :
    ordinal (List.range' (offset+1) count) x = min count (x-offset) := by
  induction count generalizing offset with
  | zero => simp [ordinal]
  | succ n ih =>
    simp only [List.range'_succ,ordinal]
    split
    next yes => rw [ih (offset+1)]; omega
    next no => omega

private def readFrom (previous : Nat) : List Nat → Nat → Nat
  | [], _ => previous
  | _ :: _, 0 => previous
  | t :: ts, k+1 => readFrom t ts k

private theorem untouched (ts : List Nat) (x : Nat) (h : ∀ t ∈ ts, x < t) : phase ts x = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have head := h t (by simp)
    have tail := ih (fun u mem => h u (List.mem_cons_of_mem t mem))
    simp [phase,Nat.not_le_of_gt head,tail]

private theorem read_rank (ts : List Nat) (ordered : ts.Pairwise Nat.lt) (previous x : Nat)
    (before : ∀ t ∈ ts, previous ≤ t) :
    readFrom previous ts (ordinal ts x) = max previous (phase ts x) := by
  induction ts generalizing previous with
  | nil => simp [ordinal,readFrom,phase]
  | cons t ts ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp ordered
    by_cases reached : t ≤ x
    · have prev := before t (by simp)
      simp only [ordinal,reached,↓reduceIte,readFrom,phase]
      rw [ih sorted t (fun u mem => Nat.le_of_lt (first u mem))]
      omega
    · have tail := untouched ts x (fun u mem => Nat.lt_trans (Nat.lt_of_not_ge reached) (first u mem))
      simp [ordinal,readFrom,phase,reached,tail]

private theorem read_index (ts : List Nat) (k : Nat) (ok : k < ts.length) (previous : Nat) :
    readFrom previous ts (k+1) = ts[k] := by
  induction ts generalizing k previous with
  | nil => simp at ok
  | cons t ts ih =>
    cases k with
    | zero => cases ts <;> rfl
    | succ k => exact ih k (by simpa using ok) t

private theorem ordinal_bound (ts : List Nat) (x : Nat) : ordinal ts x ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih => simp only [ordinal,List.length_cons]; split <;> omega

theorem decode_ordinal (ts : List Nat) (ordered : ts.Pairwise Nat.lt) (x : Nat) :
    (match ordinal ts x with | 0 => 0 | k+1 => ts[k]?.getD 0) = phase ts x := by
  have read := read_rank ts ordered 0 x (fun _ _ => Nat.zero_le _)
  rw [Nat.zero_max] at read
  cases h : ordinal ts x with
  | zero => rw [h] at read; cases ts <;> exact read
  | succ k =>
    have limit := ordinal_bound ts x
    have ok : k < ts.length := by omega
    rw [h,read_index ts k ok 0] at read
    simpa [ok] using read

/-- A producer with the current local position needs no second event counter.
    A producer starting only with commit events can saturate its count here. -/
theorem capped_tick (last x : Nat) : min (min x last + 1) last = min (x+1) last := by omega

theorem current_from_capped (ts : List Nat) (last x : Nat) (upper : ∀ t ∈ ts, t ≤ last) :
    phase ts (min x last) = phase ts x := by
  apply (phase_eq ..).2
  intro t h
  have := upper t h
  omega

/-- Equal states of any deterministic event-only reporter must agree after
    every suffix on which both runs are still legal. -/
theorem state_separates (ts : List Nat) (last ceiling : Nat) (symbol : last = 0 ∨ last ∈ ts)
    (top : ∀ t ∈ ts, t ≤ last) (fits : last ≤ ceiling)
    {S : Type} (step : S → S) (state : Nat → S)
    (next : ∀ k, k < ceiling → state (k+1) = step (state k))
    (output : S → Nat) (correct : ∀ k, k ≤ ceiling → output (state k) = phase ts k)
    {x y : Nat} (hx : x ≤ ceiling) (hy : y ≤ ceiling) (same : state x = state y) :
    min x last = min y last := by
  apply (future_iff ts last ceiling x y symbol top fits hx hy).1
  intro d dx dy
  have equal : state (x+d) = state (y+d) := by
    induction d with
    | zero => exact same
    | succ d ih => exact (next (x+d) (by omega)).trans ((congrArg step (ih (by omega) (by omega))).trans
        (next (y+d) (by omega)).symm)
  rw [← correct _ dx,← correct _ dy,equal]

#print axioms decode_ordinal
#print axioms ordinal_interval
#print axioms capped_tick
#print axioms current_from_capped
#print axioms state_separates

end Koto.BallotReports
