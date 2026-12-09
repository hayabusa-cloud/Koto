import Proof.QUICPrefix

/-! An endpoint observes a vote in the low bit of a QUIC integer and passes
    the remaining bytes to its next parser. A handoff occurs before the
    integer is complete. -/

namespace Koto.Protocol.QUIC.Vote

/-- A completed vote gives the low bit and the input for the next parser. -/
def observe (p : List UInt8) : Option (Nat × List UInt8) :=
  let (v, used) := consume p
  if used = 0 then none else some (v % 2, p.drop used)

/-- Zero means that the width byte has not arrived. -/
def missing : List UInt8 → Nat
  | [] => 0
  | h :: t => wireBytes h - (h :: t).length

def resume : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, s => observe s
  | k+1, s => s[k]?.map fun b => (b.toNat % 2, s.drop (k+1))

private theorem low_bit (xs : List UInt8) (b : UInt8) :
    bigEndian (xs ++ [b]) % 2 = b.toNat % 2 := by
  simp [bigEndian, List.foldl_append, Nat.add_mod, Nat.mul_mod]

theorem missing_fits {p : List UInt8} (pending : (consume p).2 = 0) : missing p < 8 := by
  cases p with
  | nil => decide
  | cons h t =>
    have short := (consume_incomplete h t).1 pending
    have := wireBytes_cases h
    simp only [missing, List.length_cons] at *
    omega

theorem resume_exact {p : List UInt8} (pending : (consume p).2 = 0) (s : List UInt8) :
    observe (p ++ s) = resume (missing p) s := by
  cases p with
  | nil => rfl
  | cons h t =>
    have short := (consume_incomplete h t).1 pending
    have pos : 0 < wireBytes h := Nat.two_pow_pos _
    cases kdef : missing (h :: t) with
    | zero => simp only [missing] at kdef; omega
    | succ k =>
      simp only [missing] at kdef
      by_cases has : k < s.length
      · have span : (h :: (t ++ s.take (k+1))).length = wireBytes h := by
          simp only [List.length_cons, List.length_append, List.length_take,
            Nat.min_eq_left (Nat.succ_le_of_lt has)]
          simp only [List.length_cons] at kdef short; omega
        have read := consume_field h (t ++ s.take (k+1)) (s.drop (k+1)) span
        simp only [List.cons_append, List.append_assoc, List.take_append_drop] at read
        change observe (h :: (t ++ s)) = _
        rw [observe, read]
        have even : 2 ∣ 2 ^ (8 * wireBytes h - 2) := by
          rcases wireBytes_cases h with wh | wh | wh | wh <;> rw [wh] <;> decide
        have last : bigEndian (h :: (t ++ s.take (k+1))) % 2 = s[k].toNat % 2 := by
          rw [List.take_succ_eq_append_getElem has]
          simpa only [List.cons_append, List.append_assoc] using low_bit ((h :: t) ++ s.take k) s[k]
        have tail : (h :: (t ++ s)).drop (wireBytes h) = s.drop (k+1) := by
          change ((h :: t) ++ s).drop _ = _
          rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_lt short), List.nil_append, kdef]
        simp only [Nat.mod_mod_of_dvd _ even, ite_eq_right (Nat.ne_of_gt pos), last, tail, resume,
          List.getElem?_eq_getElem has, Option.map_some]
      · have ended : (consume (h :: (t ++ s))).2 = 0 := by
          apply (consume_incomplete _ _).2
          simp only [List.length_cons, List.length_append] at *; omega
        simp only [List.cons_append, observe, ended, ite_true, resume, List.getElem?_eq_none (by omega : s.length ≤ k), Option.map_none]

/-- After a short chunk, this is the next checkpoint. -/
def advance (state : Nat) (chunk : List UInt8) : Nat :=
  if state = 0 then missing chunk else state - chunk.length

private theorem advance_missing {p : List UInt8} (pending : (consume p).2 = 0)
    (chunk : List UInt8) : advance (missing p) chunk = missing (p ++ chunk) := by
  cases p with
  | nil => simp [advance, missing]
  | cons h t =>
    have short := (consume_incomplete h t).1 pending
    have positive : missing (h :: t) ≠ 0 := by simp only [missing]; omega
    rw [advance, ite_eq_right positive]
    simp only [missing, List.cons_append, List.length_cons, List.length_append]
    omega

/-- A successor may discard a short chunk and hand off its updated state.
    The next read observes the same vote and remainder as one joined read. -/
theorem advance_exact {p : List UInt8} (pending : (consume p).2 = 0)
    (first later : List UInt8) (short : resume (missing p) first = none) :
    advance (missing p) first < 8 ∧
    resume (advance (missing p) first) later = resume (missing p) (first ++ later) := by
  have noneSeen := (resume_exact pending first).trans short
  have more : (consume (p ++ first)).2 = 0 := by
    by_cases zero : (consume (p ++ first)).2 = 0
    · exact zero
    · simp [observe, zero] at noneSeen
  rw [advance_missing pending]
  refine ⟨missing_fits more, ?_⟩
  rw [← resume_exact more, ← resume_exact pending, List.append_assoc]

private def tests : List (List UInt8) :=
  [([0xc0] : List UInt8)] ++ (List.range 8).map (fun n => List.replicate n 0)

/-- The first-byte state and seven missing-byte counts have different observable futures. -/
private theorem distinguish (i j : Fin 8) (h : ∀ s, resume i.val s = resume j.val s) : i = j := by
  have signatures : ∀ a b : Fin 8,
      tests.map (resume a.val) = tests.map (resume b.val) → a = b := by decide
  exact signatures i j (List.map_congr_left fun s _ => h s)

theorem equivalence {p q : List UInt8} (hp : (consume p).2 = 0) (hq : (consume q).2 = 0) :
    (∀ s, observe (p ++ s) = observe (q ++ s)) ↔ missing p = missing q := by
  constructor
  · intro equal
    exact congrArg Fin.val (distinguish ⟨_, missing_fits hp⟩ ⟨_, missing_fits hq⟩
      fun s => (resume_exact hp s).symm.trans ((equal s).trans (resume_exact hq s)))
  · intro same s; rw [resume_exact hp, resume_exact hq, same]

/-- Eight states are necessary even on a restricted input language when every
    missing-byte count and the fresh-reader state remain reachable. -/
theorem messages_for (allowed : List UInt8 → Prop)
    (valid : ∀ p, allowed p → (consume p).2 = 0)
    (cover : ∀ i : Fin 8, ∃ p, allowed p ∧ missing p = i.val) (n : Nat) :
    (∃ send : {p // allowed p} → Fin n, ∀ p q, send p = send q →
      ∀ s, observe (p.val ++ s) = observe (q.val ++ s)) ↔ 8 ≤ n := by
  constructor
  · rintro ⟨send, sound⟩
    classical
    let p (i : Fin 8) := (cover i).choose
    have hp (i) : allowed (p i) ∧ missing (p i) = i.val := (cover i).choose_spec
    let msg (i : Fin 8) := send ⟨p i, (hp i).1⟩
    have injective {i j} (eq : msg i = msg j) : i = j := by
      have same := (equivalence (valid _ (hp i).1) (valid _ (hp j).1)).1 (sound _ _ eq)
      exact Fin.ext ((hp i).2.symm.trans (same.trans (hp j).2))
    have unique : ((List.finRange 8).map msg).Nodup :=
      (List.nodup_finRange 8).map (f := msg) (fun _ _ ne eq => ne (injective eq))
    have subset : (List.finRange 8).map msg ⊆ List.finRange n := fun x _ => List.mem_finRange x
    simpa using unique.length_le_of_subset subset
  · intro fits
    refine ⟨fun p => ⟨missing p.val, Nat.lt_of_lt_of_le (missing_fits (valid _ p.property)) fits⟩, ?_⟩
    intro p q same
    exact (equivalence (valid _ p.property) (valid _ q.property)).2 (congrArg Fin.val same)

private def representative (i : Fin 8) : List UInt8 :=
  if i.val = 0 then [] else 0xc0 :: List.replicate (7 - i.val) 0

theorem messages (n : Nat) :
    (∃ send : {p // (consume p).2 = 0} → Fin n, ∀ p q, send p = send q →
      ∀ s, observe (p.val ++ s) = observe (q.val ++ s)) ↔ 8 ≤ n := by
  apply messages_for _ (fun _ h => h)
  have realized : ∀ i : Fin 8, (consume (representative i)).2 = 0 ∧
      missing (representative i) = i.val := by decide
  exact fun i => ⟨representative i, realized i⟩

/-- A read either credits the whole short chunk or stops at the last field byte. -/
inductive Read where
  | wait (used next : Nat)
  | done (used bit : Nat)
  deriving DecidableEq

private def readLast (k : Nat) (bytes : List UInt8) : Read :=
  match bytes[k]? with
  | none => .wait bytes.length (k + 1 - bytes.length)
  | some b => .done (k + 1) (b.toNat % 2)

private def afterHead : Read → Read
  | .wait n next => .wait (n + 1) next
  | .done n bit => .done (n + 1) bit

def step : Nat → List UInt8 → Read
  | 0, [] => .wait 0 0
  | 0, h :: t =>
    match wireBytes h - 1 with
    | 0 => .done 1 (h.toNat % 2)
    | k+1 => afterHead (readLast k t)
  | k+1, bytes => readLast k bytes

def Read.Correct (state : Nat) (bytes : List UInt8) : Read → Prop
  | .wait n next => n = bytes.length ∧ next = advance state bytes ∧ resume state bytes = none
  | .done n bit => 0 < n ∧ n ≤ bytes.length ∧ resume state bytes = some (bit, bytes.drop n)

private theorem readLast_correct (k : Nat) (s : List UInt8) :
    Read.Correct (k+1) s (readLast k s) := by
  by_cases has : k < s.length
  · simp [readLast, Read.Correct, resume, has, Nat.succ_le_of_lt has]
  · simp [readLast, List.getElem?_eq_none (by omega : s.length ≤ k), Read.Correct, advance, resume]

/-- Every possible read gives the owner the exact cursor advance for this observer. -/
theorem step_correct (state : Nat) (bytes : List UInt8) : Read.Correct state bytes (step state bytes) := by
  cases state with
  | succ k => exact readLast_correct k bytes
  | zero =>
    cases bytes with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons h t =>
      have pos : 0 < wireBytes h := Nat.two_pow_pos _
      cases width : wireBytes h - 1 with
      | zero =>
        have one : wireBytes h = 1 := by omega
        have read := consume_field h [] t (by simpa only [List.length_cons, List.length_nil] using one.symm)
        simp [step, width, Read.Correct, resume, observe, List.nil_append] at read ⊢
        rw [read, one]
        simp [bigEndian, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 64)]
      | succ k =>
        have pending : (consume [h]).2 = 0 := (consume_incomplete h []).2 (by simp; omega)
        have same := resume_exact pending t
        simp only [List.cons_append, List.nil_append, missing, List.length_cons,
          List.length_nil, width] at same
        have correct := readLast_correct k t
        cases choice : readLast k t with
        | wait n next =>
          rw [choice] at correct
          obtain ⟨rfl, rfl, short⟩ := correct
          simp only [step, width, choice, afterHead, Read.Correct]
          refine ⟨rfl, ?_, same.trans short⟩
          simp [advance, missing]
          omega
        | done n bit =>
          rw [choice] at correct
          obtain ⟨_, bounded, read⟩ := correct
          simp only [step, width, choice, afterHead, Read.Correct]
          exact ⟨by omega, Nat.succ_le_succ bounded, same.trans read⟩

/-- Every nonempty grant can be consumed immediately, including a one-byte grant. -/
theorem positive_credit (state : Nat) (s : List UInt8) (positive : 0 < s.length) :
    match step state s with
    | .wait n _ => 0 < n
    | .done n _ => 0 < n := by
  have correct := step_correct state s
  cases choice : step state s with
  | wait n next => rw [choice] at correct; exact correct.1 ▸ positive
  | done n bit => rw [choice] at correct; exact correct.1

/-- A whole-field reader that credits only successful reads needs an eight-byte
    window to accept every width without a separate grant. -/
theorem whole_field_window (window : Nat) :
    (∀ (h : UInt8) (t : List UInt8), (h :: t).length = wireBytes h →
      (consume ((h :: t).take window)).2 ≠ 0) ↔ 8 ≤ window := by
  constructor
  · intro all
    have eight := all 0xc0 (List.replicate 7 0) (by decide)
    apply Nat.le_of_not_gt
    intro short
    cases window with
    | zero => exact eight rfl
    | succ w =>
      apply eight
      apply (consume_incomplete _ _).2
      have width : wireBytes 0xc0 = 8 := by decide
      simp only [List.length_cons, List.length_take, List.length_replicate, width]
      omega
  · intro fits h t size
    have widths := wireBytes_cases h
    rw [List.take_of_length_le (by omega : (h :: t).length ≤ window)]
    exact fun zero => (Nat.lt_irrefl _ : ¬ wireBytes h < wireBytes h)
      (size ▸ (consume_incomplete h t).1 zero)

/-- A single fixed octet probe on an eight-byte input cannot recover both the
    vote and the unread suffix length. The probe may be chosen from the length. -/
theorem one_probe_insufficient (address : Fin 8) :
    ∃ p q : List UInt8, p.length = 8 ∧ q.length = 8 ∧ p[address.val]? = q[address.val]? ∧
      (observe p).map (fun (b, tail) => (b, tail.length)) ≠
        (observe q).map (fun (b, tail) => (b, tail.length)) := by
  cases whereAt : address.val with
  | zero =>
    exact ⟨[0xc0,0,0,0,0,0,0,0], [0xc0,0,0,0,0,0,0,1], by decide, by decide, rfl, by decide⟩
  | succ i =>
    exact ⟨[0,0,0,0,0,0,0,0], [0xc0,0,0,0,0,0,0,0], by decide, by decide, rfl, by decide⟩

/-- Only a byte request can inspect payload. Lengths and cursor arithmetic are free
    in this cost model. A return gives the caller an offset into its own input. -/
inductive Inspection where
  | stop (outcome : Read)
  | byte (index : Nat) (thenRead : UInt8 → Inspection)

def Inspection.run (getByte : Nat → UInt8) : Inspection → Nat × Read
  | .stop result => (0, result)
  | .byte i next =>
    let (n, result) := (next (getByte i)).run getByte
    (n+1, result)

private def lastAt (base index available : Nat) : Inspection :=
  if index < available then
    .byte (base + index) fun b => .stop (.done (base + index + 1) (b.toNat % 2))
  else .stop (.wait (base + available) (index + 1 - available))

def plan : Nat → Nat → Inspection
  | 0, 0 => .stop (.wait 0 0)
  | 0, n+1 => .byte 0 fun h =>
    match wireBytes h - 1 with
    | 0 => .stop (.done 1 (h.toNat % 2))
    | k+1 => lastAt 1 k n
  | k+1, n => lastAt 0 k n

def inspect (state : Nat) (s : List UInt8) : Nat × Read :=
  (plan state s.length).run (fun i => s[i]?.getD 0)

def Inspection.InBounds (length : Nat) : Inspection → Prop
  | .stop _ => True
  | .byte i next => i < length ∧ ∀ b, (next b).InBounds length

/-- Every branch of the reader may borrow just the given spans. -/
theorem plan_in_bounds (state length : Nat) : (plan state length).InBounds length := by
  cases state with
  | succ k =>
    by_cases has : k < length <;> simp [plan, lastAt, has, Inspection.InBounds]
  | zero =>
    cases length with
    | zero => trivial
    | succ n =>
      refine ⟨Nat.zero_lt_succ _, fun h => ?_⟩
      cases width : wireBytes h - 1 with
      | zero => simp [width, Inspection.InBounds]
      | succ k =>
        by_cases has : k < n <;> simp [width, lastAt, has, Inspection.InBounds] <;> omega

theorem inspection_exact (state : Nat) (s : List UInt8) : (inspect state s).2 = step state s := by
  cases state with
  | succ k =>
    by_cases has : k < s.length
    · simp [inspect, plan, lastAt, has, Inspection.run, step, readLast]
    · simp [inspect, plan, lastAt, has, Inspection.run, step, readLast]
  | zero =>
    cases s with
    | nil => rfl
    | cons h t =>
      cases width : wireBytes h - 1 with
      | zero => simp [inspect, plan, Inspection.run, step, width]
      | succ k =>
        by_cases has : k < t.length
        · simp [inspect, plan, lastAt, has, Inspection.run, step, width, readLast,
            afterHead, Nat.add_comm 1 k]
        · simp [inspect, plan, lastAt, has, Inspection.run, step, width, readLast,
            afterHead, Nat.add_comm 1]

/-- A known distance needs only its last byte, if that byte has arrived. -/
theorem inspect_known (k : Nat) (s : List UInt8) :
    inspect (k+1) s = match s[k]? with
      | none => (0, .wait s.length (k+1-s.length))
      | some b => (1, .done (k+1) (b.toNat % 2)) := by
  by_cases has : k < s.length <;> simp [inspect, plan, lastAt, Inspection.run, has]

/-- A first read uses the header itself for a one-byte field. For a wider
    field it spends one header load and then uses the known distance. -/
theorem inspect_head (h : UInt8) (t : List UInt8) :
    inspect 0 (h :: t) = if wireBytes h = 1 then (1, .done 1 (h.toNat % 2))
      else let r := inspect (wireBytes h) (h :: t); (r.1+1, r.2) := by
  have pos : 0 < wireBytes h := Nat.two_pow_pos _
  cases w : wireBytes h - 1 with
  | zero =>
    have one : wireBytes h = 1 := by omega
    simp [inspect, plan, Inspection.run, one]
  | succ k =>
    have width : wireBytes h = (k+1)+1 := by omega
    rw [width, ite_eq_right (by omega), inspect_known]
    by_cases has : k < t.length <;>
      simp [inspect, plan, lastAt, Inspection.run, width, has, Nat.add_comm 1]

/-- A short read preserves the representation of the Go cursor. -/
theorem next_byte {state cost used next : Nat} (fits : state < 256) (s : List UInt8)
    (short : inspect state s = (cost, .wait used next)) : next < 256 := by
  have correct := step_correct state s
  rw [← inspection_exact, short] at correct
  rw [correct.2.1, advance]
  split
  · cases s with
    | nil => decide
    | cons h t =>
      have := wireBytes_cases h
      simp only [missing, List.length_cons]; omega
  · omega

/-- The two spans can be indexed in place. Their boundary is unobservable. -/
theorem two_spans (state : Nat) (first second : List UInt8) :
    ((plan state (first.length + second.length)).run fun i =>
      if i < first.length then first[i]?.getD 0 else second[i - first.length]?.getD 0) =
      inspect state (first ++ second) := by
  unfold inspect
  rw [List.length_append]
  congr 1
  funext i
  by_cases inside : i < first.length
  · simp [inside, List.getElem?_append_left inside]
  · simp [inside, List.getElem?_append_right (by omega : first.length ≤ i)]

private def budget (state : Nat) := if state = 0 then 2 else 1

private def creditLeft : Read → Nat
  | .wait _ next => budget next
  | .done _ _ => 0

private theorem inspection_budget (state n : Nat) (getByte : Nat → UInt8) :
    let result := (plan state n).run getByte
    result.1 + creditLeft result.2 ≤ budget state := by
  cases state with
  | succ k =>
    by_cases has : k < n
    · simp [plan, lastAt, has, Inspection.run, creditLeft, budget]
    · have pending : k+1-n ≠ 0 := by omega
      simp [plan, lastAt, has, Inspection.run, creditLeft, budget, pending]
  | zero =>
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      cases width : wireBytes (getByte 0) - 1 with
      | zero => simp [plan, Inspection.run, width, creditLeft, budget]
      | succ k =>
        by_cases has : k < n
        · simp [plan, Inspection.run, width, lastAt, has, creditLeft, budget]
        · have pending : k+1-n ≠ 0 := by omega
          simp [plan, Inspection.run, width, lastAt, has, creditLeft, budget, pending]

def readChunks (state : Nat) : List (List UInt8) → Nat × Option (Nat × List UInt8)
  | [] => (0, none)
  | s :: rest =>
    match inspect state s with
    | (n, .done used bit) => (n, some (bit, s.drop used ++ rest.flatten))
    | (n, .wait _ next) =>
      let later := readChunks next rest
      (n + later.1, later.2)

private theorem observe_finished {p tail : List UInt8} {bit : Nat} (success : observe p = some (bit, tail))
    (suffix : List UInt8) : observe (p ++ suffix) = some (bit, tail ++ suffix) := by
  have ready : (consume p).2 ≠ 0 := by intro zero; simp [observe, zero] at success
  simp only [observe, ite_eq_right ready, Option.some.injEq, Prod.mk.injEq] at success
  change (if (consume (p ++ suffix)).2 = 0 then none else
    some ((consume (p ++ suffix)).1 % 2, (p ++ suffix).drop (consume (p ++ suffix)).2)) = _
  rw [consume_finished ready, ite_eq_right ready, List.drop_append,
    Nat.sub_eq_zero_of_le (consume_span_le p), List.drop_zero, success.1, success.2]

/-- Starting with any reachable checkpoint, the fragmented reader delivers the
    same vote and every remaining byte as a full decode of the original stream. -/
theorem readChunks_exact {p : List UInt8} (pending : (consume p).2 = 0) (chunks : List (List UInt8)) :
    (readChunks (missing p) chunks).2 = observe (p ++ chunks.flatten) := by
  induction chunks generalizing p with
  | nil => simp [readChunks, observe, pending]
  | cons s rest ih =>
    have correct := step_correct (missing p) s
    rw [← inspection_exact] at correct
    cases run : inspect (missing p) s with
    | mk cost read =>
      rw [run] at correct
      cases read with
      | wait n next =>
        obtain ⟨_, nextState, short⟩ := correct
        have noneSeen := (resume_exact pending s).trans short
        have stillPending : (consume (p ++ s)).2 = 0 := by
          by_cases zero : (consume (p ++ s)).2 = 0
          · exact zero
          · simp [observe, zero] at noneSeen
        simpa only [readChunks, run, List.flatten_cons, nextState, advance_missing pending,
          List.append_assoc] using ih stillPending
      | done used bit =>
        have seen := (resume_exact pending s).trans correct.2.2
        simpa only [readChunks, run, List.flatten_cons, List.append_assoc] using
          (observe_finished seen rest.flatten).symm

/-- With a recovered width the first grant may still contain the header.
    This includes distance eight, which an already credited header cannot leave. -/
theorem readChunks_resume (state : Nat) (chunks : List (List UInt8)) :
    (readChunks state chunks).2 = resume state chunks.flatten := by
  cases state with
  | zero => exact readChunks_exact (p := []) rfl chunks
  | succ k =>
    induction chunks generalizing k with
    | nil => simp [readChunks, resume]
    | cons s rest ih =>
      simp only [readChunks, inspect_known, List.flatten_cons]
      by_cases has : k < s.length
      · simp [has, resume, List.getElem?_append_left has, List.drop_append,
          Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt has)]
      · have le := Nat.le_of_not_gt has
        rw [List.getElem?_eq_none le]
        have diff : k+1-s.length = (k-s.length)+1 := by omega
        simp only [diff, ih, resume, List.getElem?_append_right le, List.drop_append,
          List.drop_eq_nil_of_le (by omega : s.length ≤ k+1), List.nil_append]

private theorem inspections_le (state : Nat) (chunks : List (List UInt8)) :
    (readChunks state chunks).1 ≤ budget state := by
  induction chunks generalizing state with
  | nil => exact Nat.zero_le _
  | cons s rest ih =>
    have bound : (inspect state s).1 + creditLeft (inspect state s).2 ≤ budget state :=
      inspection_budget _ _ _
    cases run : inspect state s with
    | mk cost read =>
      rw [run] at bound
      cases read with
      | done n bit => simpa [readChunks, run, creditLeft] using bound
      | wait n next =>
        simp only [readChunks, run]
        exact Nat.le_trans (Nat.add_le_add_left (ih next) cost) bound

/-- Until the first completed ballot, arbitrary fragmentation costs at most two octet probes. -/
theorem two_probes (chunks : List (List UInt8)) : (readChunks 0 chunks).1 ≤ 2 := inspections_le 0 chunks

private def finalGrant (yes : Bool) (i : Nat) : UInt8 :=
  if i = 0 then (if yes then 1 else 0) else 14

/-- Each attempt sees one unknown final vote byte followed by a known role.
    A lost reply leaves the next worker with the same two possible inputs. -/
def retryBudget (attempts budget : Nat) : Prop :=
  ∃ readers : List Inspection, readers.length = attempts ∧
    (∀ r ∈ readers, ∀ b : Bool, (r.run (finalGrant b)).2 = .done 1 b.toNat) ∧
    ∀ b : Bool, (readers.map (fun r => (r.run (finalGrant b)).1)).sum ≤ budget

/-- The number of payload loads needed for an arbitrary number of independently
    publishable attempts at the final byte is exactly one per attempt. -/
theorem retry_budget (attempts budget : Nat) : retryBudget attempts budget ↔ attempts ≤ budget := by
  constructor
  · rintro ⟨rs, size, replies, bound⟩
    have one (r : Inspection) (mem : r ∈ rs) : 1 ≤ (r.run (finalGrant false)).1 := by
      cases r with
      | stop out =>
        have no := replies _ mem false
        have yes := replies _ mem true
        simp [Inspection.run] at no yes
        simp [no] at yes
      | byte i more => simp [Inspection.run]
    have sum (l : List Inspection) (inside : ∀ r ∈ l, r ∈ rs) :
        l.length ≤ (l.map (fun r => (r.run (finalGrant false)).1)).sum := by
      induction l with
      | nil => simp
      | cons r tail ih =>
        have first := one r (inside r (by simp))
        have rest := ih (fun x hx => inside x (by simp [hx]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact size ▸ Nat.le_trans (sum rs (fun _ h => h)) (bound false)
  · intro fits
    let r := plan 1 2
    have result (b : Bool) : r.run (finalGrant b) = (1, .done 1 b.toNat) := by cases b <;> decide
    refine ⟨List.replicate attempts r, by simp, ?_, ?_⟩
    · intro x mem b
      have eq := (List.mem_replicate.mp mem).2
      subst x; rw [result]
    · intro b; simpa [List.map_replicate, result] using fits

/-! ## Worker loss with a surviving stream cursor -/

/-- The first nonempty step already determined the field end. Producing a
    receipt needs no second inspection of the header. -/
theorem step_width (h : UInt8) (t : List UInt8) :
    (match step 0 (h :: t) with
      | .wait used next => used + next
      | .done used _ => used) = wireBytes h := by
  have pos : 0 < wireBytes h := Nat.two_pow_pos _
  cases width : wireBytes h - 1 with
  | zero => simp [step, width]; omega
  | succ k =>
    have declared : wireBytes h = k + 2 := by omega
    by_cases has : k < t.length
    · simp [step, width, readLast, has, afterHead]; exact declared.symm
    · simp [step, width, readLast, has, afterHead]
      rw [declared]
      change t.length + 1 + (k + 1 - t.length) = k + 2
      omega

/-- A lost worker may have read the header before any credit was applied.
    If that byte is still at the cursor, its known width suffices to restart. -/
theorem resume_before_credit (h : UInt8) (t : List UInt8) :
    resume (wireBytes h) (h :: t) = observe (h :: t) := by
  have pos : 0 < wireBytes h := Nat.two_pow_pos _
  cases width : wireBytes h - 1 with
  | zero =>
    have one : wireBytes h = 1 := by omega
    have ok := step_correct 0 (h :: t)
    simp only [step, width, Read.Correct] at ok
    simpa [one, resume] using ok.2.2.symm
  | succ k =>
    have pending : (consume [h]).2 = 0 := (consume_incomplete h []).2 (by simp; omega)
    have ok := resume_exact pending t
    simp only [List.cons_append, List.nil_append, missing, List.length_cons, List.length_nil, width] at ok
    rw [ok, show wireBytes h = k+2 by omega]
    rfl

end Koto.Protocol.QUIC.Vote
