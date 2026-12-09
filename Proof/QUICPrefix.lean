import Proof.ProtocolOperations

/-! Observations that determine whether a buffered QUIC integer can replace another. -/

namespace Koto.Protocol.QUIC

/-! ## Recovering a complete field -/

private theorem fold_bigEndian (bytes : List UInt8) (n : Nat) :
    bytes.foldl (fun v b => 256 * v + b.toNat) n =
      n * 256 ^ bytes.length + bigEndian bytes := by
  induction bytes generalizing n with
  | nil => simp [bigEndian]
  | cons b bs ih =>
    have head : bigEndian (b :: bs) = b.toNat * 256 ^ bs.length + bigEndian bs := by
      simpa only [bigEndian, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using ih b.toNat
    simp only [List.foldl_cons, List.length_cons, ih, head, Nat.pow_succ, Nat.add_mul]
    ac_rfl

private theorem bigEndian_cons (b : UInt8) (bs : List UInt8) :
    bigEndian (b :: bs) = b.toNat * 256 ^ bs.length + bigEndian bs := by
  simpa only [bigEndian, List.foldl_cons, Nat.mul_zero, Nat.zero_add] using fold_bigEndian bs b.toNat

private theorem bigEndian_lt (bs : List UInt8) : bigEndian bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [bigEndian_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 256]
    calc
      _ < (b.toNat + 1) * 256 ^ bs.length := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ b.toNat_lt

private theorem split_digits {x y r s base : Nat} (hr : r < base) (hs : s < base)
    (same : x * base + r = y * base + s) : x = y ∧ r = s := by
  have hi := congrArg (· / base) same
  simp only [Nat.mul_comm _ base, Nat.mul_add_div (by omega : 0 < base),
    Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, Nat.add_zero] at hi
  subst y
  exact ⟨rfl, Nat.add_left_cancel same⟩

private theorem bigEndian_injective {xs ys : List UInt8} (len : xs.length = ys.length)
    (value : bigEndian xs = bigEndian ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [bigEndian_cons, bigEndian_cons, len] at value
      have pair := split_digits (len ▸ bigEndian_lt xs) (bigEndian_lt ys) value
      simp only [List.cons.injEq]
      exact ⟨UInt8.toNat_inj.mp pair.1, ih len pair.2⟩

private theorem field_value (a : UInt8) (xs : List UInt8) :
    bigEndian (a :: xs) % 2 ^ (8 * (xs.length + 1) - 2) =
      a.toNat % 64 * 256 ^ xs.length + bigEndian xs := by
  let base := 256 ^ xs.length
  have bits : 2 ^ (8 * (xs.length + 1) - 2) = 64 * base := by
    rw [show 8 * (xs.length + 1) - 2 = 6 + 8 * xs.length by omega, Nat.pow_add, Nat.pow_mul]
  have small : a.toNat % 64 * base + bigEndian xs < 64 * base := calc
    _ < (a.toNat % 64 + 1) * base := by
      rw [Nat.add_mul, Nat.one_mul]
      have := bigEndian_lt xs
      dsimp [base] at *
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have whole : a.toNat * base + bigEndian xs =
      (64 * base) * (a.toNat / 64) + (a.toNat % 64 * base + bigEndian xs) := calc
    _ = (64 * (a.toNat / 64) + a.toNat % 64) * base + bigEndian xs :=
      congrArg (fun n => n * base + bigEndian xs) (Nat.div_add_mod _ _).symm
    _ = _ := by rw [Nat.add_mul]; ac_rfl
  rw [bigEndian_cons, bits, whole, Nat.mul_add_mod, Nat.mod_eq_of_lt small]

/-- At a known wire width the decoded integer identifies every byte of a complete field. -/
theorem complete_field_injective {a b : UInt8} {xs ys : List UInt8}
    (left : (a :: xs).length = wireBytes a) (right : (b :: ys).length = wireBytes b)
    (same : consume (a :: xs) = consume (b :: ys)) : a :: xs = b :: ys := by
  have result := same
  rw [show consume (a :: xs) = _ from by simpa using consume_field a xs [] left,
      show consume (b :: ys) = _ from by simpa using consume_field b ys [] right] at result
  obtain ⟨value, width⟩ := Prod.mk.inj result
  have len : xs.length = ys.length := by simp only [List.length_cons] at left right; omega
  rw [← left, ← right] at value
  simp only [List.length_cons, field_value] at value
  rw [len] at value
  have pair := split_digits (len ▸ bigEndian_lt xs) (bigEndian_lt ys) value
  have tags : a.toNat / 64 = b.toNat / 64 := (Nat.pow_right_inj (by decide : 1 < 2)).mp width
  have head : a.toNat = b.toNat := by have := pair.1; omega
  simp only [List.cons.injEq]
  exact ⟨UInt8.toNat_inj.mp head, bigEndian_injective len pair.2⟩

/-- Appending bytes after a complete integer preserves both results of this read. -/
theorem consume_finished {input : List UInt8} (ready : (consume input).2 ≠ 0)
    (suffix : List UInt8) : consume (input ++ suffix) = consume input := by
  cases input with
  | nil => exact (ready rfl).elim
  | cons h t =>
    have fits : wireBytes h ≤ (h :: t).length := by
      exact Nat.le_of_not_gt (fun short => ready ((consume_incomplete h t).2 short))
    have more : ¬ ((h :: t) ++ suffix).length < wireBytes h := by
      rw [List.length_append]; omega
    change (if ((h :: t) ++ suffix).length < wireBytes h then _ else
      (bigEndian (((h :: t) ++ suffix).take (wireBytes h)) % _, wireBytes h)) = _
    rw [ite_eq_right more, List.take_append_of_le_length fits]
    simp only [consume, ite_eq_right (Nat.not_lt_of_ge fits)]

/-! ## Distinguishing future reads -/

/-- Its first byte is a one-byte integer. Each possible last byte of a completion
    identifies how many new bytes the decoder consumed. -/
def distinguishingSuffix : List UInt8 := [1, 2, 3, 4, 5, 6, 7]

private theorem last_marker (p : List UInt8) {n : Nat} (pos : 0 < n) (bound : n ≤ 7) :
    ((p ++ distinguishingSuffix.take n).getLast?).map UInt8.toNat = some n := by
  have table : ∀ i : Fin 8, 0 < i.val →
      (distinguishingSuffix.take i.val).getLast? = some (UInt8.ofNat i.val) := by decide
  rw [List.getLast?_append, table ⟨n, by omega⟩ pos]
  change some (n % 256) = some n
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem finish_marked (h : UInt8) (t : List UInt8) (pending : (consume (h :: t)).2 = 0) :
    let k := wireBytes h - (h :: t).length
    0 < k ∧ k ≤ 7 ∧ (h :: (t ++ distinguishingSuffix.take k)).length = wireBytes h ∧
      consume ((h :: t) ++ distinguishingSuffix) = consume (h :: (t ++ distinguishingSuffix.take k)) ∧
      (consume ((h :: t) ++ distinguishingSuffix)).2 = wireBytes h := by
  let k := wireBytes h - (h :: t).length
  have short := (consume_incomplete h t).1 pending
  have widths := wireBytes_cases h
  have limits : 0 < k ∧ k ≤ 7 := by dsimp [k]; simp only [List.length_cons] at *; omega
  have used : (distinguishingSuffix.take k).length = k := by
    rw [List.length_take, Nat.min_eq_left]; exact limits.2
  have span : (h :: (t ++ distinguishingSuffix.take k)).length = wireBytes h := by
    simp only [List.length_cons, List.length_append, used]; dsimp [k]; simp only [List.length_cons] at *; omega
  have complete := consume_field h (t ++ distinguishingSuffix.take k) [] span
  simp only [List.append_nil] at complete
  have positive : 0 < wireBytes h := Nat.two_pow_pos _
  have ready : (consume (h :: (t ++ distinguishingSuffix.take k))).2 ≠ 0 := by rw [complete]; exact Nat.ne_of_gt positive
  have finish := consume_finished ready (distinguishingSuffix.drop k)
  simp only [List.cons_append, List.append_assoc, List.take_append_drop] at finish
  exact ⟨limits.1, limits.2, span, finish, congrArg Prod.snd (finish.trans complete)⟩

/-- Once both reads are pending, one fixed suffix distinguishes all different buffers. -/
theorem pending_prefix_injective {p q : List UInt8} (hp : (consume p).2 = 0)
    (hq : (consume q).2 = 0)
    (same : consume (p ++ distinguishingSuffix) = consume (q ++ distinguishingSuffix)) : p = q := by
  have emptyWidth : (consume distinguishingSuffix).2 = 1 := by decide
  cases p with
  | nil =>
    cases q with
    | nil => rfl
    | cons b ys =>
      obtain ⟨_, _, _, _, width⟩ := finish_marked b ys hq
      have short := (consume_incomplete b ys).1 hq
      have obs := congrArg Prod.snd same
      rw [List.nil_append, emptyWidth, width] at obs
      simp only [List.length_cons] at short; omega
  | cons a xs =>
    cases q with
    | nil =>
      obtain ⟨_, _, _, _, width⟩ := finish_marked a xs hp
      have short := (consume_incomplete a xs).1 hp
      have obs := congrArg Prod.snd same
      rw [List.nil_append, emptyWidth, width] at obs
      simp only [List.length_cons] at short; omega
    | cons b ys =>
      obtain ⟨apos, abound, aspan, afield, _⟩ := finish_marked a xs hp
      obtain ⟨bpos, bbound, bspan, bfield, _⟩ := finish_marked b ys hq
      have fields := complete_field_injective aspan bspan (afield.symm.trans (same.trans bfield))
      change (a :: xs) ++ _ = (b :: ys) ++ _ at fields
      have last := congrArg (fun bytes : List UInt8 => bytes.getLast?.map UInt8.toNat) fields
      rw [last_marker _ apos abound, last_marker _ bpos bbound] at last
      rw [Option.some.inj last] at fields
      exact List.append_cancel_right fields

/-- Two observations decide substitution for every future byte suffix. -/
theorem prefix_equivalence (p q : List UInt8) :
    (∀ suffix, consume (p ++ suffix) = consume (q ++ suffix)) ↔
      consume p = consume q ∧
      consume (p ++ distinguishingSuffix) = consume (q ++ distinguishingSuffix) := by
  constructor
  · intro all
    exact ⟨by simpa using all [], all distinguishingSuffix⟩
  · rintro ⟨now, probe⟩ suffix
    by_cases hp : (consume p).2 = 0
    · have hq : (consume q).2 = 0 := now ▸ hp
      rw [pending_prefix_injective hp hq probe]
    · have hq : (consume q).2 ≠ 0 := now ▸ hp
      rw [consume_finished hp, consume_finished hq, now]

/-- The checker runs any supplied decoder at the current cut and after the fixed suffix. -/
def equivalentPrefixes (decode : List UInt8 → Nat × Nat) (p q : List UInt8) : Bool :=
  decode p == decode q && decode (p ++ distinguishingSuffix) == decode (q ++ distinguishingSuffix)

theorem equivalentPrefixes_exact {decode : List UInt8 → Nat × Nat}
    (refines : ∀ input, decode input = consume input) (p q : List UInt8) :
    equivalentPrefixes decode p q = true ↔ ∀ s, decode (p ++ s) = decode (q ++ s) := by
  simp only [equivalentPrefixes, Bool.and_eq_true, beq_iff_eq, refines]
  exact (prefix_equivalence p q).symm

/-- Every shorter experiment leaves two different eight-byte integer prefixes pending. -/
theorem shorter_suffix_insufficient (s : List UInt8) (short : s.length < 7) :
    consume ([192] ++ s) = consume ([193] ++ s) ∧
    consume ([192] ++ distinguishingSuffix) ≠ consume ([193] ++ distinguishingSuffix) := by
  have wa : wireBytes 192 = 8 := by decide
  have wb : wireBytes 193 = 8 := by decide
  constructor
  · simp only [List.singleton_append, consume, wa, wb, List.length_cons,
      ite_eq_left (by omega : s.length + 1 < 8)]
  · decide

/-- No single final return distinguishes all buffers when only the value and width are observed. -/
theorem one_observation_insufficient (s : List UInt8) :
    ∃ p q : List UInt8, consume (p ++ s) = consume (q ++ s) ∧
      ¬ (∀ t, consume (p ++ t) = consume (q ++ t)) := by
  cases s with
  | nil =>
    refine ⟨[192], [193], rfl, fun all => ?_⟩
    exact (shorter_suffix_insufficient [] (by decide)).2 (all distinguishingSuffix)
  | cons b bs =>
    have span : ([64, b] : List UInt8).length = wireBytes 64 := by change 2 = wireBytes 64; decide
    have left := consume_field 64 [b] bs span
    have right := consume_field 64 [b] (b :: bs) span
    refine ⟨[64], [64,b], left.trans right.symm, fun all => ?_⟩
    have now := congrArg Prod.snd (all [])
    have full := congrArg Prod.snd (consume_field 64 [b] [] span)
    change 0 = (consume ([64, b] ++ [])).2 at now
    rw [full] at now
    contradiction

/-- A continuation can inspect the unread bytes after a successful read. -/
def readWithRemainder (input : List UInt8) : Option ((Nat × Nat) × List UInt8) :=
  let r := consume input
  if r.2 = 0 then none else some (r, input.drop r.2)

private theorem split_consumed {input : List UInt8} (ready : (consume input).2 ≠ 0) :
    ∃ h t, (h :: t).length = wireBytes h ∧ consume (h :: t) = consume input ∧
      (h :: t) ++ input.drop (consume input).2 = input := by
  cases input with
  | nil => exact (ready rfl).elim
  | cons h t =>
    have positive : 0 < wireBytes h := Nat.two_pow_pos _
    have fits := Nat.le_of_not_gt (fun short => ready ((consume_incomplete h t).2 short))
    let k := wireBytes h - 1
    have width : wireBytes h = k + 1 := by dsimp [k]; omega
    have bound : k ≤ t.length := by simp only [List.length_cons] at fits; omega
    have span : (h :: t.take k).length = wireBytes h := by
      simp only [List.length_cons, List.length_take, Nat.min_eq_left bound, width]
    have field := consume_field h (t.take k) [] span
    have rest := consume_field h (t.take k) (t.drop k) span
    simp only [List.append_nil] at field
    simp only [List.cons_append, List.take_append_drop] at rest
    refine ⟨h, t.take k, span, field.trans rest.symm, ?_⟩
    rw [rest]
    simp only [width, List.drop_succ_cons, List.cons_append, List.take_append_drop]

/-- A successful return together with its unread suffix determines the entire input. -/
theorem readWithRemainder_injective {p q : List UInt8} (ready : (consume p).2 ≠ 0)
    (same : readWithRemainder p = readWithRemainder q) : p = q := by
  have rhs : (consume q).2 ≠ 0 := by
    intro missing
    simp only [readWithRemainder, ite_eq_right ready, missing, ite_true] at same
    contradiction
  simp only [readWithRemainder, ite_eq_right ready, ite_eq_right rhs, Option.some.injEq,
    Prod.mk.injEq] at same
  obtain ⟨a, xs, ax, aval, al⟩ := split_consumed ready
  obtain ⟨b, ys, bys, bval, bl⟩ := split_consumed rhs
  have fields := complete_field_injective ax bys (aval.trans (same.1.trans bval.symm))
  rw [← al, fields, same.2, bl]

/-- When the continuation receives the tail, one fixed experiment distinguishes every buffer. -/
theorem remainder_probe_exact (p q : List UInt8) :
    readWithRemainder (p ++ distinguishingSuffix) = readWithRemainder (q ++ distinguishingSuffix)
      ↔ p = q := by
  constructor
  · intro same
    have ready : (consume (p ++ distinguishingSuffix)).2 ≠ 0 := by
      cases p with
      | nil => decide
      | cons h t =>
        by_cases ended : (consume (h :: t)).2 = 0
        · obtain ⟨_, _, _, _, width⟩ := finish_marked h t ended
          rw [width]
          exact Nat.ne_of_gt (Nat.two_pow_pos _)
        · rwa [consume_finished ended]
    exact List.append_cancel_right (readWithRemainder_injective ready same)
  · rintro rfl; rfl

/-! ## Encoding a pending prefix -/

/-- In a seven-byte pending prefix the top two bits are known. Shorter prefixes
    use a separate range, with six byte positions and an explicit length. -/
def prefixCode (p : List UInt8) : Nat :=
  if p.length = 7 then bigEndian p - 192 * 256 ^ 6
  else 2 ^ 54 + p.length * 256 ^ 6 + bigEndian p

private theorem pending_length {p : List UInt8} (pending : (consume p).2 = 0) : p.length ≤ 7 := by
  cases p with
  | nil => decide
  | cons h t =>
    have := (consume_incomplete h t).1 pending
    have := wireBytes_cases h
    omega

private theorem long_range {p : List UInt8} (pending : (consume p).2 = 0) (len : p.length = 7) :
    192 * 256 ^ 6 ≤ bigEndian p ∧ prefixCode p < 2 ^ 54 := by
  cases p with
  | nil => contradiction
  | cons h t =>
    have short := (consume_incomplete h t).1 pending
    have widths := wireBytes_cases h
    have width : wireBytes h = 8 := by omega
    have tag : h.toNat / 64 = 3 := (Nat.pow_right_inj (by decide : 1 < 2)).mp width
    have tl : t.length = 6 := by simp only [List.length_cons] at len; omega
    have high := bigEndian_lt (h :: t)
    rw [len] at high
    have low : 192 * 256 ^ 6 ≤ bigEndian (h :: t) := by
      rw [bigEndian_cons, tl]
      omega
    rw [prefixCode, ite_eq_left len]
    exact ⟨low, by omega⟩

private theorem short_value {p : List UInt8} (short : p.length ≤ 6) : bigEndian p < 256 ^ 6 :=
  Nat.lt_of_lt_of_le (bigEndian_lt _) (Nat.pow_le_pow_right (by decide) short)

theorem prefixCode_fits {p : List UInt8} (pending : (consume p).2 = 0) : prefixCode p < 2 ^ 55 := by
  by_cases len : p.length = 7
  · have := (long_range pending len).2; omega
  · have bound := pending_length pending
    have := short_value (p := p) (by omega)
    rw [prefixCode, ite_eq_right len]; omega

/-- Exactness is conditional on the cut having reported an incomplete integer. -/
theorem prefixCode_injective {p q : List UInt8} (hp : (consume p).2 = 0) (hq : (consume q).2 = 0)
    (same : prefixCode p = prefixCode q) : p = q := by
  by_cases lp : p.length = 7 <;> by_cases lq : q.length = 7
  · have lo := (long_range hp lp).1
    have ro := (long_range hq lq).1
    simp only [prefixCode, lp, lq, ite_true] at same
    exact bigEndian_injective (lp.trans lq.symm) (by omega)
  · have := (long_range hp lp).2
    rw [same, prefixCode, ite_eq_right lq] at this; omega
  · have := (long_range hq lq).2
    rw [← same, prefixCode, ite_eq_right lp] at this; omega
  · have pl := pending_length hp
    have ql := pending_length hq
    simp only [prefixCode, ite_eq_right lp, ite_eq_right lq, Nat.add_assoc, Nat.add_right_inj] at same
    have parts := split_digits (short_value (p := p) (by omega)) (short_value (p := q) (by omega)) same
    exact bigEndian_injective parts.1 parts.2

private def digits : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k) :: digits k (n % 256 ^ k)

private theorem digits_length (k n : Nat) : (digits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [digits, List.length_cons, ih]

private theorem digits_value (k n : Nat) (fits : n < 256 ^ k) : bigEndian (digits k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero] at fits; change 0 = n; omega
  | succ k ih =>
    have positive : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have top : n / 256 ^ k < 256 := (Nat.div_lt_iff_lt_mul positive).2 (by
      simpa only [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256] using fits)
    rw [digits, bigEndian_cons, digits_length, ih _ (Nat.mod_lt _ positive)]
    change n / 256 ^ k % 256 * 256 ^ k + n % 256 ^ k = n
    rw [Nat.mod_eq_of_lt top, Nat.mul_comm]
    exact Nat.div_add_mod _ _

private def prefixCandidate (word : Fin (2 ^ 55)) : List UInt8 :=
  if word.val < 2 ^ 54 then digits 7 (192 * 256 ^ 6 + word.val) else
    let short := word.val - 2 ^ 54
    digits (short / 256 ^ 6) (short % 256 ^ 6)

/-- Accept precisely the 55-bit messages that encode a pending input. -/
def restorePrefix (word : Fin (2 ^ 55)) : Option (List UInt8) :=
  let p := prefixCandidate word
  if (consume p).2 = 0 ∧ prefixCode p = word.val then some p else none

private theorem candidate_roundtrip (p : List UInt8) (pending : (consume p).2 = 0) :
    prefixCandidate ⟨prefixCode p, prefixCode_fits pending⟩ = p := by
  by_cases len : p.length = 7
  · obtain ⟨low, tag⟩ := long_range pending len
    simp only [prefixCandidate, ite_eq_left tag]
    have raw : 192 * 256 ^ 6 + prefixCode p = bigEndian p := by
      rw [prefixCode, ite_eq_left len]; omega
    rw [raw]
    exact bigEndian_injective ((digits_length _ _).trans len.symm)
      (digits_value _ _ (len ▸ bigEndian_lt p))
  · have pl := pending_length pending
    have value := short_value (p := p) (by omega)
    have code : prefixCode p = 2 ^ 54 + p.length * 256 ^ 6 + bigEndian p := by
      rw [prefixCode, ite_eq_right len]
    simp only [prefixCandidate, ite_eq_right (by omega : ¬ prefixCode p < 2 ^ 54)]
    have tag : (prefixCode p - 2 ^ 54) / 256 ^ 6 = p.length := by omega
    have payload : (prefixCode p - 2 ^ 54) % 256 ^ 6 = bigEndian p := by omega
    rw [tag, payload]
    exact bigEndian_injective (digits_length _ _) (digits_value _ _ (bigEndian_lt p))

theorem restorePrefix_exact (word : Fin (2 ^ 55)) (p : List UInt8) :
    restorePrefix word = some p ↔ (consume p).2 = 0 ∧ prefixCode p = word.val := by
  constructor
  · intro gets
    simp only [restorePrefix] at gets
    split at gets
    · rename_i valid
      exact Option.some.inj gets ▸ valid
    · contradiction
  · rintro ⟨pending, code⟩
    have eq : word = ⟨prefixCode p, prefixCode_fits pending⟩ := Fin.ext code.symm
    subst word
    simp only [restorePrefix, candidate_roundtrip p pending, pending, and_self, ite_true]

private theorem code_witness (i : Fin (2 ^ 54 + 1)) :
    ∃ p, (consume p).2 = 0 ∧ prefixCode p = i.val := by
  by_cases long : i.val < 2 ^ 54
  · let raw := 192 * 256 ^ 6 + i.val
    let p := digits 7 raw
    have plen : p.length = 7 := digits_length _ _
    have value : bigEndian p = raw := digits_value 7 raw (by dsimp [raw]; omega)
    have top : wireBytes (UInt8.ofNat (raw / 256 ^ 6)) = 8 := by
      have byte : raw / 256 ^ 6 < 256 := by dsimp [raw]; omega
      have tag : (raw / 256 ^ 6 % 256) / 64 = 3 := by dsimp [raw] at *; omega
      change 2 ^ ((raw / 256 ^ 6 % 256) / 64) = 8
      rw [tag]
    refine ⟨p, (consume_incomplete _ _).2 ?_, ?_⟩
    · change p.length < wireBytes (UInt8.ofNat (raw / 256 ^ 6))
      rw [plen, top]; decide
    · rw [prefixCode, ite_eq_left plen, value]; dsimp [raw]; omega
  · refine ⟨[], rfl, ?_⟩
    change 2 ^ 54 = i.val
    have := i.isLt; omega

private theorem finite_message_count {a b : Nat} (f : Fin a → Fin b)
    (inj : ∀ {i j}, f i = f j → i = j) : a ≤ b := by
  have distinct : ((List.finRange a).map f).Nodup :=
    (List.nodup_finRange a).map (f := f) (fun _ _ ne eq => ne (inj eq))
  have subset : (List.finRange a).map f ⊆ List.finRange b :=
    fun x _ => List.mem_finRange x
  simpa using distinct.length_le_of_subset subset

/-- Any summary that preserves every future decoder return needs at least
    2^54 + 1 possible messages, hence at least 55 fixed bits. -/
theorem pending_message_bound {n : Nat} (message : List UInt8 → Fin n)
    (sound : ∀ p q, (consume p).2 = 0 → (consume q).2 = 0 → message p = message q →
      ∀ s, consume (p ++ s) = consume (q ++ s)) : 2 ^ 54 < n := by
  classical
  let p (i : Fin (2 ^ 54 + 1)) := (code_witness i).choose
  have hp (i) : (consume (p i)).2 = 0 ∧ prefixCode (p i) = i.val := (code_witness i).choose_spec
  let send (i) := message (p i)
  have inj {i j} (h : send i = send j) : i = j := by
    have same := pending_prefix_injective (hp i).1 (hp j).1
      (sound _ _ (hp i).1 (hp j).1 h distinguishingSuffix)
    exact Fin.ext ((hp i).2.symm.trans ((congrArg prefixCode same).trans (hp j).2))
  exact Nat.lt_of_succ_le (finite_message_count send inj)

/-- Exact fixed-width communication cost at an arbitrary pending cut, with the
    decoder and the fact of incompleteness shared by both participants. -/
theorem pending_fixed_bits (bits : Nat) :
    (∃ message : List UInt8 → Fin (2 ^ bits),
      ∀ p q, (consume p).2 = 0 → (consume q).2 = 0 → message p = message q →
        ∀ s, consume (p ++ s) = consume (q ++ s)) ↔ 55 ≤ bits := by
  constructor
  · rintro ⟨message, sound⟩
    have power := pending_message_bound message sound
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp power
    omega
  · intro enough
    refine ⟨fun p => ⟨prefixCode p % 2 ^ bits, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ?_⟩
    intro p q hp hq same s
    have bound : 2 ^ 55 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) enough
    have codes := congrArg Fin.val same
    change prefixCode p % 2 ^ bits = prefixCode q % 2 ^ bits at codes
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (prefixCode_fits hp) bound),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (prefixCode_fits hq) bound)] at codes
    rw [prefixCode_injective hp hq codes]

/-! ## Handoff with a shared vocabulary of reachable prefixes -/

theorem prefix_index_restores {allowed : List (List UInt8)} {p : List UInt8}
    (mem : p ∈ allowed) : allowed[allowed.idxOf p]? = some p := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem), List.getElem_idxOf]

/-- With a shared vocabulary, one message per distinct reachable pending
    prefix is both necessary and sufficient to preserve all future reads. -/
theorem pending_vocabulary_messages (allowed : List (List UInt8)) (unique : allowed.Nodup)
    (pending : ∀ p ∈ allowed, (consume p).2 = 0) (n : Nat) :
    (∃ send : {p // p ∈ allowed} → Fin n, ∀ p q, send p = send q →
      ∀ s, consume (p.val ++ s) = consume (q.val ++ s)) ↔ allowed.length ≤ n := by
  constructor
  · rintro ⟨send, sound⟩
    let entry (i : Fin allowed.length) : {p // p ∈ allowed} :=
      ⟨allowed[i.val], List.getElem_mem _⟩
    apply finite_message_count (fun i => send (entry i))
    intro i j reported
    have equal := pending_prefix_injective (pending _ (entry i).property)
      (pending _ (entry j).property) (sound _ _ reported distinguishingSuffix)
    exact Fin.ext (unique.getElem_inj.mp equal)
  · intro count
    refine ⟨fun p => ⟨allowed.idxOf p.val,
      Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem p.property) count⟩, ?_⟩
    intro p q reported s
    have seen := congrArg (fun i : Nat => allowed[i]?) (congrArg Fin.val reported)
    have same := Option.some.inj ((prefix_index_restores p.property).symm.trans
      (seen.trans (prefix_index_restores q.property)))
    rw [same]

end Koto.Protocol.QUIC
