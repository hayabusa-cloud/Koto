import Proof.WebSocketText

namespace Koto.Protocol

/-- A language of completions at each cut. Every length from the shortest
    completion onward is attained. This premise is used to observe capacity. -/
structure CompletionFamily (Q A : Type) where
  language : Q → List A → Prop
  need : Q → Nat
  lower : ∀ q w, language q w → need q ≤ w.length
  fill : ∀ q n, need q ≤ n → ∃ w, language q w ∧ w.length = n

namespace CompletionFamily

variable (f : CompletionFamily Q A)

def accepts (q : Q) (r : Nat) (w : List A) := w.length ≤ r ∧ f.language q w
def key (q : Q) (r : Nat) := if f.need q ≤ r then some (q, r) else none
def agree (q : Q) (r : Nat) (t : Q) (s : Nat) := ∀ w, f.accepts q r w ↔ f.accepts t s w

/-- Once both cuts can finish, a short suffix already distinguishes them. -/
def Separated := ∀ q t, q ≠ t → ∃ w, w.length ≤ max (f.need q) (f.need t) ∧
  ¬(f.language q w ↔ f.language t w)

private theorem capacity (eq : f.agree q r t s) (room : f.need q ≤ r) :
    f.need t ≤ s ∧ r ≤ s := by
  obtain ⟨w, hw, len⟩ := f.fill q r room
  have other := (eq w).mp ⟨Nat.le_of_eq len, hw⟩
  exact ⟨Nat.le_trans (f.lower t w other.2) other.1, len ▸ other.1⟩

theorem agreement (sep : f.Separated) : f.agree q r t s ↔ f.key q r = f.key t s := by
  constructor
  · intro eq
    by_cases room : f.need q ≤ r
    · obtain ⟨room', le⟩ := f.capacity eq room
      have same := Nat.le_antisymm le (f.capacity (fun w => (eq w).symm) room').2
      subst s
      have sameState : q = t := by
        apply Classical.byContradiction
        intro different
        obtain ⟨w, short, diff⟩ := sep q t different
        have fits : w.length ≤ r := by omega
        exact diff (by simpa [accepts, fits] using eq w)
      subst t
      rfl
    · have room' : ¬f.need t ≤ s := fun h => room (f.capacity (fun w => (eq w).symm) h).1
      simp [key, room, room']
  · intro eq w
    by_cases room : f.need q ≤ r <;> by_cases room' : f.need t ≤ s <;>
      simp [key, room, room'] at eq
    · obtain ⟨rfl, rfl⟩ := eq
      rfl
    · exact ⟨fun h => (room (Nat.le_trans (f.lower q w h.2) h.1)).elim,
             fun h => (room' (Nat.le_trans (f.lower t w h.2) h.1)).elim⟩

/-- The short separation premise is also necessary for this proposed summary
    to be exact at every capacity. Check a pair at their first common budget. -/
theorem criterion : (∀ q r t s, f.agree q r t s ↔ f.key q r = f.key t s) ↔ f.Separated := by
  constructor
  · intro exactAt q t different
    apply Classical.byContradiction
    intro missing
    let r := max (f.need q) (f.need t)
    have eq : f.agree q r t r := by
      intro w
      by_cases fit : w.length ≤ r
      · have same : f.language q w ↔ f.language t w := Classical.byContradiction
          (fun diff => missing ⟨w, fit, diff⟩)
        simp [accepts, fit, same]
      · simp [accepts, fit]
    have keys := (exactAt q r t r).mp eq
    have a : f.need q ≤ r := Nat.le_max_left ..
    have b : f.need t ≤ r := Nat.le_max_right ..
    simp [key, a, b, different] at keys
  · intro sep q r t s
    exact f.agreement sep

/-- The greatest offered capacity grant decides equivalence for every allowed
    smaller grant, including protocols with an optional live limit change. -/
theorem grants (sep : f.Separated) (allowed : Nat → Prop) (top : allowed d)
    (largest : ∀ k, allowed k → k ≤ d) :
    (∀ k, allowed k → f.agree q (r + k) t (s + k)) ↔ f.key q (r+d) = f.key t (s+d) := by
  constructor
  · intro all
    exact (f.agreement sep).mp (all d top)
  · intro h k hk
    apply (f.agreement sep).mpr
    have bound := largest k hk
    by_cases room : f.need q ≤ r+d <;> by_cases room' : f.need t ≤ s+d <;>
      simp [key, room, room'] at h
    · obtain ⟨rfl, same⟩ := h
      have : r = s := by omega
      subst s
      rfl
    · have a : ¬f.need q ≤ r+k := by omega
      have b : ¬f.need t ≤ s+k := by omega
      simp [key, a, b]

end CompletionFamily

namespace WebSocket.Text

private def shortest (q : State) : List Byte := q.slots.map Span.low

private theorem shortest_finishes (q : State) : run q (shortest q) = some .ready := by cases q <;> decide

private theorem padding (n : Nat) : run .ready (List.replicate n 0) = some .ready := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, run, step, lead] using ih

def family : CompletionFamily State Byte where
  language q := Suffix q.slots
  need q := q.slots.length
  lower _ _ h := required_bytes h
  fill q n enough := by
    refine ⟨shortest q ++ List.replicate (n - q.slots.length) 0,
      (grammar_iff _ _).mpr ?_, ?_⟩
    · simp [run_append, shortest_finishes, padding]
    · simp [shortest, Nat.add_sub_of_le enough]

private def probes : List (List Byte) :=
  [[], [0x80], [0x80,0x80], [0xa0,0x80], [0x80,0x80,0x80], [0x90,0x80,0x80]]

private def separates (q t : State) (w : List Byte) : Bool :=
  w.length ≤ max q.slots.length t.slots.length &&
    ((run q w == some .ready) != (run t w == some .ready))

theorem separated : family.Separated := by
  intro q t different
  have lookup : probes.any (separates q t) = true := by
    cases q <;> cases t <;> first | contradiction | decide
  obtain ⟨w, _, hit⟩ := List.any_eq_true.mp lookup
  obtain ⟨short, counts⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨w, of_decide_eq_true short, ?_⟩
  change ¬(Suffix q.slots w ↔ Suffix t.slots w)
  rw [grammar_iff, grammar_iff]
  intro same
  by_cases yes : run q w = some .ready
  · simp [yes, same.mp yes] at counts
  · have no := mt same.mpr yes
    simp [beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr no] at counts

/-- The complete decision for all future suffixes of this open message. -/
theorem completion_iff (q t : State) (r s : Nat) :
    (∀ word, Completes q r word ↔ Completes t s word) ↔ family.key q r = family.key t s :=
  family.agreement separated

def exampleLead : State → Byte
  | .ready => 0x41 | .one => 0xc2 | .two => 0xe1 | .three => 0xf1
  | .afterE0 => 0xe0 | .afterED => 0xed | .afterF0 => 0xf0 | .afterF4 => 0xf4

/-- All eight residuals can occur after exactly one nonfinal data byte. -/
theorem reachable (q : State) : run .ready [exampleLead q] = some q := by cases q <;> decide

theorem grants_iff (q t : State) (r s : Nat) :
    (∀ k, k ≤ 3 → ∀ w, Completes q (r+k) w ↔ Completes t (s+k) w) ↔ q = t ∧ r = s := by
  have bound (x : State) : family.need x ≤ 3 := by cases x <;> decide
  have a : family.need q ≤ r+3 := by have := bound q; omega
  have b : family.need t ≤ s+3 := by have := bound t; omega
  have grant := family.grants (q := q) (t := t) (r := r) (s := s)
    separated (· ≤ 3) (Nat.le_refl 3) (fun _ h => h)
  change (∀ k, k ≤ 3 → family.agree q (r+k) t (s+k)) ↔ q = t ∧ r = s
  simpa only [CompletionFamily.key, a, b, ite_true, Option.some.injEq,
    Prod.mk.injEq, Nat.add_right_cancel_iff] using grant

/-- With two extra bytes the distinct, reachable four-byte lead classes can
    still share a state. A third byte of room separates them. -/
theorem three_necessary :
    (∀ k, k ≤ 2 → ∀ w, Completes .afterF0 k w ↔ Completes .afterF4 k w) ∧
    ¬(∀ w, Completes .afterF0 3 w ↔ Completes .afterF4 3 w) := by
  constructor
  · intro k hk
    apply (completion_iff ..).mpr
    have h : ¬3 ≤ k := by omega
    simp [CompletionFamily.key, family, State.slots, h]
  · rw [completion_iff]
    decide

def Reached (limit : Nat) (q : State) (room : Nat) : Prop :=
  ∃ bytes, bytes.length ≤ limit ∧ run .ready bytes = some q ∧ room = limit - bytes.length

theorem reached_iff : Reached limit q r ↔ (q = .ready ∧ r = limit) ∨ r < limit := by
  constructor
  · rintro ⟨bytes, fits, runPrefix, rfl⟩
    cases bytes with
    | nil => exact Or.inl ⟨(Option.some.inj runPrefix).symm, rfl⟩
    | cons b bs => right; simp at fits ⊢; omega
  · rintro (⟨rfl, rfl⟩ | short)
    · exact ⟨[], by simp, rfl, rfl⟩
    · refine ⟨List.replicate (limit-r-1) 0 ++ [exampleLead q], ?_, ?_, ?_⟩
      · simp; omega
      · simp [run_append, padding, reachable]
      · simp; omega

private def available : Nat → List State
  | 0 => [.ready]
  | 1 => [.ready, .one]
  | 2 => [.ready, .one, .two, .afterE0, .afterED]
  | _+3 => [.ready, .one, .two, .three, .afterE0, .afterED, .afterF0, .afterF4]

private theorem available_iff (q : State) (r : Nat) : q ∈ available r ↔ family.need q ≤ r := by
  match r with
  | 0 | 1 | 2 => cases q <;> decide
  | n+3 => cases q <;> simp [available, family, State.slots] <;> omega

private def below : Nat → List (State × Nat)
  | 0 => []
  | r+1 => ((available r).map (fun q => (q,r))) ++ below r

private theorem below_iff : (q,r) ∈ below n ↔ r < n ∧ family.need q ≤ r := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    simp only [below, List.mem_append, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨p, hp, rfl, rfl⟩ | ⟨lt, fits⟩)
      · exact ⟨Nat.lt_succ_self _, (available_iff _ _).mp hp⟩
      · exact ⟨by omega, fits⟩
    · rintro ⟨lt, fits⟩
      by_cases same : n = r
      · subst r
        exact Or.inl ⟨_, (available_iff _ _).mpr fits, rfl, rfl⟩
      · exact Or.inr ⟨by omega, fits⟩

private theorem below_distinct (n : Nat) : (below n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have distinct : (available n).Nodup := by
      match n with | 0 | 1 | 2 | _+3 => simp only [available]; decide
    apply List.nodup_append.mpr
    refine ⟨distinct.map _ (fun _ _ h eq => h (congrArg Prod.fst eq)), ih, ?_⟩
    rintro _ inLayer ⟨q,r⟩ earlier rfl
    have lt := (below_iff.mp earlier).1
    obtain ⟨_, _, eq⟩ := List.mem_map.mp inLayer
    have same := congrArg Prod.snd eq
    change n = r at same
    omega

/-- One code per observable completion language at a fixed initial limit. -/
def codes (limit : Nat) : List (Option (State × Nat)) :=
  (if limit = 0 then [] else [none]) ++ (((.ready, limit) :: below limit).map some)

theorem codes_distinct (limit : Nat) : (codes limit).Nodup := by
  have live : ((.ready, limit) :: below limit).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl _) (below_iff.mp h).1, below_distinct _⟩
  have unique : (((.ready, limit) :: below limit).map some).Nodup :=
    live.map some (fun _ _ h eq => h (Option.some.inj eq))
  by_cases zero : limit = 0 <;> simpa [codes, zero] using unique

theorem codes_exact (limit : Nat) (k : Option (State × Nat)) :
    k ∈ codes limit ↔ ∃ q r, Reached limit q r ∧ family.key q r = k := by
  cases k with
  | none =>
    have member : none ∈ codes limit ↔ limit ≠ 0 := by
      by_cases zero : limit = 0 <;> simp [codes, zero]
    rw [member]
    constructor
    · intro nonzero
      exact ⟨.afterF0, 0, reached_iff.mpr (Or.inr (by omega)), rfl⟩
    · rintro ⟨q, r, hit, key⟩ rfl
      obtain ⟨rfl, rfl⟩ | impossible := reached_iff.mp hit
      · contradiction
      · omega
  | some pair =>
    obtain ⟨q,r⟩ := pair
    have member : some (q,r) ∈ codes limit ↔
        (q = .ready ∧ r = limit) ∨ (r < limit ∧ family.need q ≤ r) := by
      by_cases zero : limit = 0 <;> simp [codes, zero, below_iff]
    rw [member]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨lt,room⟩)
      · exact ⟨_, _, reached_iff.mpr (Or.inl ⟨rfl,rfl⟩), by simp [CompletionFamily.key, family, State.slots]⟩
      · exact ⟨q,r,reached_iff.mpr (Or.inr lt), by simp [CompletionFamily.key, room]⟩
    · rintro ⟨t, s, hit, key⟩
      unfold CompletionFamily.key at key
      split at key <;> rename_i h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj key)
        exact (reached_iff.mp hit).imp_right (fun lt => ⟨lt,h⟩)
      · contradiction

theorem code_count (n : Nat) : (codes (n+3)).length = 8*n+10 := by
  have count : (below (n+3)).length = 8*n+8 := by
    induction n with
    | zero => decide
    | succ n ih =>
      change (((available (n+3)).map _ ++ below (n+3)).length) = _
      simp [available, ih, Nat.mul_succ]
  simp [codes, count]

theorem small_counts : (codes 0).length = 1 ∧ (codes 1).length = 3 ∧ (codes 2).length = 5 := by decide

/-- An assembly callback observes the complete payload exactly once at End. -/
def Publishes (past : List Byte) (q : State) (room : Nat) (future output : List Byte) : Prop :=
  Completes q room future ∧ output = past ++ future

def retained (past : List Byte) (q : State) (room : Nat) : Option (List Byte × Nat) :=
  if family.need q ≤ room then some (past,room) else none

theorem publication_iff (a : run .ready past = some q) (b : run .ready previous = some t) :
    (∀ w output, Publishes past q r w output ↔ Publishes previous t s w output) ↔
      retained past q r = retained previous t s := by
  constructor
  · intro same
    have completion : ∀ w, Completes q r w ↔ Completes t s w := fun w =>
      ⟨fun h => ((same w _).mp ⟨h,rfl⟩).1, fun h => ((same w _).mpr ⟨h,rfl⟩).1⟩
    have keys := (completion_iff ..).mp completion
    by_cases room : family.need q ≤ r <;> by_cases other : family.need t ≤ s <;>
      simp [CompletionFamily.key, room, other] at keys
    · obtain ⟨rfl,rfl⟩ := keys
      obtain ⟨w, hw, len⟩ := family.fill q r room
      have eq := ((same w _).mp ⟨⟨Nat.le_of_eq len,hw⟩,rfl⟩).2
      rw [List.append_cancel_right eq]
    · simp [retained, room, other]
  · intro key w output
    by_cases room : family.need q ≤ r <;> by_cases other : family.need t ≤ s <;>
      simp [retained, room, other] at key
    · obtain ⟨rfl,rfl⟩ := key
      have same := Option.some.inj (a.symm.trans b)
      subst t
      rfl
    · exact ⟨fun h => (room (Nat.le_trans (required_bytes h.1.2) h.1.1)).elim,
             fun h => (other (Nat.le_trans (required_bytes h.1.2) h.1.1)).elim⟩

def ascii (b : Fin 128) : Byte := ⟨b.val, by have := b.isLt; omega⟩

theorem ascii_ready (past : List (Fin 128)) : run .ready (past.map ascii) = some .ready := by
  induction past with
  | nil => rfl
  | cons b _ ih =>
    have low : ascii b < 0x80 := b.isLt
    simpa [run, step, lead, low] using ih

/-- Even the empty last fragment distinguishes every ASCII prefix when
    the successor owes the original payload to an assembly callback. -/
theorem ascii_publication (x y : List (Fin 128)) (r : Nat) :
    (∀ out, Publishes (x.map ascii) .ready r [] out ↔ Publishes (y.map ascii) .ready r [] out) ↔ x = y := by
  have ends : Completes .ready r [] := ⟨Nat.zero_le _, (grammar_iff ..).mpr rfl⟩
  constructor
  · intro all
    have eq := ((all _).mp ⟨ends, rfl⟩).2
    have injective (i j : Fin 128) (h : ascii i = ascii j) : i = j :=
      Fin.ext (congrArg (fun b : Byte => b.val) h)
    exact (List.map_inj_right injective).mp (by simpa using eq)
  · rintro rfl out
    rfl

end WebSocket.Text
end Koto.Protocol
