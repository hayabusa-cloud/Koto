import RippleLine

/-! The endpoints may know only a prefix of the architecture.
An observation shared when selecting an address must determine that
address in every compatible history. Different waves can have
different witnesses for an address conflict. -/
namespace Koto.RipplePolicy
open RippleClock RippleBank RippleWidth RippleLine

variable {C A O : Type}

/-- What both endpoints can use when assigning wave r. -/
structure Observation (C O : Type) where
  view : C → Nat → O
  earlier : ∀ {c b r i}, view c r = view b r → i ≤ r → view c i = view b i

variable (o : Observation C O)

def Adapted (code : C → Nat → Nat) :=
  ∀ c b r, o.view c r = o.view b r → code c r = code b r

theorem causal (lo : C → Nat → Nat) (seen : Adapted o lo) :
    Adapted o (fun c => pick (lo c)) := by
  intro c b r eq
  have agree (i) (h : i ≤ r) : stamp (lo c) i = stamp (lo b) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [stamp,stamp,ih (by omega),seen c b i (o.earlier eq (by omega))]
  change pick (lo c) r = pick (lo b) r
  rw [pick,pick,agree r (Nat.le_refl _),seen c b r eq]

variable [DecidableEq A] (src : C → Nat → A → A) (d : A)

/-- A compiler supplies the least guaranteed number of reads.
The second field certifies sharpness within each observation. -/
structure Envelope (lo : C → Nat → Nat) : Prop where
  least : ∀ c b r, o.view c r = o.view b r → lo c r ≤ left (src b) d r
  attained : ∀ c r, ∃ b, o.view c r = o.view b r ∧ lo c r = left (src b) d r

variable {lo : C → Nat → Nat}

theorem visible (e : Envelope o src d lo) : Adapted o lo := by
  intro c b r eq
  obtain ⟨a,u,v⟩ := e.attained c r
  obtain ⟨g,w,x⟩ := e.attained b r
  exact Nat.le_antisymm (x.symm ▸ e.least c g r (eq.trans w))
    (v.symm ▸ e.least b a r (eq.symm.trans u))

theorem robust (e : Envelope o src d lo) (xs : List A) (all : ∀ i, i ∈ xs)
    (n : Nat) (code : C → Nat → Nat) (obs : Adapted o code) :
    (∀ c, Safe (src c) d n (code c)) ↔ ∀ c, Separate (lo c) n (code c) := by
  constructor
  · intro safe c i j lt h conflict
    obtain ⟨b,eq,meet⟩ := e.attained c j
    rw [obs c b i (o.earlier eq (by omega)),obs c b j eq]
    exact (criterion _ _ xs all n _).mp (safe b) i j lt h (meet ▸ conflict)
  intro sep c
  apply (criterion _ _ xs all n _).mpr
  exact fun i j lt h meet => sep c i j lt h (Nat.le_trans (e.least c c j rfl) meet)

/-- Exact capacity under partial information. The implementing selector
is the same for every stopping horizon, even on an infinite policy tree. -/
theorem budget (e : Envelope o src d lo) (xs : List A) (all : ∀ i, i ∈ xs) (n q : Nat) :
    (∃ code, Adapted o code ∧ ∀ c, Safe (src c) d n (code c) ∧ ∀ i < n, code c i < q) ↔
    ∀ c, tail (lo c) n 0 ≤ q := by
  constructor
  · rintro ⟨code,obs,safe⟩ c
    have sep := (robust o src d e xs all n code obs).mp (fun a => (safe a).1)
    have valid (r) := Nat.le_trans (e.least c c r rfl) (bounded (src c) d r _)
    obtain ⟨k,w⟩ := tight (lo c) valid n
    exact w ▸ lower _ n _ (sep c) q (safe c).2 k
  intro h
  have obs := causal o _ (visible o src d e)
  have safe := (robust o src d e xs all n _ obs).mpr (fun c => separates _ _)
  exact ⟨_,obs,fun c => ⟨safe c,fun i m => Nat.lt_of_lt_of_le (address (lo c) n i m) (h c)⟩⟩


/-- Executable for a finite cover of the relevant information set.
Candidates outside that set may occur arbitrarily often. -/
def minimum (c : C) (r : Nat) : List C → Nat
  | [] => left (src c) d r
  | b::bs => min (left (src b) d r) (minimum c r bs)

theorem finite (choices : C → Nat → List C)
    (covers : ∀ c b r, b ∈ choices c r ↔ o.view c r = o.view b r) :
    Envelope o src d (fun c r => minimum src d c r (choices c r)) := by
  constructor
  · intro c b r h
    have mem := (covers c b r).mpr h
    generalize choices c r = cs at mem ⊢
    induction cs with
    | nil => contradiction
    | cons a cs ih =>
      rw [minimum]
      rcases List.mem_cons.mp mem with eq|t
      · subst a; exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.min_le_right _ _) (ih t)
  intro c r
  have sub := fun b => (covers c b r).mp
  generalize choices c r = cs at sub ⊢
  induction cs with
  | nil => exact ⟨c,rfl,rfl⟩
  | cons a cs ih =>
    obtain ⟨b,h,eq⟩ := ih (fun b m => sub b (List.mem_cons_of_mem _ m))
    rw [minimum,eq]
    by_cases lt : left (src a) d r ≤ left (src b) d r
    · exact ⟨a,sub _ List.mem_cons_self,Nat.min_eq_left lt⟩
    exact ⟨b,h,Nat.min_eq_right (by omega)⟩

theorem informed (knows : ∀ c b r, o.view c r = o.view b r → src c r = src b r) :
    Envelope o src d (fun c => left (src c) d) := by
  refine ⟨?_,fun c _ => ⟨c,rfl,rfl⟩⟩
  intro c b r eq
  have same (i) (h : i ≤ r) (j) : clock (src c) d i j = clock (src b) d i j := by
    induction i generalizing j with
    | zero => rfl
    | succ i ih =>
      rw [clock,clock,knows c b i (o.earlier eq (by omega)),ih (by omega),ih (by omega)]
  rw [left,left,knows c b r eq,same r (Nat.le_refl _)]
  exact Nat.le_refl _

/-- At most one nonidentity routing wave, placed at an arbitrary time.
The histories agree until it arrives. -/
def pulse (f : A → A) (t r : Nat) : A → A := if t = r then f else id

def past (lag : Nat) : Observation Nat (Option Nat) where
  view t r := if t+lag ≤ r then some t else none
  earlier := by
    intro c b r i eq le
    split at eq <;> split at eq <;> simp_all <;> split <;> split <;> simp_all <;> omega

variable (f : A → A)

theorem pulseLeft (away : f d ≠ d) (t r : Nat) :
    left (pulse f t) d r = if t = r then 0 else r := by
  rw [left]
  by_cases eq : t = r
  · subst t
    rw [pulse,ite_eq_left rfl,ite_eq_left rfl]
    suffices ∀ i ≤ r, clock (pulse f r) d i (f d) = 0 from this r (Nat.le_refl _)
    intro i h
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [clock,ite_eq_right away,pulse,ite_eq_right (by omega),id_eq,ih (by omega)]
      rfl
  rw [pulse,ite_eq_right eq,ite_eq_right eq,id_eq]
  cases r with
  | zero => rfl
  | succ r => rw [clock,ite_eq_left rfl]


def Fits (obs : Observation C O) (routes : C → Nat → A → A) (dst : A) (n q : Nat) :=
  ∃ code, Adapted obs code ∧ ∀ c, Safe (routes c) dst n (code c) ∧ ∀ i < n, code c i < q

/-- Learning even the entire past, but missing the current decision,
can require unbounded storage. The lower bound holds on a path whose
first n physical waves are all identities. -/
theorem delay (away : f d ≠ d) (xs : List A) (all : ∀ i, i ∈ xs) (n q : Nat) :
    Fits (past 1) (pulse f) d n q ↔ n ≤ q := by
  let low := fun t r : Nat => if t < r then r else 0
  have e : Envelope (past 1) (pulse f) d low := by
    constructor
    · intro c b r eq
      rw [pulseLeft d f away]
      simp only [past] at eq
      unfold low
      split at eq <;> split at eq <;> simp_all <;> split <;> try split <;> omega
    intro c r
    by_cases h : c < r
    · exact ⟨c,rfl,by rw [pulseLeft d f away];simp [low,h,Nat.ne_of_lt h]⟩
    exact ⟨r,by simp [past,show ¬c+1 ≤ r by omega],by simp [pulseLeft d f away,low,h]⟩
  rw [Fits,budget _ _ _ e xs all]
  constructor
  · intro h
    have a := h n
    rw [saturated _ n (by intro r lt; simp [low,show ¬n < r by omega])] at a
    exact a
  intro h t
  exact Nat.le_trans (by unfold tail total; simpa using
    (List.length_filter_le (fun i => decide (0 < stamp (low t) n i)) (List.range n))) h

theorem timely (away : f d ≠ d) (xs : List A) (all : ∀ i, i ∈ xs) (n : Nat) :
    Fits (past 0) (pulse f) d n 2 := by
  let code := fun t r : Nat => if t = r then 1 else 0
  refine ⟨code,?_,fun t => ⟨(criterion _ _ xs all n _).mpr ?_,?_⟩⟩
  · intro c b r eq
    simp only [past] at eq
    unfold code
    split at eq <;> split at eq <;> simp_all <;> split <;> try split <;> omega
  · intro i j lt _ meet
    rw [pulseLeft d f away] at meet
    have eq : t = j := by split at meet <;> omega
    simp [code,eq,show j ≠ i by omega]
  intro i _
  unfold code
  split <;> omega

end Koto.RipplePolicy
