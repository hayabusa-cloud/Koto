import Proof.PortPolicy

/-! Ordered placement for a table and binary relays. Each leaf supplies
    an absolute readiness bound. One merge costs one more service unit
    after both inputs are ready. The bid never influences the grouping. -/
namespace Koto.Port.Tournament.Schedule

abbrev Seat := Fin 3 × Nat

inductive Layout where
  | leaf (s : Seat)
  | fork (left right : Layout)
  deriving Repr

def Layout.roster : Layout → List Seat
  | .leaf s => [s]
  | .fork l r => l.roster ++ r.roster

def Layout.cost : Layout → Nat
  | .leaf s => s.2
  | .fork l r => max l.cost r.cost + 1

/-- Claim the first aligned block of width 2^ready starting at or after n. -/
def claim (n : Nat) (s : Seat) :=
  let w := 2^s.2
  ((n+w-1) / w + 1) * w

def pack (xs : List Seat) := xs.foldl claim 0

private theorem fits {n base limit : Nat} {s : Seat} (early : s.2 ≤ limit)
    (aligned : 2^limit ∣ base) (left : n ≤ base) :
    claim n s ≤ base + 2^limit := by
  have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 early) aligned
  obtain ⟨k,eq⟩ := div
  have w : 0 < 2^s.2 := Nat.pow_pos (by decide)
  have hi : (n+2^s.2-1) / 2^s.2 < k+1 := by
    apply (Nat.div_lt_iff_lt_mul w).mpr
    rw [Nat.succ_mul, Nat.mul_comm k]
    omega
  have le := Nat.mul_le_mul_right (2^s.2) (Nat.le_of_lt_succ hi)
  rw [Nat.mul_comm k, ← eq] at le
  unfold claim
  dsimp only
  rw [Nat.succ_mul]
  exact Nat.add_le_add le (Nat.pow_le_pow_right (by decide) early)

private theorem block (t : Layout) (limit base n : Nat) (early : t.cost ≤ limit)
    (aligned : 2^limit ∣ base) (left : n ≤ base) :
    t.roster.foldl claim n ≤ base + 2^limit := by
  induction t generalizing limit base n with
  | leaf s => exact fits early aligned left
  | fork a b ha hb =>
    cases limit with
    | zero => simp [Layout.cost] at early
    | succ h =>
      simp only [Layout.cost,Nat.succ_le_succ_iff,Nat.max_le] at early
      have half := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ h)) aligned
      have one := ha h base n early.1 half left
      have two := hb h (base + 2^h) _ early.2 (Nat.dvd_add half (Nat.dvd_refl _)) one
      rw [Layout.roster,List.foldl_append, Nat.pow_succ]
      omega

/-- This lower bound applies to every tree preserving the seat order. -/
theorem bound (t : Layout) : pack t.roster ≤ 2^t.cost := by
  simpa [pack] using block t t.cost 0 0 (Nat.le_refl _) (Nat.dvd_zero _) (Nat.le_refl _)

def certified (xs : List Seat) (t : Layout) : Bool :=
  t.roster == xs && (t.cost == 0 || 2^(t.cost-1) < pack xs)

theorem optimal {t xs} (ok : certified xs t) :
    t.roster = xs ∧ ∀ u : Layout, u.roster = xs → t.cost ≤ u.cost := by
  simp only [certified,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,fun u eq => ?_⟩
  by_cases lt : u.cost < t.cost
  · have b := bound u
    rw [eq] at b
    have hi : 2^u.cost ≤ 2^(t.cost-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · omega

theorem impossible {xs : List Seat} {limit : Nat} (small : 2^limit < pack xs)
    (u : Layout) (eq : u.roster = xs) : limit < u.cost := by
  have b := bound u
  rw [eq] at b
  exact Nat.lt_of_not_ge fun h =>
    Nat.not_lt_of_ge (Nat.le_trans b (Nat.pow_le_pow_right (by decide) h)) small

private abbrev Row := Seat × Nat

-- Each row records a seat and the end of its aligned block.
private def blocks (n : Nat) : List Seat → List Row
  | [] => []
  | s :: xs => (s,claim n s) :: blocks (claim n s) xs

private inductive Inside : Nat → Nat → List Row → Prop
  | nil {lo hi} : lo ≤ hi → Inside lo hi []
  | cons {lo hi s e xs} : lo + 2^s.2 ≤ e → 2^s.2 ∣ e → Inside e hi xs →
      Inside lo hi ((s,e)::xs)

private theorem packed (xs : List Seat) (lo hi : Nat) (ok : xs.foldl claim lo ≤ hi) :
    Inside lo hi (blocks lo xs) ∧ (blocks lo xs).map Prod.fst = xs := by
  induction xs generalizing lo with
  | nil => exact ⟨.nil ok,rfl⟩
  | cons s xs ih =>
    obtain ⟨tail,eq⟩ := ih (claim lo s) ok
    refine ⟨.cons ?_ (Nat.dvd_mul_left _ _) tail,by simp [blocks,eq]⟩
    let w := 2^s.2
    have pos : 0 < w := Nat.pow_pos (by decide)
    have lt := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((lo+w-1)/w))
    change lo+w-1 < ((lo+w-1)/w+1)*w at lt
    change lo + w ≤ ((lo+w-1)/w+1)*w
    omega

private theorem room {lo hi xs} (fit : Inside lo hi xs) :
    lo + xs.length ≤ hi ∧ ∀ r ∈ xs, lo + xs.length + 2^r.1.2 ≤ hi + 1 := by
  induction fit with
  | nil ok => simp [ok]
  | @cons lo hi s e xs width _ _ ih =>
    have pos : 0 < 2^s.2 := Nat.pow_pos (by decide)
    simp only [List.length_cons,List.mem_cons]
    refine ⟨by omega,fun r h => ?_⟩
    rcases h with eq | mem
    · subst r; dsimp; omega
    · have := ih.2 r mem; omega

private def before (mid : Nat) (r : Row) := decide (r.2 ≤ mid)

/-- An aligned seat cannot straddle an aligned boundary. -/
private theorem halves {lo mid hi xs} (fit : Inside lo hi xs)
    (left : lo ≤ mid) (right : mid ≤ hi) (aligned : ∀ r ∈ xs, 2^r.1.2 ∣ mid) :
    Inside lo mid (xs.takeWhile (before mid)) ∧ Inside mid hi (xs.dropWhile (before mid)) := by
  induction fit with
  | nil => exact ⟨.nil left,.nil right⟩
  | @cons lo hi s e xs width div tail ih =>
    simp only [List.takeWhile_cons,List.dropWhile_cons,before,decide_eq_true_eq]
    split
    · rename_i le
      obtain ⟨a,b⟩ := ih le right (fun r mem => aligned r (List.mem_cons_of_mem _ mem))
      exact ⟨.cons width div a,b⟩
    · rename_i lt
      have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.lt_of_not_ge lt))
        (Nat.dvd_sub div (aligned (s,e) (List.mem_cons_self ..)))
      exact ⟨.nil left,.cons (by omega) div tail⟩

-- Split at aligned midpoints and contract edges with no sibling.
private def build (base : Nat) : Nat → List Row → Option Layout
  | _, [] => none
  | _, [(s,_)] => some (.leaf s)
  | 0, _ => none
  | h+1, rows =>
    let mid := base + 2^h
    let l := rows.takeWhile (before mid)
    let r := rows.dropWhile (before mid)
    if l.isEmpty then build mid h r
    else if r.isEmpty then build base h l
    else return .fork (← build base h l) (← build mid h r)

private theorem realize (h base : Nat) (xs : List Row) (aligned : 2^h ∣ base)
    (fit : Inside base (base + 2^h) xs) (inc : xs ≠ []) :
    ∃ t, build base h xs = some t ∧ t.roster = xs.map Prod.fst ∧ t.cost ≤ h := by
  induction h generalizing base xs
  all_goals
    obtain ⟨first,second⟩ := room fit
    cases xs
    · contradiction
    rename_i r rs
    cases rs
    · have le := second r (List.mem_cons_self ..)
      simp only [List.length_cons,List.length_nil] at le
      refine ⟨.leaf r.1,rfl,rfl,?_⟩
      simp only [Layout.cost]
      apply Nat.le_of_not_gt
      intro lt
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
      omega
    simp only [List.length_cons] at first second
    try (simp only [Nat.pow_zero] at first; omega)
  rename_i h ih b ys
  let rows := r :: b :: ys
  let mid := base + 2^h
  have half := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ h)) aligned
  have center : 2^h ∣ mid := Nat.dvd_add half (Nat.dvd_refl _)
  have small : ∀ r ∈ rows, 2^r.1.2 ∣ mid := by
    intro r mem
    suffices r.1.2 ≤ h from Nat.dvd_trans (Nat.pow_dvd_pow 2 this) center
    apply Nat.le_of_not_gt
    intro lt
    have hi := second r mem
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) lt
    omega
  have endEq : base + 2^(h+1) = mid + 2^h := by dsimp [mid]; rw [Nat.pow_succ]; omega
  rw [endEq] at fit
  obtain ⟨lfit,rfit⟩ := halves fit (Nat.le_add_right base (2^h)) (Nat.le_add_right mid _) small
  let l := rows.takeWhile (before mid)
  let r := rows.dropWhile (before mid)
  have join : l ++ r = rows := List.takeWhile_append_dropWhile
  have eq := congrArg (List.map Prod.fst) join
  rw [List.map_append] at eq
  have left := ih base l half lfit
  have right := ih mid r center rfit
  simp only [build]
  change ∃ t, (if l.isEmpty then build mid h r else if r.isEmpty then build base h l
    else do return Layout.fork (← build base h l) (← build mid h r)) = some t ∧
    t.roster = rows.map Prod.fst ∧ t.cost ≤ h+1
  by_cases le : l = []
  · have re : r ≠ [] := fun e => inc (by rw [le,e] at join; exact join.symm)
    obtain ⟨t,w,order,cost⟩ := right re
    exact ⟨t,by simp [le,w],by simpa [le,order] using eq,by omega⟩
  obtain ⟨tl,wl,ol,cl⟩ := left le
  by_cases re : r = []
  · exact ⟨tl,by simp [le,re,wl],by simpa [re,ol] using eq,by omega⟩
  obtain ⟨tr,wr,or',cr⟩ := right re
  exact ⟨.fork tl tr,by simp [le,re,wl,wr],by rw [Layout.roster,ol,or',eq],
    Nat.succ_le_succ (Nat.max_le.mpr ⟨cl,cr⟩)⟩

/-- The least h for which the ordered claims fit into a block of width 2^h. -/
def height (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

private theorem height_le (p h : Nat) : height p ≤ h ↔ p ≤ 2^h := by
  unfold height
  split
  · have pos : 0 < 2^h := Nat.pow_pos (by decide)
    omega
  · rw [Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega

def choose (xs : List Seat) : Option Layout := do
  let t ← build 0 (height (pack xs)) (blocks 0 xs)
  if certified xs t then some t else none

theorem minimum {xs : List Seat} {t : Layout} (h : choose xs = some t) :
    t.roster = xs ∧ ∀ u : Layout, u.roster = xs → t.cost ≤ u.cost := by
  unfold choose at h
  cases b : build 0 (height (pack xs)) (blocks 0 xs) with
  | none => simp [b] at h
  | some v =>
    by_cases ok : certified xs v = true
    · simp [b,ok] at h
      exact h ▸ optimal ok
    · simp [b,ok] at h

/-- A nonempty roster always has a certified placement. -/
theorem complete {xs : List Seat} (seats : xs ≠ []) :
    ∃ t, choose xs = some t ∧ t.cost = height (pack xs) := by
  let h := height (pack xs)
  have fits := (height_le (pack xs) h).mp (Nat.le_refl _)
  obtain ⟨inside,eq⟩ := packed xs 0 (0+2^h) (by simpa [pack] using fits)
  have ne : blocks 0 xs ≠ [] := fun e => seats (by rw [e] at eq; exact eq.symm)
  obtain ⟨t,sel,order,fast⟩ := realize h 0 _ (Nat.dvd_zero _) inside ne
  rw [eq] at order
  have lower := (height_le (pack xs) t.cost).mpr (by rw [← order]; exact bound t)
  have good : certified xs t = true := by
    simp only [certified,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨order,?_⟩
    by_cases empty : t.cost = 0
    · exact .inl empty
    · right
      exact Nat.lt_of_not_ge fun le => by
        have := (height_le _ _).mpr le
        omega
  refine ⟨t,?_,Nat.le_antisymm fast lower⟩
  unfold choose
  unfold h at sel
  simp [sel,good]

/-- The packing test decides whether the actual planner will meet a deadline. -/
theorem feasible {xs : List Seat} (seats : xs ≠ []) (due : Nat) :
    (∃ t, choose xs = some t ∧ t.cost ≤ due) ↔ pack xs ≤ 2^due := by
  obtain ⟨t,sel,cost⟩ := complete seats
  simp [sel,cost,height_le]

/-- Each end of an edge needs one resident and two output reservations.
    The linked roles justify the sum in Tree.lean. -/
def required (framed : Bool) (players : Nat) : Native.Policy.Budget :=
  let residents := 4 * (players - 1)
  Native.Policy.budget framed residents (2 * residents)

-- Same total weight, different least deadline. The middle player needs
-- an aligned pair, so a sum-only admission test would be incorrect.
example : (choose [(0,0),(1,1),(2,0)]).map Layout.cost = some 3 := by decide
example : (choose [(0,0),(2,0),(1,1)]).map Layout.cost = some 2 := by decide

#print axioms bound
#print axioms optimal
#print axioms impossible
#print axioms minimum
#print axioms complete
#print axioms feasible
end Koto.Port.Tournament.Schedule
