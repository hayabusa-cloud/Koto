import Proof.PortLabels

/-! A worker remembers the current label. The owner knows the new batch
    and an upper bound on earlier permissions, but not which ones the
    worker already has. One message must work for all possible priors. -/
namespace Koto.Port.Cut.Handoff.Update

variable {X R : Type} (s : CutData X) {xs : List X} (all : ∀ x, x ∈ xs)
  (l : Lifetime.Loans) (b : Cursor) (upper batch : List Lifetime.Key)

def Works (extra : X → R) :=
  ∀ prior, prior ⊆ upper →
    Robust s (fun x => (label s all l b prior x,extra x)) l b (prior ++ batch)

def outside (upper batch : List Lifetime.Key) := upper.filter (· ∉ batch)

section Permissions
variable (seen : List Lifetime.Key → Prop)

def Monotone := ∀ {d e}, d ⊆ e → seen d → seen e

def Intersection := ∀ d e, seen d → seen e → seen (d.filter (· ∈ e))

/-- If a batch exposes a new distinction anywhere, it still exposes it
    when delivered after every other eligible key. -/
def Last := ∀ u batch d, d ⊆ u → ¬ seen d → seen (d ++ batch) →
  ¬ seen (outside u batch) ∧ seen (u ++ batch)

/-- This reduction is exact for monotone observations precisely when two
    ways of exposing the same pair also expose it on their common keys. -/
theorem last_test (mono : Monotone seen) : Last seen ↔ Intersection seen := by
  constructor
  · intro last d e hd he
    let both := d.filter (· ∈ e)
    let batch := outside d e
    have right : d ⊆ both ++ batch := by
      simp only [List.subset_def,both,batch,outside,List.mem_append,List.mem_filter,
        decide_eq_true_eq]
      grind
    have left : e ⊆ outside (d ++ e) batch := by
      simp only [List.subset_def,batch,outside,List.mem_append,List.mem_filter,decide_eq_true_eq]
      grind
    have sub : both ⊆ d ++ e := fun _ mem =>
      List.mem_append_left _ (List.mem_filter.mp mem).1
    apply Classical.byContradiction
    intro hidden
    exact (last _ _ _ sub hidden (mono right hd)).1 (mono left he)
  · intro common u batch d sub hidden exposed
    refine ⟨fun h => hidden (mono ?_ (common _ _ h exposed)),mono ?_ exposed⟩
    · simp only [List.subset_def,outside,List.mem_filter,List.mem_append,decide_eq_true_eq]
      grind
    · intro q mem
      exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (fun h => sub h))

end Permissions

theorem protocol_last (x y : X) :
    Last (fun d => label s all l b d x ≠ label s all l b d y) := by
  apply (last_test _ ?_).mpr
  · intro d e hd he
    obtain ⟨k,hk,left⟩ := (distinguished s all ..).mp hd
    obtain ⟨j,hj,right⟩ := (distinguished s all ..).mp he
    have : j = k := Option.some.inj (hj.symm.trans hk)
    subst j
    exact (distinguished s all ..).mpr
      ⟨k,hk,fun q h => List.mem_filter.mpr ⟨left h,decide_eq_true (right h)⟩⟩
  · intro d e sub hd
    obtain ⟨k,hk,left⟩ := (distinguished s all ..).mp hd
    exact (distinguished s all ..).mpr ⟨k,hk,fun _ h => sub (left h)⟩

/-- Every new distinction needs a key from this batch. Test just the prior
    that permits every other key. This prior is itself a possible receiver. -/
theorem last_iff (extra : X → R) :
    Works s all l b upper batch extra ↔
    ∀ x y, label s all l b (outside upper batch) x = label s all l b (outside upper batch) y →
      extra x = extra y →
      label s all l b (upper ++ batch) x = label s all l b (upper ++ batch) y := by
  constructor
  · intro good x y same eq
    have h := good (outside upper batch) (fun _ mem => (List.mem_filter.mp mem).1)
    have prior := (least s all l b _ _).mp h x y (Prod.ext same eq)
    apply Classical.byContradiction
    intro conflict
    obtain ⟨k,hk,sub⟩ := (distinguished ..).mp conflict
    refine (distinguished ..).mpr ?_ prior
    refine ⟨k,hk,?_⟩
    intro q mem
    have hq := List.mem_append.mp (sub mem)
    simp only [outside,List.mem_append,List.mem_filter,decide_eq_true_eq]
    grind
  · intro good prior bound
    apply (least s all l b _ _).mpr
    intro x y eq
    apply Classical.byContradiction
    intro conflict
    have last := protocol_last s all l b x y upper batch prior bound
      (fun ne => ne (congrArg Prod.fst eq)) conflict
    exact last.2 (good x y (Classical.byContradiction last.1) (congrArg Prod.snd eq))

section Refinement
variable {A B : Type} [DecidableEq A] [DecidableEq B] (old : X → A) (new : X → B)

def options (xs : List X) (a : A) :=
  ((xs.filter fun x => decide (old x = a)).map new).eraseDups

private theorem member (a : A) (v : B) :
    v ∈ options old new xs a ↔ ∃ x ∈ xs, old x = a ∧ new x = v := by
  simp [options,and_assoc]

def width (xs : List X) :=
  xs.foldr (fun x n => max (options old new xs (old x)).length n) 0

private theorem width_le (n : Nat) :
    width old new xs ≤ n ↔ ∀ x ∈ xs, (options old new xs (old x)).length ≤ n := by
  have aux (ys : List X) :
      ys.foldr (fun x k => max (options old new xs (old x)).length k) 0 ≤ n ↔
      ∀ x ∈ ys, (options old new xs (old x)).length ≤ n := by
    induction ys with
    | nil => simp
    | cons a as ih => simp [Nat.max_le,ih]
  exact aux xs

include all in
private theorem listed (x : X) : new x ∈ options old new xs (old x) :=
  (member ..).mpr ⟨x,all x,rfl,rfl⟩

/-- Reuse symbol numbers in different old classes. -/
def number (x : X) : Fin (width old new xs) :=
  ⟨_,Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (listed all old new x))
    ((width_le old new _).mp (Nat.le_refl _) x (all x))⟩

/-- Reuse the two computed label columns when numbering each group. -/
def codes (before : List A) (after : List B) :=
  let pairs := before.zip after
  pairs.map fun p => (options Prod.fst Prod.snd pairs p.1).idxOf p.2

theorem codes_eq :
    codes (xs.map old) (xs.map new) = xs.map (fun x => (number all old new x).val) := by
  have zipped (ys : List X) : (ys.map old).zip (ys.map new) = ys.map fun x => (old x,new x) := by
    induction ys with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,List.zip_cons_cons,ih]
  simp only [codes,zipped,options,number,List.filter_map,List.map_map,Function.comp_def]

theorem select (x : X) :
    (options old new xs (old x))[(number all old new x).val]? = some (new x) := by
  simp only [number]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (listed all old new x))]
  exact congrArg some (List.getElem_idxOf _)

theorem separates (x y : X) (h : old x = old y)
    (eq : number all old new x = number all old new y) : new x = new y := by
  have hx := select all old new x
  rw [h,eq,select all old new y] at hx
  exact Option.some.inj hx.symm

theorem lower {n : Nat} (f : X → Fin n)
    (ok : ∀ x y, old x = old y → f x = f y → new x = new y) : width old new xs ≤ n := by
  apply (width_le old new n).mpr
  intro x hx
  let read := fun i => ((xs.find? fun y => decide (old y = old x ∧ f y = i)).map new).getD (new x)
  have covered : options old new xs (old x) ⊆ (List.finRange n).map read := by
    intro a mem
    obtain ⟨y,hy,h,rfl⟩ := (member ..).mp mem
    refine List.mem_map.mpr ⟨f y,List.mem_finRange _,?_⟩
    unfold read
    cases found : xs.find? fun z => decide (old z = old x ∧ f z = f y) with
    | none => exact False.elim ((List.find?_eq_none.mp found y hy) (by simp [h]))
    | some z =>
      have yes := List.find?_some found
      have step : old z = old x ∧ f z = f y := of_decide_eq_true yes
      exact ok z y (step.1.trans h.symm) step.2
  unfold options at covered
  simpa [options] using (distinct ((xs.filter fun y => decide (old y = old x)).map new)).length_le_of_subset covered

end Refinement

private def index (done : List Lifetime.Key) (x : X) := (label s all l b done x).val

def cost := width (index s all l b (outside upper batch)) (index s all l b (upper ++ batch)) xs

def send : X → Fin (cost s all l b upper batch) :=
  number all (index s all l b (outside upper batch)) (index s all l b (upper ++ batch))

theorem send_eq (x y : X)
    (before : label s all l b (outside upper batch) x = label s all l b (outside upper batch) y)
    (after : label s all l b (upper ++ batch) x = label s all l b (upper ++ batch) y) :
    send s all l b upper batch x = send s all l b upper batch y := by
  apply Fin.ext
  simp only [send,number,index,before,after]

def messages (matrix : List (List (Option Nat))) (ops : List Op) :=
  codes (classify matrix ops l b (outside upper batch)) (classify matrix ops l b (upper ++ batch))

theorem messages_eq :
    messages l b upper batch (depths s xs) s.base.rest =
      xs.map (fun x => (send s all l b upper batch x).val) := by
  rw [messages,classify_eq s all,classify_eq s all]
  exact codes_eq all _ _

theorem minimum :
    Works s all l b upper batch (send s all l b upper batch) ∧
    ∀ n (f : X → Fin n), Works s all l b upper batch f → cost s all l b upper batch ≤ n := by
  constructor
  · apply (last_iff ..).mpr
    intro x y same eq
    exact Fin.ext (separates all (index s all l b (outside upper batch))
      (index s all l b (upper ++ batch)) x y (congrArg Fin.val same) eq)
  · intro n f ok
    apply lower _ _ f
    intro x y same eq
    exact congrArg Fin.val ((last_iff ..).mp ok x y (Fin.ext same) eq)

/-- Only the receiver knows which label it holds. Look up the next label
    by the old one and the additional symbol. Reject impossible pairs. -/
def receive (prior : List Lifetime.Key) (previous symbol : Nat) : Option Nat :=
  let before := label s all l b prior
  let extra := send s all l b upper batch
  let after := label s all l b (prior ++ batch)
  (xs.find? fun x => decide ((before x).val = previous ∧ (extra x).val = symbol)).map
    fun x => (after x).val

theorem receive_exact (prior : List Lifetime.Key) (bound : prior ⊆ upper) (x : X) :
    receive s all l b upper batch prior (label s all l b prior x).val
      (send s all l b upper batch x).val = some (label s all l b (prior ++ batch) x).val := by
  let old := label s all l b prior
  let extra := send s all l b upper batch
  let test := fun y => decide ((old y).val = (old x).val ∧ (extra y).val = (extra x).val)
  change (xs.find? test).map _ = _
  cases h : xs.find? test with
  | none => exact False.elim ((List.find?_eq_none.mp h x (all x)) (by simp [test]))
  | some y =>
    have seen := List.find?_some h
    have same : (old y).val = (old x).val ∧ (extra y).val = (extra x).val :=
      of_decide_eq_true seen
    have ok := (minimum s all l b upper batch).1 prior bound
    have next := (least s all l b _ _).mp ok y x
      (Prod.ext (Fin.ext same.1) (Fin.ext same.2))
    exact congrArg some (congrArg Fin.val next)

/-- Each row maps a previous label and symbol to a new label. At the
    receiver neither the turn nor the sender's table is needed. -/
def decoder (matrix : List (List (Option Nat))) (ops : List Op) (prior : List Lifetime.Key) :=
  let before := classify matrix ops l b prior
  let after := classify matrix ops l b (prior ++ batch)
  let symbols := messages l b upper batch matrix ops
  ((before.zip symbols).zip after).eraseDups

/-- Every answer is present and no row accepts an impossible pair. -/
theorem decoder_iff (prior : List Lifetime.Key) (bound : prior ⊆ upper)
    (previous symbol next : Nat) :
    ((previous,symbol),next) ∈ decoder l b upper batch (depths s xs) s.base.rest prior ↔
      receive s all l b upper batch prior previous symbol = some next := by
  have columns (ys : List X) (f g h : X → Nat) :
      ((ys.map f).zip (ys.map g)).zip (ys.map h) = ys.map fun x => ((f x,g x),h x) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.zip_cons_cons,ih]
  simp only [decoder,classify_eq s all,messages_eq s all,List.mem_eraseDups,columns,List.mem_map]
  constructor
  · rintro ⟨x,_,eq⟩
    simp only [Prod.mk.injEq] at eq
    rw [← eq.1.1,← eq.1.2,← eq.2]
    exact receive_exact s all l b upper batch prior bound x
  · intro ok
    unfold receive at ok
    obtain ⟨x,found,value⟩ := Option.map_eq_some_iff.mp ok
    have seen := List.find?_some found
    refine ⟨x,all x,?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨of_decide_eq_true seen,value⟩

abbrev Packet := List Lifetime.Key × Nat

def applyPackets : List Lifetime.Key → Nat → List Packet → Option Nat
  | _,v,[] => some v
  | prior,v,(keys,u)::ps => do
    let next ← receive s all l b upper keys prior v u
    applyPackets (prior ++ keys) next ps

/-- Intermediate symbols can be discarded. Any grouping and order of
    batches, including overlapping deliveries, produces the final label. -/
theorem replay (x : X) (prior : List Lifetime.Key) (bs : List (List Lifetime.Key))
    (bound : prior ++ bs.flatten ⊆ upper) :
    applyPackets s all l b upper prior (label s all l b prior x).val
      (bs.map fun keys => (keys,(send s all l b upper keys x).val)) =
      some (label s all l b (prior ++ bs.flatten) x).val := by
  induction bs generalizing prior with
  | nil =>
    rw [List.flatten_nil,List.append_nil]
    rfl
  | cons keys bs ih =>
    have start : prior ⊆ upper := fun _ h => bound (List.mem_append_left _ h)
    rw [List.flatten_cons,← List.append_assoc] at bound ⊢
    simp only [List.map_cons,applyPackets,receive_exact _ _ _ _ _ _ prior start]
    exact ih _ bound

end Koto.Port.Cut.Handoff.Update
