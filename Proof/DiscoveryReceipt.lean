import Proof.DiscoveryNotice

/-! Handoff at one publication. A receipt compares two observations that are
    already ordered by delivery. It cannot reconstruct either observation. -/
namespace Koto.Discovery.Receipt
open Batch Rollout

variable {b : Batch} {p : Policy} {gs : List Gate} {es log own d a v : List Event}

/-- Count distinct outstanding notices in a duplicate-free routing table. -/
def rank (d heard : List Event) := (d.filter fun e => decide (e ∉ heard)).length

private theorem remaining (d : List Event) (sub : Includes v a) :
    (d.filter fun e => decide (e ∉ v)).Sublist (d.filter fun e => decide (e ∉ a)) := by
  induction d with
  | nil => exact .slnil
  | cons e d ih =>
    by_cases ha : e ∈ a
    · simpa [ha,sub e ha] using ih
    by_cases hv : e ∈ v
    · simpa [ha,hv] using ih.cons e
    simpa [ha,hv] using ih.cons_cons e

theorem decreases (d : List Event) (sub : Includes v a) : rank d v ≤ rank d a :=
  (remaining d sub).length_le

theorem rank_iff (sub : Includes v a) : rank d a = rank d v ↔ Notice.Agree d a v := by
  constructor
  · intro eq e he
    have same := (remaining d sub).eq_of_length eq.symm
    refine ⟨sub e, fun hv => Classical.byContradiction fun ha => ?_⟩
    have mem : e ∈ d.filter (fun x => decide (x ∉ a)) := List.mem_filter.mpr ⟨he,decide_eq_true ha⟩
    rw [← same] at mem
    exact (of_decide_eq_true (List.mem_filter.mp mem).2) hv
  intro agree
  unfold rank
  exact congrArg List.length (List.filter_congr fun e he => by simp [agree e he])

abbrev table (gs : List Gate) (es log own : List Event) :=
  Notice.watch (Notice.routes gs es log) own

theorem exact_iff (wf : WellFormed b es gs) (sub : Includes v a) :
    rank (table gs es log own) a = rank (table gs es log own) v ↔
      Notice.Same gs es log own a v :=
  (rank_iff sub).trans (Notice.same_iff wf).symm

/-- Any distinct routed withdrawals may be committed in any order.
    Their IDs are fresh and none needs a publication gate. -/
theorem withdrawals {xs : List Event} (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (unique : xs.Nodup)
    (inside : Includes (table gs es log own) xs) :
    PrefixOfBatch es (log ++ xs) ∧ Run gs log xs := by
  have facts : ∀ e ∈ xs, e ∈ es ∧ e.id ∉ log.map Event.id ∧ e.id ∈ b.withdrawals := by
    intro e he
    obtain ⟨_,_,_,g,hg,_,need⟩ := (Notice.mem_watch wf).mp (inside e he)
    obtain ⟨member,fresh⟩ := List.mem_filter.mp need
    have gate := wf.2 _ hg
    exact ⟨gate.1.2 _ member,of_decide_eq_true fresh,
      gate.2.2.1 _ (List.mem_map.mpr ⟨_,member,rfl⟩)⟩
  refine ⟨⟨?_,fun e he => (List.mem_append.mp he).elim (part.2 _) (fun h => (facts _ h).1)⟩,?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨part.1,List.pairwise_map.mpr (unique.imp_of_mem ?_),?_⟩
    · intro x y hx hy ne eq
      exact ne (sameEvent ok.1 _ _ (facts _ hx).1 (facts _ hy).1 eq)
    intro i hi j hj eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    exact (facts e he).2.1 (eq ▸ hi)
  intro pre e tail eq
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ wf.1
  exact ⟨g,hg,fun held => (sides ok (facts e (by simp [eq])).2.2
    ((wf.2 _ hg).2.2.2 _ held)).elim⟩

theorem feasible (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (n : Nat) :
    let xs := (table gs es log own).take n
    PrefixOfBatch es (log ++ xs) ∧ Run gs log xs :=
  withdrawals (own := own) ok wf part ((Notice.distinct ok).sublist (List.take_sublist n _))
    (fun _ h => List.take_subset _ _ h)

def reply (d a : List Event) : Fin (d.length + 1) :=
  ⟨rank d a, Nat.lt_succ_of_le (List.length_filter_le _ _)⟩

/-- A single reply independent of the owner's cut must distinguish n+1
    prefixes. The decoder can use the full visible log, including order. -/
theorem lower {α : Type} (ok : b.Checked p es) (wf : WellFormed b es gs)
    (part : PrefixOfBatch es log) (send : List Event → α) (check : α → List Event → Bool)
    (correct : ∀ a v, PrefixOfBatch es (log ++ v) → Run gs log v → Includes v a →
      (check (send a) v = true ↔ Notice.Same gs es log own a v)) :
    let need := table gs es log own
    Function.Injective fun i : Fin (need.length + 1) => send (need.take i.val) := by
  intro need
  have bound (i j : Fin (need.length + 1)) (eq : send (need.take i.val) = send (need.take j.val))
      (le : i.val ≤ j.val) : j.val ≤ i.val := by
    obtain ⟨legit,run⟩ := feasible (own := own) ok wf part j.val
    have sub : Includes (need.take j.val) (need.take i.val) := by
      intro e he
      have h := List.take_subset i.val (need.take j.val)
      rw [List.take_take, Nat.min_eq_left le] at h
      exact h he
    have yes := (correct _ _ legit run (fun _ x => x)).mpr (fun _ _ _ _ _ _ => Iff.rfl)
    rw [← eq] at yes
    have agree := (Notice.same_iff wf).mp ((correct _ _ legit run sub).mp yes)
    have uniq := (Notice.distinct (gs := gs) (log := log) (own := own) ok).sublist
      (List.take_sublist j.val _)
    have count := uniq.length_le_of_subset (l₂ := need.take i.val)
      fun e he => (agree e (List.take_subset _ _ he)).mpr he
    change (need.take j.val).length ≤ _ at count
    simp only [List.length_take] at count
    omega
  intro i j eq
  apply Fin.ext
  rcases Nat.le_total i.val j.val with le | le
  · exact Nat.le_antisymm le (bound i j eq le)
  exact Nat.le_antisymm (bound j i eq.symm le) le

/-- One owner serializes updates to one pending publication. The lists
    describe history, including all replies sent on the current binding.
    A host can compare each reply as it arrives without storing the list. -/
structure Seat where
  visible : List Event := []
  heard : List Event := []
  replica : List Event := []
  replies : List Nat := []
  epoch : Nat := 0
  moving : Bool := false
  closed : Bool := false

def Active (s : Seat) (id : Nat) := s.closed = false ∧ s.epoch = id

def Ready (d : List Event) (s : Seat) := rank d s.visible ∈ s.replies

inductive Step (d : List Event) : Seat → Seat → Prop where
  | issue {s : Seat} (e : Event) : Step d s {s with visible := s.visible ++ [e]}
  | hear {s : Seat} {e} (prior : e ∈ s.visible) :
      Step d s {s with heard := e :: s.heard}
  | prepare {s : Seat} (live : s.closed = false) (idle : s.moving = false) :
      Step d s {s with moving := true, replica := [], replies := []}
  | copy {s : Seat} {delta} (pending : s.moving = true) (sent : Includes s.heard delta) :
      Step d s {s with
        replica := delta ++ s.replica
        replies := rank d (delta ++ s.replica) :: s.replies}
  | accept {s : Seat} (pending : s.moving = true) (ack : Ready d s) :
      Step d s {s with
        heard := s.replica
        epoch := s.epoch + 1
        replica := []
        replies := []
        moving := false}
  | publish {s : Seat} {id} (current : Active s id) :
      Step d s {s with closed := true, moving := false}

inductive Path (d : List Event) (start : Seat) : Seat → Prop where
  | nil : Path d start start
  | next {s t} : Path d start s → Step d s t → Path d start t

structure Good (d : List Event) (s : Seat) : Prop where
  observed : Includes s.visible s.heard
  copied : Includes s.heard s.replica
  earlier : ∀ n ∈ s.replies, rank d s.replica ≤ n
  latest : s.replies ≠ [] → rank d s.replica ∈ s.replies
  live : s.moving = true → s.closed = false

variable {s t : Seat}

theorem Good.step (inv : Good d s) (next : Step d s t) : Good d t := by
  cases next with
  | issue e =>
    exact ⟨fun x hx => List.mem_append_left _ (inv.observed x hx),
      inv.copied,inv.earlier,inv.latest,inv.live⟩
  | hear prior =>
    exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq.symm ▸ prior) (inv.observed x),
      fun x hx => .tail _ (inv.copied x hx),inv.earlier,inv.latest,inv.live⟩
  | prepare live _ =>
    exact ⟨inv.observed,by simp [Includes],by simp,by simp,fun _ => live⟩
  | @copy delta _ sent =>
    have le := decreases d (v := delta ++ s.replica) (a := s.replica)
      (fun _ h => List.mem_append_right _ h)
    refine ⟨inv.observed,fun x hx => (List.mem_append.mp hx).elim (sent x) (inv.copied x),
      ?_,fun _ => .head _,inv.live⟩
    intro n h
    rcases List.mem_cons.mp h with rfl | old
    · exact Nat.le_refl _
    exact Nat.le_trans le (inv.earlier n old)
  | accept _ _ =>
    exact ⟨fun x hx => inv.observed x (inv.copied x hx),
      by simp [Includes],by simp,by simp,by simp⟩
  | publish _ => exact ⟨inv.observed,inv.copied,inv.earlier,inv.latest,by simp⟩

theorem invariant (path : Path d {} s) : Good d s := by
  induction path with
  | nil => constructor <;> simp [Includes]
  | next _ step ih => exact ih.step step

/-- Once a candidate has answered, one of the outstanding replies matches
    exactly when it can answer all future gate queries. -/
theorem ready_iff (wf : WellFormed b es gs) (path : Path (table gs es log own) {} s)
    (sent : s.replies ≠ []) :
    Ready (table gs es log own) s ↔ Notice.Same gs es log own s.replica s.visible := by
  have inv := invariant path
  have sub : Includes s.visible s.replica := fun x hx => inv.observed x (inv.copied x hx)
  rw [← exact_iff wf sub]
  refine ⟨fun ack => Nat.le_antisymm (inv.earlier _ ack) (decreases _ sub),fun eq => ?_⟩
  unfold Ready
  rw [← eq]
  exact inv.latest sent

/-- Even a delayed reply certifies the current cut if it still matches. -/
theorem install (wf : WellFormed b es gs) (path : Path (table gs es log own) {} s)
    (pending : s.moving = true) (ack : Ready (table gs es log own) s) :
    s.closed = false ∧ Notice.Same gs es log own s.replica s.visible := by
  exact ⟨(invariant path).live pending,(ready_iff wf path (List.ne_nil_of_mem ack)).mp ack⟩

theorem revoked {id} (path : Path d s t) (retired : id < s.epoch ∨ s.closed = true) :
    ¬ Active t id := by
  suffices h : id < t.epoch ∨ t.closed = true by
    exact fun ⟨live,eq⟩ => h.elim (by omega) (fun shut => by simp [live] at shut)
  induction path with
  | nil => exact retired
  | next _ step ih =>
    cases step <;> first | exact ih | exact Or.inr rfl | exact ih.imp_left Nat.lt_succ_of_lt

/-- Require a reachable active binding at each actual publication. -/
def Authorized (rs : List Notice.Route) (gs : List Gate) (log more : List Event) :=
  ∀ pre z tail, more = pre ++ z :: tail →
    ∃ s id, Path (Notice.watch rs [z]) {} s ∧ s.visible = pre ∧ Active s id ∧
      ∃ g ∈ gs, Notice.Permit g log z s.heard

theorem localize {rs more} (h : Authorized rs gs log more) : Notice.Local rs gs log more := by
  intro pre z tail eq
  obtain ⟨s,_,path,rfl,_,permit⟩ := h pre z tail eq
  exact ⟨s.heard,fun x _ => (invariant path).observed x,permit⟩

/-- An initial empty copy is still needed when no facts have arrived. -/
def pendingWork (d : List Event) (s : Seat) :=
  rank d s.replica + if s.replies.isEmpty then 1 else 0

def Waiting (d : List Event) (s : Seat) :=
  rank d s.visible < rank d s.heard

def Behind (d : List Event) (s : Seat) :=
  rank d s.heard < pendingWork d s

/-- Weak service of three distinct actions. Duplicates may stutter but
    do not discharge a continuously enabled useful delivery or copy. -/
def Service (f : Nat → Seat) (enabled : Seat → Prop) (action : Seat → Seat → Prop) :=
  ∀ i, (∀ j ≥ i, (f j).moving = true ∧ enabled (f j)) →
    ∃ j ≥ i, action (f j) (f (j+1))

structure Fair (d : List Event) (f : Nat → Seat) : Prop where
  delivery : Service f (Waiting d) (fun x y => rank d y.heard < rank d x.heard)
  forward : Service f (Behind d) (fun x y => pendingWork d y < pendingWork d x)
  accept : Service f (Ready d) (fun x y => x.epoch < y.epoch)

private theorem stable (f : Nat → Nat) (le : ∀ i, f (i+1) ≤ f i) :
    ∃ i, ∀ j ≥ i, f j = f i := by
  have descend (i j : Nat) (h : i ≤ j) : f j ≤ f i := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (le _) ih
  suffices h : ∀ n, ∀ i, f i = n → ∃ k, ∀ j ≥ k, f j = f k from h _ 0 rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i eq
    by_cases drop : ∃ j ≥ i, f j < f i
    · obtain ⟨j,_,lt⟩ := drop
      exact ih _ (eq ▸ lt) j rfl
    exact ⟨i,fun j le => Nat.le_antisymm (descend i j le)
      (Nat.le_of_not_gt fun lt => drop ⟨j,le,lt⟩)⟩

private theorem monotone (run : Step d s t ∨ s = t) (old : s.moving = true)
    (now : t.moving = true) :
    rank d t.visible ≤ rank d s.visible ∧ rank d t.heard ≤ rank d s.heard ∧
    pendingWork d t ≤ pendingWork d s ∧ s.epoch = t.epoch := by
  rcases run with step | rfl
  · cases step with
    | issue e =>
      exact ⟨decreases _ (fun _ h => List.mem_append_left _ h),Nat.le_refl _,Nat.le_refl _,rfl⟩
    | hear _ =>
      exact ⟨Nat.le_refl _,decreases _ (fun _ h => .tail _ h),Nat.le_refl _,rfl⟩
    | prepare _ idle => simp [old] at idle
    | @copy delta _ _ =>
      have le := decreases d (v := delta ++ s.replica) (a := s.replica)
        (fun _ h => List.mem_append_right _ h)
      simp only [pendingWork, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.add_le_add le (Nat.zero_le _),trivial⟩
    | accept _ _ | publish _ => contradiction
  exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl⟩

/-- A move ends in installation or publication. No bound on duplicate
    traffic, stuttering, or unrelated changes to the roster is needed. -/
theorem settles {f : Nat → Seat} (start : Path d {} (f 0))
    (run : ∀ i, Step d (f i) (f (i+1)) ∨ f i = f (i+1)) (fair : Fair d f) :
    ∃ i, (f i).moving = false := by
  apply Classical.byContradiction
  intro no
  have moving (i : Nat) : (f i).moving = true :=
    by cases eq : (f i).moving <;> first | rfl | exact (no ⟨i,eq⟩).elim
  have inv (i : Nat) : Good d (f i) := by
    induction i with
    | zero => exact invariant start
    | succ i ih => exact (run i).elim ih.step (fun eq => eq ▸ ih)
  have dec (i) := monotone (run i) (moving _) (moving _)
  obtain ⟨v,hv⟩ := stable (fun i => rank d (f i).visible) (fun i => (dec i).1)
  obtain ⟨h,hh⟩ := stable (fun i => rank d (f i).heard) (fun i => (dec i).2.1)
  obtain ⟨c,hc⟩ := stable (fun i => pendingWork d (f i)) (fun i => (dec i).2.2.1)
  let k := max v (max h c)
  have heard : rank d (f h).heard ≤ rank d (f v).visible := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨j,hj,less⟩ := fair.delivery k fun j hj => by
      refine ⟨moving j,?_⟩
      unfold Waiting
      rwa [hv j (by omega),hh j (by omega)]
    rw [hh j (by omega),hh (j+1) (by omega)] at less
    exact Nat.lt_irrefl _ less
  have copied : pendingWork d (f c) ≤ rank d (f h).heard := by
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨j,hj,less⟩ := fair.forward k fun j hj => by
      refine ⟨moving j,?_⟩
      unfold Behind
      rwa [hh j (by omega),hc j (by omega)]
    rw [hc j (by omega),hc (j+1) (by omega)] at less
    exact Nat.lt_irrefl _ less
  obtain ⟨j,_,rise⟩ := fair.accept k fun j hj => by
    refine ⟨moving j,?_⟩
    have bound := Nat.le_trans copied heard
    rw [← hc j (by omega),← hv j (by omega)] at bound
    have lo := Nat.le_trans (decreases d (inv j).observed) (decreases d (inv j).copied)
    unfold pendingWork at bound
    have yes : (f j).replies ≠ [] := by
      intro empty
      simp [empty] at bound
      omega
    unfold Ready
    rw [show rank d (f j).visible = rank d (f j).replica by omega]
    exact (inv j).latest yes
  exact (Nat.ne_of_lt rise) (dec j).2.2.2

end Koto.Discovery.Receipt
