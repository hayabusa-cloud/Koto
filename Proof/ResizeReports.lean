import Proof.ResizeCheck
import Proof.CausalCut

/-! Exactly when asynchronous lower reports permit changing the FIFO capacities. -/
namespace Koto.Link.Buffered.Resize.Reports

open Koto.Lifetime.Causal (Below)
open Concurrent.Observer (Deferred)

/-- The report at entry and the local turns committed since then. -/
def positions (base : Fin n → Nat) (w : List Turn) (i : Fin n) :=
  base i + (localWord i w).length

private theorem grows (base : Fin n → Nat) (w tail) :
    Below (positions base w) (positions base (w ++ tail)) := by
  intro i
  simp [positions,localWord,List.filterMap_append]

/-- Distinct interleavings reaching the same room have the same local words,
    provided the old room has a finite path to a stopped state. -/
theorem same_positions {cap} {s u f : Room n} (first : Run cap s w u) (second : Run cap s z u)
    (ref : Run cap s h f) (stop : Stopped cap f) (base : Fin n → Nat) :
    positions base w = positions base z := by
  obtain ⟨tail,finish,_,_⟩ := complete_prefix first ref stop
  have eq := (maximal_result (first.append finish) stop (second.append finish) stop).2
  funext i
  have atRole := eq i
  simp only [localWord, List.filterMap_append] at atRole
  exact congrArg (fun ws : List Port => base i + ws.length) (List.append_cancel_right atRole)

/-- An incoming queue has too many values, or the change would enable a
    send that currently waits at the old width. -/
def AtRisk (old next : Capacity) (s : Room n) (b : Fin n) : Prop :=
  ∃ a : Fin n, next (a,b) < (s.queues (a,b)).length ∨
    old (a,b) < next (a,b) ∧ Waiting old s (a,b)

def atRisk (old next : Capacity) (s : Room n) (b : Fin n) : Bool :=
  (List.finRange n).any fun a =>
    decide (next (a,b) < (s.queues (a,b)).length) ||
      (decide (old (a,b) < next (a,b)) && waitingAt old s a b)

theorem atRisk_iff {old next} {s : Room n} {b : Fin n} :
    atRisk old next s b = true ↔ AtRisk old next s b := by
  simp [atRisk,AtRisk,waitingAt_iff]

/-- A lower report leaves open every reachable cut at or beyond the reported
    local commitments. Changing widths must preserve the behavior from each. -/
def Authorized (old next : Capacity) (s : Room n) (base lower : Fin n → Nat) : Prop :=
  ∀ w u, Run old s w u → Below lower (positions base w) →
    Fits next u.queues ∧ SameBehavior old next u u

private theorem authorized_iff {old next} {initial : Network n} {s : Room n}
    (anchor : Run old ⟨initial,empty⟩ startWord s) (base lower : Fin n → Nat) :
    Authorized old next s base lower ↔
    ∀ w u, Run old s w u → Below lower (positions base w) → ∀ b, ¬AtRisk old next u b := by
  have fit := run_fits anchor (fun _ => Nat.zero_le _)
  constructor
  · intro permit w u run seen b
    have bounds := (capacity_iff u (run_fits run fit)).mp (permit w u run seen)
    rintro ⟨a,small | ⟨big,full,v,t,extra⟩⟩
    · exact (Nat.not_lt_of_ge ((bounds (a,b)).1 u ⟨[],.nil⟩)) small
    · exact (Nat.not_lt_of_ge ((bounds (a,b)).2 ⟨u,v,t,⟨[],.nil⟩,full,extra⟩)) big
  · intro clear w u run seen
    apply (capacity_iff u (run_fits run fit)).mpr
    rintro ⟨a,b⟩
    have later {z v} (more : Run old u z v) :=
      clear (w ++ z) v (run.append more) (fun i => Nat.le_trans (seen i) (grows base w z i))
    constructor
    · rintro v ⟨z,more⟩
      by_cases legal : LegalRoute n (a,b)
      · let i : Fin n := ⟨a,legal.1⟩
        let j : Fin n := ⟨b,legal.2.1⟩
        exact Nat.le_of_not_gt (fun small => later more j ⟨i, Or.inl small⟩)
      · rw [unusable_queue legal ((anchor.append run).append more)]
        exact Nat.zero_le _
    · rintro ⟨v,p,t,⟨z,more⟩,full,extra⟩
      have legal : LegalRoute n (a,b) := by simpa [LegalRoute,Turn.legal,and_assoc] using extra.legal
      let i : Fin n := ⟨a,legal.1⟩
      let j : Fin n := ⟨b,legal.2.1⟩
      exact Nat.le_of_not_gt (fun big => later more j ⟨i, Or.inr ⟨big,full,p,t,extra⟩⟩)

private theorem risk_on_schedule {old next} {s u f : Room n} (b : Fin n)
    (run : Run old s w u) (bad : AtRisk old next u b)
    (late : Deferred (@Step old n) (Turn.view b) s h f) (fit : Fits old s.queues)
    (base : Fin n → Nat) :
    ∃ z v, z.IsPrefix h ∧ Run old s z v ∧
      Below (positions base w) (positions base z) ∧ AtRisk old next v b := by
  obtain ⟨z,v,tail,pre,replay,more,zero⟩ := Concurrent.Observer.covers (commutes old n) b.val late run
  refine ⟨z,v,pre,replay,?_,?_⟩
  · rw [← same_positions (run.append more) replay late.path late.stopped base]
    exact grows base w tail
  · obtain ⟨a,small | ⟨big,waiting⟩⟩ := bad
    · exact ⟨a,Or.inl (Nat.lt_of_lt_of_le small (depth_le_of_unobserved (a,b) more zero))⟩
    · exact ⟨a,Or.inr ⟨big,waiting_of_unobserved (a,b) more zero (run_fits run fit) waiting⟩⟩

/-- States and their indices in the ordinary certificate replay. -/
private theorem visit_at {cap} {s f v : Room n} (run : Run cap s w f) (k : Nat) :
    (visits cap s w)[k]? = some v ↔ k ≤ w.length ∧ Run cap s (w.take k) v := by
  induction run generalizing k v with
  | nil =>
    cases k with
    | zero =>
      simp [visits]
      constructor
      · rintro rfl; exact .nil
      · intro h; cases h; rfl
    | succ k => simp [visits]
  | cons st rest ih =>
    cases k with
    | zero =>
      simp [visits]
      constructor
      · rintro rfl; exact .nil
      · intro h; cases h; rfl
    | succ k =>
      simp only [visits,advance_iff.mpr st,Option.map_some,Option.getD_some,
        List.getElem?_cons_succ,List.length_cons,Nat.succ_le_succ_iff,List.take_succ_cons,ih]
      constructor
      · rintro ⟨le,more⟩; exact ⟨le,.cons st more⟩
      · rintro ⟨le,path⟩; cases path with
        | cons first more => cases st.unique first; exact ⟨le,more⟩

private def matchingIndices (cap : Capacity) (s : Room n) (h : List Turn) (test : Room n → Bool) : List Nat :=
  (visits cap s h).zipIdx.filterMap fun (v,k) => if test v then some k else none

private theorem matchingIndices_iff {cap} {s f : Room n} (run : Run cap s h f) (test : Room n → Bool) (k : Nat) :
    k ∈ matchingIndices cap s h test ↔ k ≤ h.length ∧ ∃ v, Run cap s (h.take k) v ∧ test v = true := by
  constructor
  · intro mem
    obtain ⟨⟨v,j⟩,member,flag⟩ := List.mem_filterMap.mp mem
    dsimp at flag
    split at flag
    next hit =>
      have eq : j = k := Option.some.inj flag
      subst k
      obtain ⟨le,prior⟩ := (visit_at run j).mp (List.mk_mem_zipIdx_iff_getElem?.mp member)
      exact ⟨le,v,prior,hit⟩
    next => contradiction
  · rintro ⟨le,v,prior,hit⟩
    exact List.mem_filterMap.mpr ⟨(v,k),List.mk_mem_zipIdx_iff_getElem?.mpr ((visit_at run k).mpr ⟨le,prior⟩),
      by simp [hit]⟩

/-- Committed counts at the last matching state, including the starting and stopped states. -/
def lastWhere (cap : Capacity) (base : Fin n → Nat) (s : Room n) (h : List Turn)
    (test : Room n → Bool) : Option (Fin n → Nat) :=
  (matchingIndices cap s h test).max?.map (fun k => positions base (h.take k))

/-- A replayed prefix compatible with the lower counts in this report. -/
def Compatible (cap : Capacity) (base lower : Fin n → Nat) (s : Room n) (h : List Turn) (v : Room n) : Prop :=
  ∃ z, z.IsPrefix h ∧ Run cap s z v ∧ Below lower (positions base z)

theorem lastWhere_iff {cap} {s f : Room n} (run : Run cap s h f) (base lower : Fin n → Nat)
    (test : Room n → Bool) :
    (∃ row, lastWhere cap base s h test = some row ∧ Below lower row) ↔
      ∃ v, Compatible cap base lower s h v ∧ test v = true := by
  constructor
  · rintro ⟨row,found,above⟩
    obtain ⟨k,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨_,v,prior,good⟩ := (matchingIndices_iff run test k).mp (List.max?_mem hit)
    exact ⟨v,⟨_,List.take_prefix ..,prior,above⟩,good⟩
  · rintro ⟨v,⟨z,pre,prior,above⟩,good⟩
    have takeEq : h.take z.length = z := by obtain ⟨tail,rfl⟩ := pre; simp
    have member := (matchingIndices_iff run test z.length).mpr ⟨pre.length_le,v,(by simpa only [takeEq] using prior),good⟩
    have top := List.max?_eq_some_max (List.ne_nil_of_mem member)
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨_,top,rfl⟩,?_⟩
    have sub := List.take_prefix_take_left (l := h) (List.le_max_of_mem member)
    rw [takeEq] at sub
    exact fun i => Nat.le_trans (above i) (Nat.add_le_add_left (sub.filterMap (Turn.view i)).length_le _)

/-- One last counterexample per receiver, computed from its original schedule. -/
def lastRisk (old next : Capacity) (base : Fin n → Nat) (b : Fin n) (s : Room n) (h : List Turn) :=
  lastWhere old base s h (fun v => atRisk old next v b)

/-- Only compatible prefixes on each receiver's deferred schedule need to be tested. -/
theorem on_schedules {old next} {initial : Network n} {s : Room n}
    (anchor : Run old ⟨initial,empty⟩ startWord s) (base lower : Fin n → Nat) (history : Fin n → List Turn)
    (late : ∀ b : Fin n, ∃ f, Deferred (@Step old n) (Turn.view b) s (history b) f) :
    Authorized old next s base lower ↔
      ∀ b v, Compatible old base lower s (history b) v → ¬AtRisk old next v b := by
  rw [authorized_iff anchor]
  constructor
  · rintro all b v ⟨z,_,run,seen⟩
    exact all z v run seen b
  · intro checked w u run seen b bad
    obtain ⟨_,replay⟩ := late b
    obtain ⟨z,v,pre,prior,above,breach⟩ := risk_on_schedule b run bad replay (run_fits anchor (fun _ => Nat.zero_le _)) base
    exact checked b v ⟨z,pre,prior,fun i => Nat.le_trans (seen i) (above i)⟩ breach

/-- For every lower report, rule out the last bad cut of every receiver.
    Failure leaves an actual reachable counterexample compatible with the report. -/
theorem authorization_iff {old next} {initial : Network n} {s : Room n}
    (anchor : Run old ⟨initial,empty⟩ startWord s) (base lower : Fin n → Nat)
    (history : Fin n → List Turn)
    (late : ∀ b : Fin n, ∃ f, Deferred (@Step old n) (Turn.view b) s (history b) f) :
    Authorized old next s base lower ↔
      ∀ b row, lastRisk old next base b s (history b) = some row → ¬ Below lower row := by
  rw [on_schedules anchor base lower history late]
  constructor
  · intro clear b row found above
    obtain ⟨_,replay⟩ := late b
    obtain ⟨v,seen,bad⟩ := (lastWhere_iff replay.path base lower (fun v => atRisk old next v b)).mp ⟨row,found,above⟩
    exact clear b v seen (atRisk_iff.mp bad)
  · intro excludes b v seen bad
    obtain ⟨_,replay⟩ := late b
    obtain ⟨row,found,above⟩ := (lastWhere_iff replay.path base lower (fun v => atRisk old next v b)).mpr
      ⟨v,seen,atRisk_iff.mpr bad⟩
    exact excludes b row found above

end Koto.Link.Buffered.Resize.Reports
