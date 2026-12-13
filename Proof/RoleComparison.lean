import Proof.RoleFormula

/-! Extract positive progress tests from the two open residuals. A receive
alternative is harmless if the inbox excludes it or its continuation agrees. -/
namespace Koto.Link.Buffered.RoleFormula
open Koto.Lifetime.Causal (Below)
open RoleGuard (Point pos)
open QueuedReplacement
variable {n : Nat}

/-- Search down one chain for the first commitment that rules out a port. -/
private def first (i : Fin n) (hit : Nat → Bool) : Nat → Test n
  | 0 => .const (hit 0)
  | k+1 => if hit k then first i hit k else if hit (k+1) then .ge i (k+1) else .const false

private theorem first_ok (i : Fin n) (hit : Nat → Bool)
    (mono : ∀ a b, a ≤ b → hit a = true → hit b = true) (x : Point n) (h : Nat) :
    eval x (first i hit h) = hit (min (x i) h) := by
  induction h with
  | zero => simp [first,eval]
  | succ k ih =>
    by_cases short : x i ≤ k
    · have no := Nat.not_le_of_lt (Nat.lt_succ_of_le short)
      have le := Nat.le.step short
      by_cases h : hit k = true
      · simp [first,h,ih,Nat.min_eq_left short,Nat.min_eq_left le]
      · have early : hit (x i) = false :=
          Bool.eq_false_iff.mpr (fun a => h (mono _ _ short a))
        simp [first,h,Nat.min_eq_left le,early]
        split <;> simp [eval,no]
    · have bound : k+1 ≤ x i := Nat.lt_of_not_ge short
      by_cases h : hit k = true
      · simp [first,h,ih,Nat.min_eq_right (Nat.le_of_lt bound),Nat.min_eq_right bound,
          mono k (k+1) (Nat.le_succ _) h]
      · simp [first,h,Nat.min_eq_right bound]
        split <;> simp_all [eval]

private def blocked (hi : Point n) (k : Point n → Inbox) : Port → Test n
  | .recv j v =>
    if small : j < n then
      let i : Fin n := ⟨j,small⟩
      first i (fun t => !permits (k (fun _ => t)) (.recv j v)) (hi i)
    else .const false
  | _ => .const false

/-- Even after hypothetical receives, each head depends only on the
corresponding sender. Advancing its count can only extend the known tail. -/
private structure Local (k : Point n → Inbox) : Prop where
  same : ∀ (x y : Point n) (i : Fin n), x i = y i → k x i = k y i
  absent : ∀ x j, ¬ j < n → k x j = []
  more : ∀ (x y : Point n), Below x y → ∀ j, (k x j).IsPrefix (k y j)

private theorem local_after {k : Point n → Inbox} (ok : Local k) (p : Port) :
    Local (fun x => remaining (k x) p) := by
  cases p with
  | localAction | send => exact ok
  | recv i _ =>
    constructor
    · intro x y j eq
      simp [remaining,ok.same x y j eq]
    · intro x j large
      simp [remaining,ok.absent x j large]
    · intro x y le j
      by_cases same : j = i
      · subst j
        obtain ⟨extra,eq⟩ := ok.more x y le i
        cases head : k x i with
        | nil => simp [remaining,head]
        | cons v vs => exact ⟨extra,by simp [remaining,←eq,head]⟩
      · simpa [remaining,same] using ok.more x y le j

private theorem blocked_ok {hi x : Point n} {k : Point n → Inbox} (ok : Local k)
    (le : Below x hi) (p : Port) :
    eval x (blocked hi k p) = true ↔ permits (k x) p = false := by
  cases p with
  | localAction | send => simp [blocked,eval,permits]
  | recv j v =>
    by_cases small : j < n
    · let i : Fin n := ⟨j,small⟩
      let hit := fun t => !permits (k (fun _ => t)) (.recv j v)
      have mono : ∀ a b, a ≤ b → hit a = true → hit b = true := by
        intro a b bound
        obtain ⟨tail,eq⟩ := ok.more (fun _ => a) (fun _ => b) (fun _ => bound) j
        cases head : k (fun _ => a) j <;> simp [hit,permits,←eq,head]
      have same : k (fun _ => x i) j = k x j := ok.same _ _ i rfl
      rw [blocked,dite_eq_left small]
      change eval x (first i hit (hi i)) = true ↔ _
      rw [first_ok i hit mono, Nat.min_eq_left (le i)]
      simp [hit,permits,same]
    · simp [blocked,small,eval,permits,ok.absent x j small]

private def compareAt (hi : Point n) : Nat → (Point n → Inbox) → Endpoint → Endpoint → Test n
  | fuel, k, a, b =>
    if a = b then .const true
    else if view a = view b then
      obligations ((QueuedReplacement.ports a.offer).map fun p =>
        anyOf (blocked hi k p)
          (match tick a p, tick b p with
          | none, none => .const true
          | some c, some d =>
            match fuel with
            | 0 => .const false
            | m+1 => compareAt hi m (fun x => remaining (k x) p) c d
          | _, _ => .const false))
    else .const false

private theorem compare_ok {hi x : Point n} (le : Below x hi)
    (fuel : Nat) {k : Point n → Inbox} (ok : Local k) (a b : Endpoint)
    (enough : a.program.depth ≤ fuel) :
    eval x (compareAt hi fuel k a b) = true ↔ Equivalent (k x) a b := by
  have advance : ∀ p c d, tick a p = some c → tick b p = some d →
      (eval x (match (generalizing := false) fuel with
        | 0 => Test.const false
        | m+1 => compareAt hi m (fun x => remaining (k x) p) c d) = true ↔
        Equivalent (remaining (k x) p) c d) := by
    intro p c d left _
    have lt := tick_smaller left
    cases fuel with
    | zero => omega
    | succ m => exact compare_ok le m (local_after ok p) c d (by omega)
  rw [compareAt]
  split
  next same => subst b; simp [eval,Equivalent]
  next =>
    rw [unfold_iff]
    split
    next same =>
      simp only [same,true_and,eval_obligations,List.forall_mem_map,eval_any,Bool.or_eq_true,
        blocked_ok ok le]
      apply forall_congr'
      intro p
      apply forall_congr'
      intro _
      cases l : tick a p <;> cases r : tick b p
      · simp [eval,nextPair]
      · simp [eval,nextPair]
      · simp [eval,nextPair]
      · exact or_congr Iff.rfl (advance p _ _ l r)
    next diff => simp [diff,eval]
termination_by fuel

def compareRoles (hi : Point n) (r : Fin n) (p : List Port) (ref : List Turn) (a b : Endpoint) :=
  compareAt hi a.program.depth (RoleGuard.inbox r p ref) a b

theorem comparison {hi x : Point n} {r : Fin n} {p ref a b} (le : Below x hi) :
    eval x (compareRoles hi r p ref a b) = true ↔ Equivalent (RoleGuard.inbox r p ref x) a b := by
  apply compare_ok le _ _ _ _ (Nat.le_refl _)
  constructor
  · intro y z i eq
    simp [RoleGuard.inbox,i.isLt,eq]
  · intro y j large
    simp [RoleGuard.inbox,large]
  · exact fun _ _ h => RoleGuard.extends_inbox h r p ref

/-- No partition of the room or list of maximal unsafe points occurs
in the certificate. One capped execution per demanded send suffices. -/
theorem guard_iff {cap} {initial : Network n} {ref f}
    (reference : Run cap ⟨initial,empty⟩ ref f) (stop : Stopped cap f)
    {r : Fin n} {p : List Port} {hi : Point n} {a b runs}
    (atHold : hi r = p.length)
    (attained : ∃ w u, Run cap ⟨initial,empty⟩ w u ∧ pos w = hi)
    (covers : ∀ {w u}, Run cap ⟨initial,empty⟩ w u →
      (localWord r w).length = p.length → localWord r w = p ∧ Below (pos w) hi)
    (ok : check cap ⟨initial,empty⟩ hi runs (compareRoles hi r p ref a b) = true)
    {x} (credible : Below x hi) :
    eval x (compile (RoleGuard.floorAt r p.length) hi runs (compareRoles hi r p ref a b)) = true ↔
      RoleGuard.Safe cap ⟨initial,empty⟩ r p.length a b x := by
  let lo := RoleGuard.floorAt r p.length
  have floor {y : Point n} (here : y r = p.length) : Below lo y := by
    intro i
    by_cases eq : i = r
    · subst i; simp [lo,RoleGuard.floorAt,here]
    · simp [lo,RoleGuard.floorAt,eq]
  obtain ⟨w,u,path,eq⟩ := attained
  have possible : ∃ y, RolePublishers.At cap ⟨initial,empty⟩
      (fun i => max (lo i) (x i)) hi y :=
    ⟨hi,w,u,path,eq,fun i => Nat.max_le.mpr ⟨floor atHold i,credible i⟩,fun _ => Nat.le_refl _⟩
  rw [RoleFormula.exact reference stop (fun _ => Nat.zero_le _) credible possible ok]
  constructor
  · intro all z v run here seen
    obtain ⟨same,high⟩ := covers run here
    have good := all (pos z) ⟨z,v,run,rfl,fun i =>
      Nat.max_le.mpr ⟨floor (y := pos z) here i,seen i⟩,high⟩
    have agree := (comparison high).mp good
    rw [← same,RoleGuard.reconstruct run reference stop] at agree
    exact agree
  · rintro safe _ ⟨z,v,run,rfl,low,high⟩
    have here : (localWord r z).length = p.length :=
      Nat.le_antisymm (atHold ▸ high r) (by simpa [lo,RoleGuard.floorAt,RoleGuard.pos] using (Nat.le_trans (Nat.le_max_left _ _) (low r)))
    apply (comparison high).mpr
    rw [← (covers run here).1, RoleGuard.reconstruct run reference stop]
    exact safe run here (fun i => Nat.le_trans (Nat.le_max_right _ _) (low i))

end Koto.Link.Buffered.RoleFormula
