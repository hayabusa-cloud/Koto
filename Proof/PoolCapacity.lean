import Proof.PoolLocal

/-! The first bit in each lane uses its reservation. Only the remaining
    bits draw on a shared pool. A refused attempt has no successor. -/
namespace Koto.Role.Pool.Local
open Link Link.Buffered
open FIFO (Member Slot)

variable {n : Nat} {team : Fin n → Member} {routes : List Route}

def reserve (free : Nat) (send : Bool) (d : Nat) : Option Nat :=
  if send then
    if d = 0 then some free else if free = 0 then none else some (free-1)
  else
    if d = 0 then none else some (if d = 1 then free else free+1)

/-- Count the spare slots once when installing this plan. -/
def Plan.free (plan : Plan) := plan.slots - (plan.depth.map (max 1)).sum

abbrev State := Cut × Nat

def Balanced (routes : List Route) (slots : Nat) (s : Cut) (x : State) : Prop :=
  x.1 = s ∧ s.depth.map Prod.fst = routes ∧ charge s.depth + x.2 = slots

def pollBit (x : State) (i : Fin n) (width : Nat) (op : Slot) : Option State :=
  if x.1.phase.length = n ∧ op.2 < n ∧ i.val ≠ op.2 then
    (reserve x.2 op.1 (load x.1.depth (lane i op))).map (next x.1 i width op,·)
  else none

def Plan.poll (plan : Plan) (routes : List Route) (x : State) (i : Fin n) : Option State :=
  plan.dispatch routes x.1 i (pollBit x i)

private theorem replace_depth {r : Route} {ds : Depths} (present : r ∈ ds.map Prod.fst) (d : Nat) :
    (put ds r d).map Prod.fst = ds.map Prod.fst ∧
    max 1 (load ds r) ≤ charge ds ∧
    charge (put ds r d) + max 1 (load ds r) = charge ds + max 1 d := by
  induction ds with
  | nil => simp at present
  | cons item ds ih =>
    obtain ⟨k,v⟩ := item
    by_cases eq : r = k
    · simp [put,load,eq,charge]
      omega
    have mem : r ∈ ds.map Prod.fst := by simpa [eq] using present
    obtain ⟨keys,le,bal⟩ := ih mem
    simp [put,load,eq,keys,charge] at *
    omega

theorem pollBit_eq {s : Cut} {x : State} {slots : Nat} (ok : Balanced routes slots s x)
    (i : Fin n) (width : Nat) (op : Slot) (present : lane i op ∈ routes) :
    Option.Rel (Balanced routes slots) (commitBit s i slots width op) (pollBit x i width op) := by
  obtain ⟨a,free⟩ := x
  obtain ⟨cut,dom,space⟩ := ok
  change a = s at cut
  subst a
  dsimp only at space
  rw [← dom] at present
  obtain ⟨keys,le,cost⟩ := replace_depth present
    (if op.1 then load s.depth (lane i op) + 1 else load s.depth (lane i op) - 1)
  have domain : (next s i width op).depth.map Prod.fst = routes := keys.trans dom
  change charge (next s i width op).depth + _ = _ at cost
  by_cases h : s.phase.length = n ∧ op.2 < n ∧ i.val ≠ op.2
  · obtain ⟨size,lt,ne⟩ := h
    cases dir : op.1 <;>
      simp [commitBit,pollBit,size,lt,ne,dir,roomFor,reserve] at cost ⊢
    all_goals repeat' split
    all_goals first
      | exact .none
      | omega
      | apply Option.Rel.some
        exact ⟨rfl,domain,by dsimp; omega⟩
  · simp only [commitBit,pollBit]
    repeat' split
    all_goals first | exact .none | grind

/-- Successful commits preserve the capacity equation. A refusal in
    either machine is a refusal in both. -/
theorem poll_exact (layout : Layout team routes) (slots : Nat) (pause : List (Fin n))
    (root : Row n) (t : Nat) (bad : List (Key n)) {s : Cut} {x : State}
    (ok : Balanced routes slots s x) (i : Fin n) :
    Option.Rel (Balanced routes slots)
      ((compile team routes slots pause root t bad).run routes s i)
      ((compile team routes slots pause root t bad).poll routes x i) := by
  unfold Plan.run Plan.poll
  rw [ok.1, dispatch_eq layout, dispatch_eq layout]
  split
  · split
    · exact .none
    cases e : (team i).slots[phase s i]? with
    | none => exact .none
    | some op =>
      exact pollBit_eq ok i (team i).slots.length op (layout.2 i op (List.mem_of_getElem? e))
  · exact .none

def Plan.play (plan : Plan) (routes : List Route) (x : State) : List (Fin n) → Option State
  | [] => some x
  | i :: is => (plan.poll routes x i).bind fun y => plan.play routes y is

private theorem bind_rel {R : Cut → State → Prop} {a : Option Cut} {b : Option State}
    {f : Cut → Option Cut} {g : State → Option State}
    (h : Option.Rel R a b) (k : ∀ {s x}, R s x → Option.Rel R (f s) (g x)) :
    Option.Rel R (a.bind f) (b.bind g) := by
  cases h with
  | none => exact .none
  | some r => exact k r

theorem play_exact (layout : Layout team routes) (slots : Nat) (pause : List (Fin n))
    (root : Row n) (t : Nat) (bad : List (Key n)) {s : Cut} {x : State}
    (ok : Balanced routes slots s x) (xs : List (Fin n)) :
    Option.Rel (Balanced routes slots)
      (walk (restrict (step team slots pause) (limit (queued team) t) (permit bad)) s xs)
      ((compile team routes slots pause root t bad).play routes x xs) := by
  rw [← run_eq layout slots pause root t bad]
  induction xs generalizing s x with
  | nil => exact .some ok
  | cons i xs ih =>
    rw [walk, Plan.play]
    exact bind_rel (poll_exact layout slots pause root t bad ok i) (fun h => ih h)

/-- Test successive sends with no intervening receive. The worker can
    inspect the selected queue's depth again at every request. -/
def burst {σ : Type} (send : σ → Nat → Option σ) (state : σ) (depth : Nat) : Nat → Bool
  | 0 => true
  | k+1 => match send state depth with
    | none => false
    | some state' => burst send state' (depth+1) k

theorem burst_iff (free d k : Nat) :
    burst (fun s => reserve s true) free (d+1) k = true ↔ k ≤ free := by
  induction k generalizing free d with
  | zero => simp [burst]
  | succ k ih =>
    cases free with
    | zero => simp [burst,reserve]
    | succ free => simpa [burst,reserve] using ih free (d+1)

/-- With b extra slots, a worker that cannot reread other lanes needs
    b+1 distinguishable states. Start at depth one with b-free extra
    bits on a different lane. Even the first b attempts suffice. -/
theorem separate {σ : Type} (b : Nat) (encode : Fin (b+1) → σ) (send : σ → Nat → Option σ)
    (faithful : ∀ free k, k ≤ b →
      burst send (encode free) 1 k = burst (fun s => reserve s true) free.val 1 k) :
    Function.Injective encode := by
  intro a c eq
  have le (i j : Fin (b+1)) (same : encode i = encode j) : i.val ≤ j.val := by
    have bound := Nat.le_of_lt_succ i.isLt
    apply (burst_iff j.val 0 i.val).mp
    rw [← faithful j _ bound, ← same, faithful i _ bound]
    exact (burst_iff i.val 0 i.val).mpr (Nat.le_refl _)
  exact Fin.ext (Nat.le_antisymm (le a c eq) (le c a eq.symm))

end Koto.Role.Pool.Local
