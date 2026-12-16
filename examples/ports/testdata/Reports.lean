import Score

/-! The Score module is the certificate emitted for score.koto. -/
open Koto Koto.Port Koto.Port.Cut Koto.Port.Cut.Handoff

namespace Scoreboard

def board : Sequence.Resource := ⟨.buffer,0⟩
def clock : Sequence.Resource := ⟨.buffer,1⟩
def a : Lifetime.Key := ⟨1,1⟩
def b : Lifetime.Key := ⟨2,1⟩
def c : Lifetime.Key := ⟨3,1⟩
def loans : Lifetime.Loans := fun q =>
  if q = a ∨ q = b then [board] else if q = c then [clock] else []

def score : CutData (Fin 6) where
  base := { rest := endpoint.code.drop 5, held := [clock,board], worker := 1
            ledger := { issued := [c,b,a], live := [c,b,a], results := [a], cancellations := [b] } }
  history x := [x.val]

def startTurn (x : Fin 6) : List Port.Event :=
  [.poll 0 true (some x.val), .poll 0 true none, .poll 0 true none,
   .host (.admit a), .host (.admit b), .poll 0 true (some 1),
   .host (.admit c), .poll 0 true (some 1), .host (.result a),
   .host (.cancel b), .host (.cqe c true), .move 0 0]

-- Neither a result, a cancellation request nor a nonfinal completion
-- discharges a loan. Every candidate history reaches this very cut.
theorem reachable : ∀ x, run loans (start endpoint) (startTurn x) =
    some (localAt score x) := by decide

def silent (_ : Fin 6) : Fin 1 := 0
def move (x : Fin 6) : Fin 3 := ⟨x.val / 2,by omega⟩
def turns := List.finRange 6

set_option maxHeartbeats 2000000 in
theorem reports :
    exposes score silent turns loans score.base = some [b,a] ∧
    exposes score move turns loans score.base = some [c,b,a] ∧
    exposes score id turns loans score.base = none := by decide

def Enough {R : Type} (done : List Lifetime.Key) (report : Fin 6 → R) : Prop :=
  Robust score report loans score.base done

theorem silent_iff (done) : Enough done silent ↔ ¬ (a ∈ done ∧ b ∈ done) := by
  have h := unsafe_iff score silent (xs := turns) List.mem_finRange loans score.base done
  rw [reports.1] at h
  simp [Enough, List.subset_def] at h ⊢
  grind

theorem move_iff (done) : Enough done move ↔ ¬ (a ∈ done ∧ b ∈ done ∧ c ∈ done) := by
  have h := unsafe_iff score move (xs := turns) List.mem_finRange loans score.base done
  rw [reports.2.1] at h
  simp [Enough, List.subset_def] at h ⊢
  grind

-- The test can depend on the first candidate. A decoder must answer it
-- even for a second candidate that would refuse the recorded send.
private theorem lower {n k} {done} {report : Fin 6 → Fin n} (ok : Enough done report)
    (sample : Fin k → Fin 6) (test : Fin k → Test)
    (clear : ∀ i, required loans score.base score.base.rest (test i).length ⊆ done)
    (sep : ∀ i j, answer noLoans (localAt score (sample i)) (test i) =
      answer noLoans (localAt score (sample j)) (test i) → i = j) : k ≤ n := by
  have inj (i j) (e : report (sample i) = report (sample j)) : i = j := by
    have eq := (robust_iff ..).mp ok (sample i) (sample j) e (test i)
    have free := (completions ..).mpr (clear i)
    rw [masked, masked] at eq
    apply sep
    simpa [localAt, free] using eq
  have nd : ((List.finRange k).map (report ∘ sample)).Nodup :=
    (List.nodup_finRange k).map (S := fun x y : Fin n => x ≠ y) (f := report ∘ sample)
      (fun x y ne eq => ne (inj x y eq))
  simpa using nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)

def Minimum (done : List Lifetime.Key) (n : Nat) :=
  (∃ report : Fin 6 → Fin n, Enough done report) ∧
    ∀ m, ∀ report : Fin 6 → Fin m, Enough done report → n ≤ m

/-- Exact alphabet size for all settlement orders, including clock first. -/
theorem minimum (done) : Minimum done
    (if a ∈ done ∧ b ∈ done then if c ∈ done then 6 else 3 else 1) := by
  split
  · rename_i ab
    split
    · rename_i hc
      refine ⟨⟨id, fun x y (eq : x = y) _ _ => by rw [eq]⟩,?_⟩
      intro n report ok
      apply lower ok id (fun i => [none, some (move i).val, none, none])
      · intro i
        change [c,b,a] ⊆ done
        simp [List.subset_def]
        grind
      · decide
    · rename_i hc
      refine ⟨⟨move,(move_iff done).mpr (by simp [hc])⟩,?_⟩
      intro n report ok
      apply lower ok (fun i : Fin 3 => ⟨2*i.val,by omega⟩) (fun _ => [none])
      · intro i
        change [b,a] ⊆ done
        simp [List.subset_def]
        grind
      · decide
  · rename_i blocked
    refine ⟨⟨silent,(silent_iff done).mpr blocked⟩,?_⟩
    intro n report _
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (report 0).isLt

/-- Compare the general synthesis with the independent lower bound. -/
theorem derived (done) :
    (table score turns loans score.base done).length =
      if a ∈ done ∧ b ∈ done then if c ∈ done then 6 else 3 else 1 := by
  obtain ⟨⟨f,ok⟩,lowerBound⟩ := minimum done
  obtain ⟨valid,bound⟩ := optimal score (xs := turns) List.mem_finRange loans score.base done
  exact Nat.le_antisymm (bound _ f ok) (lowerBound _ _ valid)

-- Bit i is set while request i is live. The host can use these eight
-- small tables without a search through the continuation at runtime.
def keys := [a,b,c]

def worker (x : Fin 6) : Target.Layout.Machine := ⟨score.base.rest,1,[x.val]⟩

deriving instance DecidableEq for Target.Layout.Machine

theorem worker_at_cut : ∀ x,
    storage.play (storage.initial endpoint) (attempts (startTurn x)) = some (worker x) ∧
    Update.key storage (worker x) = [some x.val] := by decide

theorem represents (x) : storage.Represents (erase (localAt score x)) (worker x) := by
  obtain ⟨m,ran,ok⟩ := Target.Layout.replay allocation (reachable x)
  have eq := Option.some.inj (ran.symm.trans (worker_at_cut x).1)
  exact eq ▸ ok

/-- The encoder table is indexed by the one live cell of the generated
    machine. The owner does not need to log or replay earlier polls. -/
theorem cell_update (batch) (x : Fin 6) :
    (Update.encoder score storage worker (xs := turns) List.mem_finRange loans score.base keys batch).lookup
      [some x.val] = some (Update.send score (xs := turns) List.mem_finRange loans score.base keys batch x).val := by
  rw [← (worker_at_cut x).2]
  exact Update.encode_exact score storage worker represents (fun _ _ => rfl)
    List.mem_finRange loans score.base keys batch x

def selected (mask : Nat) :=
  keys.zipIdx.filterMap fun (q,i) => if mask.testBit i then some q else none

def matrix := depths score turns

def reportsByMask : List (List Nat) :=
  (List.range 8).map fun live =>
    classify matrix score.base.rest loans score.base (selected (7 - live))

-- In an update mask, a set bit *adds* permission for the key to finish.
def updatesByMask : List (List Nat) :=
  (List.range 8).map fun mask =>
    Update.messages loans score.base keys (selected mask) matrix score.base.rest

-- The receiver selects a table by batch and live mask. Only the
-- previous label, incoming symbol and next label appear in each row.
def decodersByMask :=
  (List.range 8).map fun batch => (List.range 8).map fun live =>
    let rows := Update.decoder loans score.base keys (selected batch) matrix score.base.rest
      (selected (7 - live))
    rows.map fun ((old,symbol),new) => [old,symbol,new]

def cost (batch : List Lifetime.Key) :=
  Update.cost score (xs := turns) List.mem_finRange loans score.base keys batch

set_option maxHeartbeats 8000000 in
theorem singleton_costs : cost [a] = 6 ∧ cost [b] = 6 ∧ cost [c] = 2 := by decide +kernel

/-- With two alternative routes to the same distinction, the last test
    misses the first delivery. The observation is still monotone. -/
theorem alternatives :
    Update.Monotone (fun d => a ∈ d ∨ b ∈ d) ∧ ¬ Update.Last (fun d => a ∈ d ∨ b ∈ d) := by
  constructor
  · intro d e sub h
    exact h.imp (fun ha => sub ha) (fun hb => sub hb)
  · intro last
    have h := last [a,b] [a] [] (by simp) (by simp) (by simp)
    exact h.1 (by decide)

#print axioms reachable
#print axioms reports
#print axioms minimum
#print axioms derived
#print axioms cell_update
#print axioms singleton_costs
#print axioms alternatives

end Scoreboard
