import Proof.Wake

/-! Prefix-sensitive lowering. Check once on entry, then only after a
new report. A suspension carries no buffered copy of an unexamined
suffix. Inspection and physical retirement are separate events. -/
namespace Koto.Fabric
open Wake
variable {R W A : Type}

structure Stop (R A : Type) where
  state : Nat
  answer : Option A
  rest : List R
  trace : List (Op R)

def more (m : Image R A) : Nat → List R → Stop R A
  | s, [] => ⟨s,none,[],[]⟩
  | s, r :: rs =>
    let step := execute m (.accept r .inspectNow) s
    match step.reply with
    | some v => ⟨step.state,some v,rs,step.trace⟩
    | none =>
      let z := more m step.state rs
      {z with trace := step.trace ++ z.trace}

def run (m : Image R A) (s : Nat) (rs : List R) : Stop R A :=
  let head := execute m .inspectNow s
  match head.reply with
  | some v => ⟨s,some v,rs,head.trace⟩
  | none =>
    let z := more m s rs
    {z with trace := head.trace ++ z.trace}

def extend (m : Image R A) (z : Stop R A) (rs : List R) : Stop R A :=
  match z.answer with
  | some _ => {z with rest := z.rest ++ rs}
  | none =>
    let next := more m z.state rs
    {next with trace := z.trace ++ next.trace}

private theorem add (m : Image R A) (s : Nat) (xs ys : List R) :
    more m s (xs ++ ys) = extend m (more m s xs) ys := by
  induction xs generalizing s with
  | nil => simp [more,extend]
  | cons r rs ih =>
    rw [List.cons_append,more,more]
    cases h : (execute m (.accept r .inspectNow) s).reply with
    | some v => rfl
    | none =>
      simp only [ih,extend]
      split <;> simp [List.append_assoc]

theorem resume (m : Image R A) (s : Nat) (xs ys : List R) :
    run m s (xs ++ ys) = extend m (run m s xs) ys := by
  simp only [run]
  cases (execute m .inspectNow s).reply with
  | some v => rfl
  | none =>
    simp only [add m s xs ys,extend]
    split <;> simp [List.append_assoc]

variable (q : Source W R A)

def Silent (pre used : List R) :=
  ∀ xs r ys, used = xs ++ r :: ys → ∀ v, ¬q.Stable (pre ++ xs) v

/-- Independent accounting on the consumed input, including each
data-dependent inspection. There is no charge on an unread suffix. -/
def cost : List R → List R → List (Op R)
  | _, [] => []
  | pre, r :: rs =>
    let next := pre ++ [r]
    direct [r] (q.remaining next) ++ cost next rs

def Correct (pre input : List R) (z : Stop R A) (start : List (Op R)) :=
  ∃ used, input = used ++ z.rest ∧ Silent q pre used ∧
    z.state = q.remaining (pre ++ used) ∧
    (∀ v, z.answer = some v ↔ q.Stable (pre ++ used) v) ∧
    (z.answer = none → z.rest = []) ∧ z.trace = start ++ cost q pre used

variable [DecidableEq A]

omit [DecidableEq A] in
private theorem before (pre : List R) (r : R) (used : List R)
    (no : ∀ v, ¬q.Stable pre v) (h : Silent q (pre ++ [r]) used) :
    Silent q pre (r :: used) := by
  intro xs a ys e v
  cases xs with
  | nil => simpa using no v
  | cons k ks =>
    obtain ⟨rfl,eq⟩ := List.cons.inj e
    simpa using h ks a ys eq v

private theorem tail (pre input : List R)
    (no : inspect q.compile (q.remaining pre) = none) :
    Correct q pre input (more q.compile (q.remaining pre) input) [] := by
  have empty (v) : ¬q.Stable pre v := by rw [← q.exact,no];simp
  induction input generalizing pre with
  | nil =>
    exact ⟨[],rfl,by simp [Silent],by simp [more],
      fun v => by simp [more,empty],fun _ => rfl,rfl⟩
  | cons r rs ih =>
    rw [more,show Code.accept r .inspectNow = emit [r] from rfl,lowering]
    cases h : inspect q.compile (q.remaining (pre ++ [r])) with
    | some v =>
      refine ⟨[r],rfl,before q pre r [] empty (by simp [Silent]),rfl,?_,by simp,by simp [cost]⟩
      intro a
      rw [← q.exact,h]
    | none =>
      have next (v) : ¬q.Stable (pre ++ [r]) v := by rw [← q.exact,h];simp
      obtain ⟨used,e,early,state,ans,rest,trace⟩ := ih _ h next
      refine ⟨r :: used,congrArg (List.cons r) e,before q pre r used empty early,?_,?_,rest,?_⟩
      · simpa using state
      · intro v
        simpa using ans v
      · simp [cost,trace]

theorem correct (pre input : List R) :
    Correct q pre input (run q.compile (q.remaining pre) input) (direct [] (q.remaining pre)) := by
  rw [run,show (Code.inspectNow : Code R) = emit [] from rfl,lowering,List.append_nil]
  cases h : inspect q.compile (q.remaining pre) with
  | some v =>
    refine ⟨[],rfl,by simp [Silent],by simp,?_,by simp,by simp [cost]⟩
    intro a
    simp [← q.exact,h]
  | none =>
    obtain ⟨used,e,early,state,ans,rest,trace⟩ := tail q pre input h
    exact ⟨used,e,early,state,ans,rest,by simp [trace]⟩


/-- For authentic input, stopping at the first sufficient prefix
preserves the observable result of inspecting the entire list. -/
theorem answer (pre input : List R) (x : W) (ok : q.Fits (pre ++ input) x) (v : A) :
    (run q.compile (q.remaining pre) input).answer = some v ↔ q.Stable (pre ++ input) v := by
  obtain ⟨used,split,_,_,ans,empty,_⟩ := correct q pre input
  have sub (y) (h : q.Fits (pre ++ input) y) : q.Fits (pre ++ used) y := by
    rw [split,← List.append_assoc] at h
    exact fun r hr => h r (List.mem_append_left _ hr)
  constructor
  · exact fun yes => ⟨⟨x,ok⟩,fun y h => ((ans v).mp yes).2 y (sub y h)⟩
  · intro yes
    cases h : (run q.compile (q.remaining pre) input).answer with
    | none =>
      have eq := split.trans (by rw [empty h,List.append_nil])
      exact (h.symm.trans ((ans v).mpr (by rw [← eq];exact yes)))
    | some w =>
      have ew := ((ans w).mp h).2 x (sub x ok)
      exact congrArg some (ew.symm.trans (yes.2 x ok))

omit [DecidableEq A] in
theorem charges (pre used : List R) (x : W) (ok : q.Fits (pre ++ used) x) :
    (cost q pre used).length = 6 * used.length := by
  induction used generalizing pre with
  | nil => simp [cost]
  | cons r rs ih =>
    have good : q.Fits ((pre ++ [r]) ++ rs) x := by simpa using ok
    have nz := (q.viable (pre ++ [r])).mpr ⟨x,fun a ha => good a (List.mem_append_left _ ha)⟩
    rw [cost,List.length_append,ih _ good]
    simp [direct,nz]
    omega

theorem work (pre input : List R) (x : W) (ok : q.Fits (pre ++ input) x) :
    let z := run q.compile (q.remaining pre) input
    z.trace.length + 6 * z.rest.length = 4 + 6 * input.length := by
  obtain ⟨used,split,_,_,_,_,trace⟩ := correct q pre input
  have nz := (q.viable pre).mpr ⟨x,fun r h => ok r (List.mem_append_left _ h)⟩
  have all := ok
  rw [split,← List.append_assoc] at all
  have prefixOK : q.Fits (pre ++ used) x := fun r h => all r (List.mem_append_left _ h)
  have count := congrArg List.length split
  rw [List.length_append] at count
  dsimp only
  rw [trace,List.length_append,charges q pre used x prefixOK]
  simp [direct,nz]
  omega

theorem safe {loans : Lifetime.Loans} {first last : Lifetime.State}
    {es : List Lifetime.Event} (host : Lifetime.Run loans first es last)
    (valid : Lifetime.Safe loans first) (pre input : List R) :
    Correct q pre input (run q.compile (q.remaining pre) input) (direct [] (q.remaining pre)) ∧
    Lifetime.Safe loans last ∧ ∀ k ∈ first.live, ∀ u ∈ loans k, u ∈ last.retired →
      Lifetime.Event.cqe k false ∈ es :=
  ⟨correct q pre input,host.preserves_safe valid,
    fun _ h _ hu => Lifetime.retirement_requires_terminal host valid h hu⟩

end Koto.Fabric
