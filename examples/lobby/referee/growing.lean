import Proof.Audit

/-! A well-typed referee whose rounds get longer. Each score costs one
    more camera request than the previous score. -/
namespace Koto.Examples.Growing
open RecursiveFunctions RecursiveFunctions.Usage RecursiveFunctions.Usage.Roles
open OpenHandler.Discard OpenHandler.Discard.Recursive

-- F g x = F (fun y => camera (g y)) (score (g x))
private def body : Usage.Source :=
  .app (.app (.var 2) (.lam atom (.app (.var 5) (.app (.var 2) (.var 0)))))
    (.app (.var 5) (.app (.var 1) (.var 0)))

private def loop : Usage.Source := .recFun action action (.lam atom body)
private def program : Usage.Source := .app (.app loop (.lam atom (.var 0))) (.var 0)

theorem accepted : admitted ["camera","score"] program 0 true := by decide +kernel

private def more : Term := .app (.var 3) (.app (.var 1) (.var 0))

private def batch : Nat → Term
  | 0 => .lam (.var 0)
  | n+1 => .lam (more.sub (Term.liftSub (Term.push (batch n) Term.var)))

private def next (n : Nat) : Term :=
  .lam (body.raw.sub (Term.liftSub (Term.push (batch n) (Term.push loop.raw Term.var))))

private def frames : Nat → Roles.Stack
  | 0 => []
  | n+1 => .argument (.var 1) .var :: frames n

private def outer (n : Nat) : Roles.Stack :=
  [.argument (next (n+1)) .lam, .argument (.var 2) .var]

private def start (n : Nat) : Term := .app (next n) token
private def atCut (n r : Nat) : Term := plug (outer n) (plug (frames r) token)

private theorem ready (n : Nat) : Value (batch n) := by cases n <;> exact .lam

private theorem prepare (n : Nat) :
    Path 2 (.app (batch n) token) (n+1) [] (plug (frames n) token) := by
  induction n with
  | zero => exact .step (c := 1) (a := 0) (.beta .var) .stop
  | succ n ih =>
    rw [Nat.add_comm (n+1) 1]
    refine .step (.beta .var) ?_
    rw [open_one]
    exact ih.under [.argument (.var 1) .var]

private theorem enter (n : Nat) :
    Path 2 (start n) (1+(1+(n+1))) [] (atCut n n) := by
  refine .step (.beta .var) ?_
  rw [open_one]
  change Path 2 (.app (.app loop.raw (batch (n+1))) (.app (.var 2) (.app (batch n) token))) _ _ _
  exact .step (.fn (.call (ready _))) ((prepare n).under (outer n))

private theorem camera (n r : Nat) :
    Path 2 (atCut n (r+1)) 0 [0] (atCut n r) := by
  have take : Path 2 (plug (frames (r+1)) token) 0 [0] (plug (frames r) token) := by
    induction r with
    | zero => exact .call 0 [] .stop
    | succ r ih => exact ih.under [.argument (.var 1) .var]
  exact take.under (outer n)

private theorem score (n : Nat) :
    Path 2 (atCut n 0) 0 [1] (start (n+1)) :=
  .call 1 [.argument (next (n+1)) .lam] .stop

private structure Position where
  round : Nat
  left : Nat
  bound : left ≤ round

private def Position.term (p : Position) : Term := atCut p.round p.left

private def Position.step : Position → Position
  | ⟨n,0,_⟩ => ⟨n+1,n+1,by omega⟩
  | ⟨n,r+1,h⟩ => ⟨n,r,by omega⟩

private def total : Nat → Nat
  | 0 => 0
  | n+1 => total n + n + 1

private def Position.age (p : Position) := total p.round + (p.round-p.left)

private theorem age_step (p : Position) : p.step.age = p.age + 1 := by
  obtain ⟨n, _ | r,h⟩ := p <;> simp only [Position.age,Position.step,total] <;> omega

private def position : Nat → Position
  | 0 => ⟨0,0,by omega⟩
  | i+1 => (position i).step

private theorem position_age (i : Nat) : (position i).age = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [position,age_step,ih]

private def plan : Growth (Fin 2) := ⟨[0],[1]⟩

theorem compiled : Growth.Certified program plan := by
  apply Growth.checked
  · decide +kernel
  · exact Growth.read_program plan

private def distinct (i : Fin 2) := if i = 0 then "camera" else "score"

theorem split : Growth.Transfer program.raw (fun _ : Fin 2 => "inspect") distinct 1 0 :=
  compiled.rebind _ _

/-- Skip completed rounds by their lengths. The worker does not invoke
    a callback while reconstructing the remaining camera count. -/
private def restore (n age : Nat) : Position :=
  if h : age ≤ n then ⟨n,n-age,by omega⟩
  else restore (n+1) (age-(n+1))
termination_by age

private theorem restore_age (n i : Nat) : (restore n i).age = total n + i := by
  rw [restore]
  split
  · simp only [Position.age]
    omega
  · rw [restore_age,total]
    omega
termination_by i

private theorem count (n : Nat) : (plan.word n).length = total n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [Growth.word,List.length_append,ih,Growth.round,List.length_append,Growth.copies_length,total]
    simp [plan,Nat.add_assoc]

/-- From any actual suspension point after i replies, the counted block
    invoked with the remaining cameras reaches exactly the next round. -/
theorem takeover (p : Residual 2 program.raw) :
    let cut := restore 0 p.word.length
    ∃ a, p.work + a = Growth.localCalls (cut.round+1) ∧
      Path 2 p.remaining a (plan.round cut.left) (plan.start (cut.round+1)) := by
  have eq := restore_age 0 p.word.length
  simp only [total,Nat.zero_add] at eq
  generalize restore 0 p.word.length = cut at *
  have b := cut.bound
  have rem : cut.round - (cut.round-cut.left) = cut.left := by omega
  have ready : p.word.length = (plan.word cut.round).length +
      (cut.round-cut.left)*plan.increment.length := by
    rw [count]
    simpa [plan,Position.age] using eq.symm
  have h := plan.resume p (Nat.sub_le _ _) ready
    (by simp [Growth.round,plan])
  rw [rem] at h
  exact h

def requestAt (i : Nat) : Fin 2 := if (position i).left = 0 then 1 else 0

def prefixAt : Nat → List (Fin 2)
  | 0 => []
  | i+1 => prefixAt i ++ [requestAt i]

def localCalls : Nat → Nat
  | 0 => 4
  | i+1 => localCalls i + if (position i).left = 0 then (position i).round+4 else 0

@[simp] theorem length_prefixAt (i : Nat) : (prefixAt i).length = i := by
  induction i <;> simp_all [prefixAt]

/-- The counter machine and the local work done before each new offer. -/
theorem visit (i : Nat) : Path 2 program.raw (localCalls i) (prefixAt i) (position i).term := by
  induction i with
  | zero => exact .step (c := 1) (a := 3) (.fn (.call .lam)) (enter 0)
  | succ i ih =>
    rw [localCalls,prefixAt,requestAt,position]
    generalize position i = p at *
    obtain ⟨n, _ | r,h⟩ := p
    · simp only [↓reduceIte]
      rw [show n+4 = 0+(1+(1+(n+1+1))) by omega]
      exact ih.append ((score n).append (enter (n+1)))
    · exact ih.append (camera n r)

private theorem focus (i : Nat) :
    ∃ fs, (position i).term = plug fs (request (requestAt i)) := by
  unfold requestAt
  obtain ⟨n, _ | r,h⟩ := position i
  · exact ⟨[.argument (next (n+1)) .lam],rfl⟩
  · have last : plug (frames (r+1)) token = plug (frames r) (request 0) := by
      clear h
      induction r with
      | zero => rfl
      | succ r ih => exact congrArg (Term.app (.var 1)) ih
    exact ⟨.argument (next (n+1)) .lam :: .argument (.var 2) .var :: frames r,
      congrArg (plug (outer n)) last⟩

/-- The next callback receives the previous callback's actual result. The
    last offer costs no reply. Its continuation accepts the next answer. -/
theorem issued (i : Nat) (vf : ∀ j, Value (f j)) (vx : Value x)
    (calls : Calls f (prefixAt i) x k v) :
    ∃ fs stack, Path 2 program.raw (localCalls i) (prefixAt i) (plug fs (request (requestAt i))) ∧
      SourceRun (localCalls i + k) (program.raw.sub (supply f x))
        (plug stack (.app (f (requestAt i)) v)) ∧
      ∀ answer, plug stack answer = (plug fs token).sub (supply f answer) := by
  obtain ⟨fs,eq⟩ := focus i
  have path := visit i
  rw [eq] at path
  obtain ⟨d,start,ok⟩ := (Roles.checked accepted).1
  obtain ⟨stack,run,resume⟩ := path.issued d ok start vf vx calls
  exact ⟨fs,stack,path,run,resume⟩

private def reached (i : Nat) : Residual 2 program.raw := ⟨_,_,_,visit i⟩

private def obs (e : Term) := Cycle.requests e (id : Fin 2 → Fin 2)

private theorem coherent (e : Term) (name : Fin 2 → α) : Coherent (Cycle.requests e name) := by
  refine ⟨⟨[],_,_,.stop,rfl,by simp⟩,?_⟩
  rintro u v b ⟨w,a,z,p,eq,_⟩
  obtain ⟨x,y,rfl,hx,_⟩ := List.append_eq_map_iff.mp eq
  obtain ⟨_,_,q⟩ := p.prefix
  exact ⟨_,_,_,q,hx.symm,by simp⟩

private theorem same_word (p : Path 2 e a u y) (q : Path 2 e b v z)
    (len : u.length = v.length) : u = v := by
  rcases p.compare q with ⟨_,w,_,_,rfl⟩ | ⟨_,w,_,_,rfl⟩ <;>
    simp only [List.length_append] at len <;>
    simp [List.eq_nil_of_length_eq_zero (show w.length = 0 by omega)]

/-- Every answered prefix is generated, and the source keeps running. -/
theorem exact_prefix (p : Residual 2 program.raw) :
    p.word = prefixAt p.word.length ∧ ¬ Value p.remaining := by
  refine ⟨same_word p.path (visit _) (length_prefixAt _).symm,?_⟩
  intro done
  have nextPath := visit (p.word.length+1)
  rcases p.path.compare nextPath with ⟨_,_,q,_,eq⟩ | ⟨_,_,_,_,eq⟩
  · have len := congrArg List.length eq
    simp [(q.of_value done).2.1] at len
  · have len := congrArg List.length eq
    simp at len
    omega

theorem no_return (vf : ∀ j, Value (f j)) (vx : Value x)
    (run : SourceRun k (program.raw.sub (supply f x)) y) : ¬ Value y := by
  intro vy
  obtain ⟨d,start,ok⟩ := (Roles.checked accepted).1
  obtain ⟨_,_,p⟩ := discover program.raw d ok start vf vx k run vy
  exact (exact_prefix ⟨_,_,_,p⟩).2 .var

open Koto.UtilityTarget in
theorem direct_cost (i : Nat) (other : List String)
    (same : ∀ h : String → List String → List String,
      run h other [] = run h (named ["camera","score"] (prefixAt i)) []) :
    (instructions other).length = i := by
  rw [call_count,(word_iff ..).mp same]
  simp [named]

private theorem same_age (p q : Residual 2 program.raw)
    (len : p.word.length = q.word.length) : obs p.remaining = obs q.remaining := by
  suffices (obs p.remaining).cut = (obs q.remaining).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  funext w b
  apply propext
  rw [obs,obs,Cycle.after_path p.path,Cycle.after_path q.path,same_word p.path q.path len]

private def Agree (y z : Term) : Prop :=
  ∀ w, (obs y).cut w .pending ↔ (obs z).cut w .pending

private theorem consume (p : Path 2 e a [i] y) (q : Path 2 f b [i] z)
    (h : Agree e f) : Agree y z := by
  intro w
  rw [obs,obs,Cycle.after_path p,Cycle.after_path q]
  exact h _

private theorem differs (p : Path 2 e a [i] y) (q : Path 2 f b [j] z)
    (ne : i ≠ j) (h : Agree e f) : False := by
  obtain ⟨w,_,_,t,eq,_⟩ := (h [i]).mp ⟨_,_,_,p,by simp,by simp⟩
  simp at eq
  subst w
  exact ne (List.cons.inj (same_word t q rfl)).1

-- Answer cameras until the first score. If both sources reach the score
-- together, the same reasoning can be repeated in the next round.
private theorem gaps (h : Agree (atCut n r) (atCut m s)) :
    r = s ∧ Agree (atCut (n+1) (n+1)) (atCut (m+1) (m+1)) := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero => exact ⟨rfl,consume ((score n).append (enter (n+1))) ((score m).append (enter (m+1))) h⟩
    | succ s => exact False.elim (differs (score n) (camera m s) (by decide) h)
  | succ r ih =>
    cases s with
    | zero => exact False.elim (differs (camera n r) (score m) (by decide) h)
    | succ s =>
      obtain ⟨rfl,next⟩ := ih (consume (camera n r) (camera m s) h)
      exact ⟨rfl,next⟩

private abbrev Answers := fun _ : Fin 2 => Unit

private theorem normalized (p : Residual 2 program.raw) :
    ∃ u : Position, u.age = p.word.length ∧ obs p.remaining = obs u.term := by
  exact ⟨_,position_age p.word.length,same_age p (reached _) (length_prefixAt _).symm⟩

/-- Local steps preserving the number of answered requests are invisible.
    Any two different numbers can be distinguished before or at the second score. -/
theorem age_exact (p q : Residual 2 program.raw) :
    Indistinguishable (obs p.remaining) (obs q.remaining) Answers ↔
      p.word.length = q.word.length := by
  constructor
  · obtain ⟨u,hu,eu⟩ := normalized p
    obtain ⟨v,hv,ev⟩ := normalized q
    rw [eu,ev,← hu,← hv]
    intro clients
    have cut := ((clients_iff (R := Answers) (fun _ => ()) _ _
      (coherent u.term id) (coherent v.term id)).mp clients).2 trivial
    have same : Agree (atCut u.round u.left) (atCut v.round v.left) := fun w => cut w .pending
    obtain ⟨slots,h⟩ := gaps same
    have rounds := Nat.succ.inj (gaps h).1
    simp only [Position.age,slots,rounds]
  · intro eq
    rw [same_age p q eq]
    exact fun _ => Iff.rfl

private theorem constant_cut (a : α) (w : List α) (b : Boundary) :
    (Cycle.requests program.raw (fun _ : Fin 2 => a)).cut w b ↔
      b = .pending ∧ w = List.replicate w.length a := by
  constructor
  · rintro ⟨u,_,_,path,rfl,ret⟩
    refine ⟨?_,by simp [List.map_const']⟩
    cases b with
    | pending => rfl
    | returned => exact False.elim ((exact_prefix ⟨_,_,_,path⟩).2 ((ret rfl).symm ▸ Value.var))
  · rintro ⟨rfl,eq⟩
    exact ⟨_,_,_,visit w.length,by simpa [List.map_const'] using eq,by simp⟩

private theorem shared (a : α) (p : Residual 2 program.raw) :
    Cycle.requests p.remaining (fun _ : Fin 2 => a) =
      Cycle.requests program.raw (fun _ : Fin 2 => a) := by
  let f := fun _ : Fin 2 => a
  suffices (Cycle.requests p.remaining f).cut = (Cycle.requests program.raw f).cut from
    congrArg (OpenHandler.Discard.Recursive.Source.mk True) this
  unfold f
  funext w b
  apply propext
  rw [Cycle.after_path p.path,constant_cut,constant_cut,List.length_append,List.length_map,
    List.map_const',← List.replicate_append_replicate,List.append_cancel_left_eq]

/-- Distinguishable positions depend on the visible names. Binding both
    roles to one name leaves just a single future request stream. -/
theorem named_exact [DecidableEq α] (name : Fin 2 → α) {R : α → Type}
    (reply : ∀ x, R x) (p q : Residual 2 program.raw) :
    Indistinguishable (Cycle.requests p.remaining name) (Cycle.requests q.remaining name) R ↔
      name 0 = name 1 ∨ p.word.length = q.word.length := by
  by_cases eq : name 0 = name 1
  · have constant : name = fun _ => name 0 := by
      funext i
      rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
      · rfl
      · exact eq.symm
    rw [constant,shared _ p,shared _ q]
    exact iff_of_true (fun _ => Iff.rfl) (.inl rfl)
  rw [or_iff_right eq]
  apply plan.age_exact name reply
  simp [Growth.commutes,Growth.map,plan,eq]

/-- Precisely the messages that determine the count suffice. The
    receiver is allowed to choose its handler after the report is fixed. -/
theorem report_iff [DecidableEq α] (name : Fin 2 → α) {R : α → Type}
    (reply : ∀ a, R a) (send : Residual 2 program.raw → Msg) :
    Cycle.Adequate name R send ↔
      ∀ p q, send p = send q → name 0 = name 1 ∨ p.word.length = q.word.length := by
  constructor
  · intro ok p q eq
    apply (named_exact name reply p q).mp
    intro Y s
    obtain ⟨read,spec⟩ := ok s
    rw [← spec,← spec,eq]
  · intro ok Y s
    refine ⟨fun m => ∃ q, send q = m ∧ Allows (Cycle.requests q.remaining name) s,fun p => ?_⟩
    exact ⟨fun ⟨q,eq,pass⟩ => ((named_exact name reply q p).mpr (ok q p eq) s).mp pass,
      fun pass => ⟨p,rfl,pass⟩⟩

theorem one_message [DecidableEq α] (a : α) {R : α → Type} (reply : ∀ z, R z) :
    Cycle.Adequate (fun _ => a) R (fun _ : Residual 2 program.raw => ()) :=
  (report_iff _ reply _).mpr fun _ _ _ => .inl rfl

theorem answer_count : Cycle.Adequate id Answers
    (fun p : Residual 2 program.raw => p.word.length) :=
  (report_iff id (R := Answers) (fun _ => ()) _).mpr fun _ _ eq => .inr eq

theorem no_finite_report [DecidableEq α] (name : Fin 2 → α) {R : α → Type}
    (reply : ∀ z, R z) (ne : name 0 ≠ name 1) (messages : Enumeration Msg)
    (send : Residual 2 program.raw → Msg) : ¬ Cycle.Adequate name R send := by
  intro ok
  have h := (plan.finite_iff name reply).mp ⟨_,⟨messages⟩,send,ok⟩
  simp [Growth.commutes,Growth.map,plan,ne] at h

theorem no_cycle (c : Cycle (Fin 2)) : ¬ c.Certifies program.raw :=
  fun h => no_finite_report id (R := Answers) (fun _ => ()) (by decide)
    (c.map id).cursors _ (Cycle.position_adequate h id Answers)

theorem search_misses (fuel : Nat) : Cycle.search 2 program.raw fuel = none := by
  cases h : Cycle.search 2 program.raw fuel with
  | none => rfl
  | some c => exact False.elim (no_cycle c (Cycle.search_sound h))

#eval show IO Unit from do
  let path := "examples/lobby/referee/growing.kir"
  checkSource path (← IO.FS.readBinFile path) ["camera","score"] program
  let path := "examples/lobby/referee/inspect.kir"
  checkSource path (← IO.FS.readBinFile path) ["inspect","inspect"] program

#guard prefixAt 6 == [1,0,1,0,0,1] && localCalls 6 == 19 && requestAt 6 == 0

-- A six-call block can have just two visible phases. Moving the finish
-- by one position destroys commutation even with the same two names.
#guard Growth.reports ⟨["view","vote"],["view","vote","view","vote"]⟩ == some 2
#guard Growth.reports ⟨["view","vote"],["vote","view","vote","view"]⟩ == none
#guard Growth.reports (α := String) ⟨[],[]⟩ == some 1

-- Evaluate the source slots up to the second score after a move.
-- Only the prefix uses the old bindings. Each inspection returns its input.
private def row (i : Nat) (inspect : Bool) : String :=
  let cut := position i
  let before := prefixAt i
  let full := prefixAt (total (cut.round+2))
  let showWord (w : List (Fin 2)) := String.ofList (w.map fun j => if j = 0 then 'c' else 's')
  let fold (w : List (Fin 2)) := w.foldl (fun (v : UInt64) j => v*33 + (if j = 0 then 1 else 2)) 1
  let seen := if inspect then String.ofList (before.map fun _ => 'i') else showWord before
  let active := if inspect then [] else before
  let after := full.drop i
  String.intercalate " " [toString i,seen,toString (fold active),toString cut.round,
    toString cut.left,showWord after,toString (fold (active ++ after))]

def replay (input : String) : Except String Unit := do
  let rows := input.splitOn "\n"
  unless rows.length = 385 && rows.getLast? == some "" do
    throw "expected 192 handoffs for each set of initial review bindings"
  for i in [:192] do
    unless rows[i]? == some (row i false) do
      throw s!"growing review {i} differs from the uninterrupted source"
    unless rows[i+192]? == some (row i true) do
      throw s!"review split at {i} differs from the source with inspection before the move"

#koto_audit compiled
#koto_audit split
#koto_audit takeover
#koto_audit accepted
#koto_audit visit
#koto_audit issued
#koto_audit exact_prefix
#koto_audit no_return
#koto_audit direct_cost
#koto_audit age_exact
#koto_audit named_exact
#koto_audit report_iff
#koto_audit one_message
#koto_audit answer_count
#koto_audit no_finite_report
#koto_audit no_cycle
#koto_audit search_misses

end Koto.Examples.Growing

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the growing review observation file")
  if let .error msg := Koto.Examples.Growing.replay (← IO.FS.readFile path) then
    throw (IO.userError msg)
  IO.println "Replayed 192 growing review handoffs and 192 inspection splits."
