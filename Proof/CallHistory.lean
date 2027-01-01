import Proof.CallWindow
import Proof.ReplayJSON

/-! Replay completed host polls without trusting the producer to identify a
    global occurrence, pair two calls, discard retries or choose a schedule. -/
namespace Koto.Link.CallHistory
open Sequence (Action Value Resource Ty)
open CallWindow (Window)

inductive Request where
  | send (peer : Nat) (value : Value)
  | recv (peer : Nat) (payload : Ty)
  | close
  | release (owner : Resource)
  deriving DecidableEq

def Request.action : Request → Action
  | .send _ v => .send v
  | .recv _ t => .recv t
  | .close => .close
  | .release r => .release r

def Request.answer : Request → Value → Option Port
  | .send peer v, .unit => some (.send peer v)
  | .recv peer t, v => if v.type = t then some (.recv peer v) else none
  | .close, .unit | .release _, .unit => some .localAction
  | _, _ => none

inductive Answer where
  | ok (value : Value)
  | wouldBlock | errMore

structure Poll where
  window : Window
  request : Request
  answer : Answer

structure Call where
  action : Action
  port : Port
  window : Window

/-- A control keeps the first entry and the exact request. Retrying on
    another worker has the same meaning as retrying on the original one. -/
def collect (previous : Nat) (pending : Option (Request × Nat)) :
    List Poll → Option (List Call)
  | [] => if pending.isNone then some [] else none
  | p :: ps => do
    guard (previous ≤ p.window.first ∧ p.window.first ≤ p.window.last)
    let first ← match pending with
      | none => some p.window.first
      | some (request, t) => if request = p.request then some t else none
    match p.answer with
    | .wouldBlock | .errMore => collect p.window.last (some (p.request, first)) ps
    | .ok v =>
      let port ← p.request.answer v
      let rest ← collect p.window.last none ps
      return ⟨p.request.action, port, ⟨first, p.window.last⟩⟩ :: rest

/-- A serial prefix of noncommitting polls of a single request. -/
inductive Retries (request : Request) : Nat → List Poll → Nat → Prop where
  | nil : Retries request t [] t
  | cons (same : p.request = request)
      (serial : before ≤ p.window.first ∧ p.window.first ≤ p.window.last)
      (control : p.answer = .wouldBlock ∨ p.answer = .errMore)
      (rest : Retries request p.window.last ps after_) :
      Retries request before (p :: ps) after_

theorem retries_keep_entry {q : Request} (h : Retries q before waits after_)
    (first : Nat) (tail : List Poll) :
    collect before (some (q, first)) (waits ++ tail) =
      collect after_ (some (q, first)) tail := by
  induction h with
  | nil => rfl
  | cons same serial control rest ih =>
    rcases control with h | h <;> simpa [collect, same, serial, h, guard] using ih

/-- A local fault contradicts a poll already recorded. A request still
    pending at the end of the file can admit a successful continuation. -/
inductive PollFault where
  | invalid (reason : String)
  | overlap (entry previous : Nat)
  | reversed (entry leave : Nat)
  | changed (expected actual : Request)
  | reply (request : Request) (actual : Value)

abbrev Pending := Option (Request × Nat)

/-- A pending request may have started before the previous poll returned.
    Remember a lower bound for that entry across both kinds of retry. -/
private theorem collect_from {ps : List Poll} {previous start : Nat} {pending : Pending}
    {cs : List Call} (lower : start ≤ previous)
    (openCall : ∀ q t, pending = some (q, t) → start ≤ t ∧ t ≤ previous)
    (done : collect previous pending ps = some cs) :
    (∀ c ∈ cs, start ≤ c.window.first ∧ c.window.first ≤ c.window.last) ∧
      cs.Pairwise (fun a b => a.window.last ≤ b.window.first) := by
  induction ps generalizing previous start pending cs with
  | nil =>
    cases pending <;> simp [collect] at done
    subst cs
    simp
  | cons p ps ih =>
    by_cases times : previous ≤ p.window.first ∧ p.window.first ≤ p.window.last
    case neg => simp [collect, guard, times, failure] at done
    simp [collect, guard, times] at done
    cases pending
    case' none => simp only at done
    case' some pair =>
      obtain ⟨q, t⟩ := pair
      specialize openCall q t rfl
      simp only at done
      split at done
      case isFalse => contradiction
    all_goals
      cases h : p.answer <;> simp only [h] at done
    all_goals
      try
        refine ih (Nat.le_trans lower (Nat.le_trans times.1 times.2)) ?_ done
        intro q t eq
        cases eq
        omega
    all_goals
      obtain ⟨port, _, rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨tail, next, eq⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨valid, serial⟩ := ih (Nat.le_refl _) (by simp) next
      simp at eq
      subst cs
      simp only [List.forall_mem_cons, List.pairwise_cons]
      have le := Nat.le_trans lower (Nat.le_trans times.1 times.2)
      exact ⟨⟨by omega, fun c hc => ⟨Nat.le_trans le (valid c hc).1, (valid c hc).2⟩⟩,
        fun c hc => (valid c hc).1, serial⟩

theorem collect_windows {ps : List Poll} {cs : List Call} (done : collect 0 none ps = some cs) :
    (∀ w ∈ cs.map Call.window, w.first ≤ w.last) ∧
      (cs.map Call.window).Pairwise (fun a b => a.last ≤ b.first) := by
  obtain ⟨valid, serial⟩ := collect_from (Nat.le_refl _) (by simp) done
  simpa [List.pairwise_map] using And.intro valid serial

/-- A control keeps the original entry mark. Store only completed calls
    and the one open request while reading a role's polls. -/
structure Cursor where
  previous : Nat
  pending : Pending
  reversed : List Call := []

private def Cursor.step (s : Cursor) (p : Poll) : Except PollFault Cursor :=
  if p.window.first < s.previous then .error (.overlap p.window.first s.previous)
  else if p.window.last < p.window.first then .error (.reversed p.window.first p.window.last)
  else
    match s.pending with
    | none => reply p.window.first
    | some (q, t) => if q = p.request then reply t else .error (.changed q p.request)
where
  reply first : Except PollFault Cursor :=
    match p.answer with
    | .wouldBlock | .errMore =>
      .ok ⟨p.window.last, some (p.request, first), s.reversed⟩
    | .ok v =>
      match p.request.answer v with
      | none => .error (.reply p.request v)
      | some port =>
        let call := ⟨p.request.action, port, ⟨first, p.window.last⟩⟩
        .ok ⟨p.window.last, none, call :: s.reversed⟩

/-- Decode and check one row before looking at the next. A later syntax
    error must not hide a contradiction in an earlier retry. -/
def scan (decode : α → Except String Poll) (s : Cursor) (offset : Nat) :
    List α → Except (Nat × PollFault) Cursor
  | [] => .ok s
  | x :: xs =>
    match decode x with
    | .error why => .error (offset, .invalid why)
    | .ok p =>
      match s.step p with
      | .error why => .error (offset, why)
      | .ok next => scan decode next (offset + 1) xs

def CanFinish (previous : Nat) (pending : Pending) (ps : List Poll) : Prop :=
  ∃ more, (collect previous pending (ps ++ more)).isSome

private theorem canFinish_nil (previous : Nat) (pending : Pending) :
    CanFinish previous pending [] := by
  match pending with
  | none => exact ⟨[], rfl⟩
  | some (q, t) =>
    have answer : ∃ v port, q.answer v = some port := by
      cases q with
      | recv peer ty =>
        cases ty with
        | bool => exact ⟨.bool false, _, rfl⟩
        | unit => exact ⟨.unit, _, rfl⟩
      | _ => exact ⟨.unit, _, rfl⟩
    obtain ⟨v, port, h⟩ := answer
    exact ⟨[⟨⟨previous, previous⟩, q, .ok v⟩], by simp [collect, guard, h]⟩

/-- Reference behavior with an arbitrary future sequence of polls. -/
def Cursor.resume (s : Cursor) (tail : List Poll) : Option (List Call) :=
  (collect s.previous s.pending tail).map (s.reversed.reverse ++ ·)

def Cursor.read (s : Cursor) (decode : α → Except String Poll) (rows : List α)
    (tail : List Poll) : Option (List Call) := do
  let ps ← rows.mapM fun x => (decode x).toOption
  s.resume (ps ++ tail)

def Viable (s : Cursor) (decode : α → Except String Poll) (rows : List α) : Prop :=
  ∃ tail, (s.read decode rows tail).isSome

private theorem viable_nil (s : Cursor) (decode : α → Except String Poll) :
    Viable s decode [] := by
  simpa [Viable, Cursor.read, Cursor.resume, CanFinish] using canFinish_nil s.previous s.pending

private theorem step_resume (s : Cursor) (p : Poll) (ps : List Poll) :
    s.resume (p :: ps) = (s.step p).toOption.bind (·.resume ps) := by
  by_cases a : p.window.first < s.previous
  · simp [Cursor.step, Cursor.resume, collect, a, Nat.not_le.mpr a, guard, failure, Except.toOption]
  by_cases b : p.window.last < p.window.first
  · simp [Cursor.step, Cursor.resume, collect, a, b, Nat.not_le.mpr b, guard, failure, Except.toOption]
  have time := And.intro (Nat.le_of_not_lt a) (Nat.le_of_not_lt b)
  cases h : s.pending
  case' none => simp [Cursor.step, Cursor.resume, collect, a, b, time, guard, h]
  case' some pair =>
    obtain ⟨q, t⟩ := pair
    by_cases same : q = p.request <;>
      simp [Cursor.step, Cursor.resume, collect, a, b, time, guard, h, same, Except.toOption]
  all_goals
    cases ans : p.answer <;> simp [Cursor.step.reply, ans, Except.toOption]
    rename_i v
    cases p.request.answer v <;> simp
    cases collect p.window.last none ps <;> simp

private theorem read_cons (s : Cursor) (decode : α → Except String Poll) (x : α) (xs : List α)
    (tail : List Poll) :
    s.read decode (x :: xs) tail = (do
      let p ← (decode x).toOption
      let next ← (s.step p).toOption
      next.read decode xs tail) := by
  simp [Cursor.read]
  cases xs.mapM (fun y => (decode y).toOption) <;> simp
  cases (decode x).toOption <;> simp [step_resume]

/-- A successful scan preserves every future call sequence. A failure
    identifies the first prefix that no further polls can complete. -/
theorem scan_spec (decode : α → Except String Poll) (s : Cursor) (offset : Nat) (rows : List α) :
    match scan decode s offset rows with
    | .ok final => ∀ tail, s.read decode rows tail = final.resume tail
    | .error (atRow, _) =>
      (∀ tail, s.read decode rows tail = none) ∧
      ∃ k, atRow = offset + k ∧ k < rows.length ∧
        Viable s decode (rows.take k) ∧ ¬ Viable s decode (rows.take (k + 1)) := by
  induction rows generalizing s offset with
  | nil => intro tail; simp [Cursor.read]
  | cons x xs ih =>
    rw [scan]
    cases row : decode x with
    | error why =>
      refine ⟨?_, 0, rfl, Nat.succ_pos _, viable_nil .., ?_⟩ <;>
        simp [Viable, read_cons, row, Except.toOption]
    | ok p =>
      dsimp only
      cases step : s.step p with
      | error why =>
        refine ⟨?_, 0, rfl, Nat.succ_pos _, viable_nil .., ?_⟩ <;>
          simp [Viable, read_cons, row, step, Except.toOption]
      | ok next =>
        have advance (ys : List α) (tail : List Poll) :
            s.read decode (x :: ys) tail = next.read decode ys tail := by
          simp [read_cons, row, step, Except.toOption]
        specialize ih next (offset + 1)
        dsimp only
        cases rest : scan decode next (offset + 1) xs with
        | ok final =>
          rw [rest] at ih
          exact fun tail => (advance xs tail).trans (ih tail)
        | error err =>
          obtain ⟨pos, why⟩ := err
          rw [rest] at ih
          obtain ⟨reject, k, eq, bound, before, after⟩ := ih
          refine ⟨fun tail => (advance xs tail).trans (reject tail), k+1, by omega,
            Nat.succ_lt_succ bound, ?_, ?_⟩
          · simpa [Viable, advance] using before
          · simpa [Viable, advance] using after

def Cursor.finish (s : Cursor) : Except (Request × Nat) (List Call) :=
  match s.pending with
  | some openRequest => .error openRequest
  | none => .ok s.reversed.reverse

/-- Erasing diagnostics gives exactly decoding followed by collection. -/
theorem scan_collect (decode : α → Except String Poll) (previous : Nat) (pending : Pending)
    (rows : List α) :
    (scan decode ⟨previous, pending, []⟩ 0 rows).toOption.bind (·.finish.toOption) =
      (rows.mapM fun x => (decode x).toOption).bind (collect previous pending) := by
  have spec := scan_spec decode ⟨previous, pending, []⟩ 0 rows
  cases run : scan decode ⟨previous, pending, []⟩ 0 rows with
  | ok final =>
    rw [run] at spec
    have h := spec []
    cases done : final.pending <;>
      simpa [Cursor.read, Cursor.resume, Cursor.finish, collect, Except.toOption, done] using h.symm
  | error err =>
    obtain ⟨k, why⟩ := err
    rw [run] at spec
    simpa [Cursor.read, Cursor.resume, Except.toOption] using (spec.1 []).symm

def inspectPrefix (previous : Nat) (pending : Pending) (ps : List Poll) :
    Except (Nat × PollFault) Pending :=
  (scan .ok ⟨previous, pending, []⟩ 0 ps).map (·.pending)

/-- The local prefix property also applies to already decoded polls. -/
theorem inspectPrefix_spec (previous : Nat) (pending : Pending) (ps : List Poll) :
    match inspectPrefix previous pending ps with
    | .error (k, _) =>
      k < ps.length ∧ CanFinish previous pending (ps.take k) ∧
        ¬ CanFinish previous pending (ps.take (k + 1))
    | .ok next =>
      CanFinish previous pending ps ∧ (collect previous pending ps).isSome = next.isNone := by
  have decoded (xs : List Poll) : xs.mapM (fun x => some x) = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have spec := scan_spec (α := Poll) .ok ⟨previous, pending, []⟩ 0 ps
  rw [inspectPrefix]
  cases run : scan (α := Poll) .ok ⟨previous, pending, []⟩ 0 ps with
  | error err =>
    obtain ⟨k, why⟩ := err
    rw [run] at spec
    obtain ⟨_, i, rfl, bound, before, after⟩ := spec
    simpa [Viable, Cursor.read, Cursor.resume, CanFinish, Except.map, Except.toOption, decoded]
      using And.intro bound (And.intro before after)
  | ok final =>
    rw [run] at spec
    obtain ⟨tail, good⟩ := canFinish_nil final.previous final.pending
    simp only [List.nil_append] at good
    refine ⟨⟨tail, ?_⟩, ?_⟩
    · have h := congrArg Option.isSome (spec tail)
      simpa [Cursor.read, Cursor.resume, good, Except.toOption, decoded] using h
    · have h := congrArg Option.isSome (spec [])
      cases done : final.pending <;>
        simpa [Cursor.read, Cursor.resume, collect, Except.toOption, decoded, done] using h

private def nextAction (start : Endpoint) : Option Action :=
  match start.program with
  | .seq a _ => some a
  | .receive .. => some (.recv .bool)
  | .pure _ => none

def replayCalls (start : Endpoint) : List Call → Option Endpoint
  | [] => some start
  | c :: cs => do
    let action ← nextAction start
    guard (c.action = action)
    let next ← tick start c.port
    replayCalls next cs

/-- Ports supply the wire values. Source actions distinguish close from
    release and identify the particular resource that changes hands. -/
def Call.label (c : Call) := (c.action, c.port)

def projectCalls (start : Endpoint) : List Port → Option (List (Action × Port))
  | [] => some []
  | p :: ps => do
    let a ← nextAction start
    let next ← tick start p
    return (a, p) :: (← projectCalls next ps)

private theorem project_replay {s f : Endpoint} {ps : List Port}
    (run : replayPorts s ps = some f) :
    ∃ expected, projectCalls s ps = some expected ∧ ∀ cs : List Call,
      cs.map Call.label = expected ↔ cs.map Call.port = ps ∧ replayCalls s cs = some f := by
  induction ps generalizing s with
  | nil =>
    simp [replayPorts] at run
    refine ⟨[], rfl, ?_⟩
    intro cs
    cases cs <;> simp [replayCalls, run]
  | cons p ps ih =>
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨a, act⟩ : ∃ a, nextAction s = some a := by
      cases h : s.program <;> simp [nextAction, h]
      simp [tick, h] at step
    obtain ⟨labels, projected, exactTail⟩ := ih rest
    refine ⟨(a, p) :: labels, by simp [projectCalls, act, step, projected], ?_⟩
    intro cs
    cases cs with
    | nil => simp
    | cons c cs =>
      by_cases hp : c.port = p <;> by_cases ha : c.action = a <;>
        simp [Call.label, replayCalls, act, step, guard, hp, ha, exactTail, Option.bind_eq_some_iff]

/-- Each role in a linked run has an expected call sequence independent
    of the recording. Equality checks both its ports and its actions. -/
theorem projectCalls_iff {s f : Network n} {word : List Event} (run : Run s word f) (r : Fin n) :
    ∃ expected, projectCalls (s r) (ports r word) = some expected ∧ ∀ cs : List Call,
      cs.map Call.label = expected ↔
        cs.map Call.port = ports r word ∧ replayCalls (s r) cs = some (f r) :=
  project_replay ((follow_ports ..).symm.trans (((compose_iff ..).mp run).2 r))

def commonLength [DecidableEq α] : List α → List α → Nat
  | x :: xs, y :: ys => if x = y then commonLength xs ys + 1 else 0
  | _, _ => 0

/-- Equal calls at distinct positions still count separately. Exhaustion
    of just one list is itself a disagreement at the next position. -/
theorem first_difference [DecidableEq α] {xs ys : List α} (diff : xs ≠ ys) :
    let k := commonLength xs ys
    xs.take k = ys.take k ∧ xs[k]? ≠ ys[k]? := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [commonLength]
  | cons x xs ih =>
    cases ys with
    | nil => simp [commonLength]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simpa [commonLength] using ih (ys := ys) (by simpa using diff)
      · simp [commonLength, h]

structure Record where
  result : Value
  calls : List Call

def Faithful {n : Nat} (s f : Network n) (word : List Event) (log : Nat → Record) : Prop :=
  ∀ r : Fin n, ((log r).calls.map Call.port = ports r word) ∧
    replayCalls (s r) (log r).calls = some (f r) ∧ (f r).program = .pure (log r).result

def windows (log : Nat → Record) : CallWindow.Rows := fun r => (log r).calls.map Call.window

def check {n : Nat} (s f : Network n) (word : List Event) (log : Nat → Record) : Bool :=
  decide (∀ r : Fin n, ((log r).calls.map Call.port = ports r word) ∧
    replayCalls (s r) (log r).calls = some (f r) ∧ (f r).program = .pure (log r).result) &&
  CallWindow.accepts n (fun i : Fin word.length => word[i]) (windows log)

def Explains {n : Nat} (s f : Network n) (word : List Event) (log : Nat → Record) : Prop :=
  let event := fun i : Fin word.length => word[i]
  Faithful s f word log ∧
      ∃ clock point, CallWindow.Binds n event (windows log) clock ∧
        CallWindow.Serial n event clock ∧ CallWindow.Fits event clock point ∧
        Run s ((CallWindow.ordered point).map event) f

/-- The checker characterizes returning executions of the linked source for
    the observations it reads. A clock need not be supplied in the log. -/
theorem check_iff {s f : Network n} {word : List Event} (ref : Run s word f) (log : Nat → Record) :
    check s f word log = true ↔ Explains s f word log := by
  unfold Explains
  have same : (List.finRange word.length).map (fun i => word[i]) = word := by
    apply List.ext_getElem <;> simp
  rw [check, Bool.and_eq_true, decide_eq_true_eq, CallWindow.accepts_iff _ _ (same ▸ ref)]
  rfl

/-- Matching local ports give exactly one row per participating occurrence. -/
theorem faithful_binds {s f : Network n} {word : List Event} {log : Nat → Record}
    (faithful : Faithful s f word log) :
    let event := fun i : Fin word.length => word[i]
    CallWindow.Binds n event (windows log) (CallWindow.recover event (windows log)) := by
  let event := fun i : Fin word.length => word[i]
  have same : (List.finRange word.length).map event = word := by
    apply List.ext_getElem <;> simp [event]
  apply CallWindow.recover_binds
  intro r
  calc
    _ = (ports r ((List.finRange word.length).map event)).length := by
      rw [ports, List.length_filterMap_eq_countP, List.countP_map, List.countP_eq_length_filter]
      rfl
    _ = (windows log r).length := by rw [same, ← (faithful r).1]; simp [windows]

/-- After local checks, finding no gap is equivalent to the existence of
    a timed source execution, over all choices of binding and schedule. -/
theorem noGap_iff {s f : Network n} {word : List Event} {log : Nat → Record}
    (ref : Run s word f) (faithful : Faithful s f word log)
    (serial : CallWindow.Serialized n (windows log)) :
    let event := fun i : Fin word.length => word[i]
    CallWindow.firstGap event (CallWindow.recover event (windows log)) = none ↔
      Explains s f word log := by
  intro event
  rw [← check_iff ref, check, CallWindow.accepts]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  change _ ↔ Faithful s f word log ∧ (CallWindow.Binds n event (windows log)
    (CallWindow.recover event (windows log)) ∧ CallWindow.Serialized n (windows log)) ∧ _
  rw [and_iff_right faithful, and_iff_right (And.intro (faithful_binds faithful) serial)]
  simp [CallWindow.firstGap, List.find?_eq_none, event]

open Lean (Json)

private def value : Json → Except String Value
  | .null => return .unit
  | .bool b => return .bool b
  | _ => throw "expected a Unit or Boolean value"

private def request (names : List String) : Json → Except String Request
  | .arr #[.str "send", .str peer, v] => do return .send (← role peer) (← value v)
  | .arr #[.str "recv", .str peer, .str "Bool"] => do return .recv (← role peer) .bool
  | .arr #[.str "recv", .str peer, .str "Unit"] => do return .recv (← role peer) .unit
  | .arr #[.str "close"] => return .close
  | .arr #[.str "release", .str "buffer", id] => do return .release ⟨.buffer, ← id.getNat?⟩
  | .arr #[.str "release", .str "fd", id] => do return .release ⟨.fd, ← id.getNat?⟩
  | _ => throw "unknown host request"
where
  role (s : String) : Except String Nat :=
    if s ∈ names then return names.idxOf s else throw s!"unknown peer {s}"

private def answer : Json → Except String Answer
  | .arr #[.str "wouldBlock"] => return .wouldBlock
  | .arr #[.str "errMore"] => return .errMore
  | .arr #[.str "ok", v] => return .ok (← value v)
  | _ => throw "expected a successful reply or an I/O control"

private def field (raw : Json) (key : String) (parse : Json → Except String α) :
    Except String α := do
  let v ← raw.getObjVal? key
  (parse v).mapError fun why => s!"{key}: {why}"

private def readPoll (names : List String) (raw : Json) : Except String Poll := do
  return ⟨⟨← field raw "enter" Json.getNat?, ← field raw "leave" Json.getNat?⟩,
    ← request names (← raw.getObjVal? "request"), ← answer (← raw.getObjVal? "reply")⟩

private def showValue : Value → String
  | .unit => "null"
  | .bool b => toString b

private def showRequest (names : List String) : Request → String
  | .send peer v => s!"send {showValue v} to {names[peer]?.getD "?"}"
  | .recv peer ty => s!"receive {if ty = .bool then "Bool" else "Unit"} from {names[peer]?.getD "?"}"
  | .close => "close"
  | .release ⟨.buffer, i⟩ => s!"release buffer {i}"
  | .release ⟨.fd, i⟩ => s!"release fd {i}"

private def showFault (names : List String) : PollFault → String
  | .invalid reason => reason
  | .overlap entry previous => s!"entry {entry} precedes previous return {previous}"
  | .reversed entry leave => s!"return {leave} precedes entry {entry}"
  | .changed expected actual =>
    s!"expected retry of {showRequest names expected}, got {showRequest names actual}"
  | .reply q v =>
    let expected := match q with
      | .recv _ .bool => "Bool"
      | _ => "null"
    s!"expected {expected} reply to {showRequest names q}, got {showValue v}"

private def readRole (names : List String) (id : String × String) (raw : Json) :
    Except String Record := do
  let role ← field raw "role" Json.getStr?
  unless role = id.1 do throw s!"recorded role is {role}"
  unless (← field raw "source_sha256" Json.getStr?) = id.2 do
    throw "installed source digest differs"
  let rows ← field raw "polls" Json.getArr?
  let final ← (scan (readPoll names) ⟨0, none, []⟩ 0 rows.toList).mapError fun (k, why) =>
    s!"poll {k+1}: {showFault names why}"
  let calls ← final.finish.mapError fun (q, t) =>
    s!"after poll {rows.size}: {showRequest names q} pending since mark {t}"
  return ⟨← field raw "result" value, calls⟩

def roomInputs (n : Nat) (ids : List (String × String)) (raw : Json) : Except String (List Json) := do
  unless (← raw.getObjValAs? String "format") = "koto/calls/1" do throw "expected koto/calls/1"
  let rooms ← (← raw.getObjVal? "rooms").getArr?
  unless ids.length = n ∧ rooms.size > 0 do throw "expected a nonempty collection of linked rooms"
  return rooms.toList

def readRoom (ids : List (String × String)) (raw : Json) : Except String (Array Record) := do
  let roles ← raw.getArr?
  unless roles.size = ids.length do throw s!"expected {ids.length} roles"
  let names := ids.map Prod.fst
  let records ← (ids.zip roles.toList).mapM fun (id, row) =>
    (readRole names id row).mapError fun why => s!"{id.1}: {why}"
  return records.toArray

private def recordAt (rows : Array Record) (r : Nat) := rows[r]?.getD ⟨.unit, []⟩

private def showCall (names : List String) : Option (Action × Port) → String
  | none => "end of calls"
  | some (.close, _) => showRequest names .close
  | some (.release owner, _) => showRequest names (.release owner)
  | some (_, .send peer v) => showRequest names (.send peer v)
  | some (_, .recv peer v) => s!"receive {showValue v} from {names[peer]?.getD "?"}"
  | some (_, .localAction) => "invalid local action"

private def mismatch {n : Nat} (s f : Network n) (word : List Event)
    (ids : List (String × String)) (rows : Array Record) : String := Id.run do
  let log := recordAt rows
  let names := ids.map Prod.fst
  for r in List.finRange n do
    let name := names[r.val]?.getD "?"
    let some expected := projectCalls (s r) (ports r word)
      | return s!"{name}: source projection failed"
    let actual := (log r).calls.map Call.label
    if expected != actual then
      let k := commonLength expected actual
      return s!"{name}: call {k+1}: expected {showCall names expected[k]?}, got {showCall names actual[k]?}"
    let .pure v := (f r).program | return s!"{name}: source did not return"
    if v != (log r).result then
      return s!"{name}: expected return {showValue v}, got {showValue (log r).result}"
  let event := fun i : Fin word.length => word[i]
  let clock := CallWindow.recover event (windows log)
  if let some i := CallWindow.firstGap event clock then
    if let .wire tx rx _ := event i then
      let call := fun r => s!"{names[r]?.getD "?"} call {CallWindow.slot event r i + 1}"
      let send := s!"{call tx} (send)"
      let recv := s!"{call rx} (receive)"
      let a := clock tx i
      let b := clock rx i
      let (early, leave, late, enter) := if a.last < b.first then
        (send, a.last, recv, b.first) else (recv, b.last, send, a.first)
      return s!"occurrence {i.val + 1}: {early} returned at {leave} before {late} entered at {enter}"
  return "local call order disagrees with the source"

private def checkRooms {n : Nat} (s f : Network n) (word : List Event)
    (ids : List (String × String)) (number : Nat) : List Json → Except String Nat
  | [] => .ok number
  | raw :: rest =>
    match readRoom ids raw with
    | .error reason => .error s!"room {number}: {reason}"
    | .ok rows =>
      if check s f word (recordAt rows) then checkRooms s f word ids (number + 1) rest
      else .error s!"room {number}: {mismatch s f word ids rows}"

def readRooms {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (raw : Json) : Except String Nat :=
  (roomInputs n ids raw).bind (checkRooms s f word ids 0)

def ExplainedRoom {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (raw : Json) : Prop :=
  ∃ rows, readRoom ids raw = .ok rows ∧ Explains s f word (recordAt rows)

private theorem checkRooms_iff {s f : Network n} {word : List Event} (ref : Run s word f)
    (ids : List (String × String)) (inputs : List Json) (number count : Nat) :
    checkRooms s f word ids number inputs = .ok count ↔
      number + inputs.length = count ∧ ∀ raw ∈ inputs, ExplainedRoom s f word ids raw := by
  induction inputs generalizing number with
  | nil => simp [checkRooms]
  | cons raw rest ih =>
    cases read : readRoom ids raw with
    | error e => simp [checkRooms, read, ExplainedRoom]
    | ok rows =>
      cases pass : check s f word (recordAt rows) with
      | false =>
        have reject : ¬ Explains s f word (recordAt rows) := fun h => by
          simpa [pass] using (check_iff ref _).mpr h
        simp [checkRooms, read, pass, ExplainedRoom, reject]
      | true =>
        have good := (check_iff ref _).mp pass
        simp [checkRooms, read, pass, ih, ExplainedRoom, good, Nat.add_right_comm] <;> omega

/-- Acceptance of the parsed file accounts for every supplied room. -/
theorem readRooms_iff {s f : Network n} {word : List Event} (ref : Run s word f)
    (ids : List (String × String)) (raw : Json) (count : Nat) :
    readRooms s f word ids raw = .ok count ↔ ∃ rooms, roomInputs n ids raw = .ok rooms ∧
      rooms.length = count ∧ ∀ room ∈ rooms, ExplainedRoom s f word ids room := by
  cases parsed : roomInputs n ids raw with
  | error e => simp [readRooms, parsed, Except.bind]
  | ok rooms => simp [readRooms, parsed, Except.bind, checkRooms_iff ref]

def readText {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (text : String) : Except String Nat :=
  (ReplayJSON.parse text).bind (readRooms s f word ids)

def replay {n : Nat} (s f : Network n) (word : List Event) (ids : List (String × String))
    (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "supply one host call history"
  let rooms ← IO.ofExcept (readText s f word ids (← IO.FS.readFile path))
  IO.println s!"verified host calls for {rooms} rooms"
  return 0

end Koto.Link.CallHistory
