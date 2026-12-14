import Proof.PortRounds
import Proof.PortCustody

/-! Can play continue while the owner settles outstanding requests?
    Compare two schedules for the same match, with the same releases.
    In one the players wait. In the other they take an arbitrary head start.
    At a fixed cut, `loan_iff` gives the first round in which a new loan
    can prevent a formerly legal choice. -/
namespace Koto.Port.Cut
open Lifetime.Causal

-- Moving the worker or retiring a request cannot invalidate an old success.
private structure Later (a b : Cursor) : Prop where
  rest : b.rest = a.rest
  data : b.data = a.data
  held : b.held = a.held
  retired : b.ledger.retired = a.ledger.retired
  live : b.ledger.live ⊆ a.ledger.live

private theorem give {a b a' : Cursor} {l : Lifetime.Loans} {r : Sequence.Resource}
    (h : Later a b) (ok : relinquish l a r = some a') :
    ∃ b', relinquish l b r = some b' ∧ Later a' b' := by
  have clear (ha : Lifetime.Clear l a.ledger r) : Lifetime.Clear l b.ledger r :=
    fun q mem => ha q (h.live mem)
  simp [relinquish, guard, Lifetime.advance, failure] at ok
  split at ok <;> simp_all only [Option.bind_none, reduceCtorEq, Option.bind_some]
  all_goals
    simp [relinquish, guard, Lifetime.advance, failure, h.retired, h.held]
    grind [Later]

private theorem keep {a b a' : Cursor} {l : Lifetime.Loans} {v : Option Nat}
    (h : Later a b) (ok : poll l a true v = some a') :
    ∃ b', poll l b true v = some b' ∧ Later a' b' := by
  cases op : a.rest with
  | nil => simp [poll,op] at ok
  | cons k tail =>
    have next : Later {a with rest := tail} {b with rest := tail} :=
      ⟨rfl,h.data,h.held,h.retired,h.live⟩
    cases k <;> cases v <;>
      simp [poll, h.rest, op, calls, guard, failure, h.data, h.held, h.retired] at ok ⊢
    all_goals first | simpa only [h.data, h.held] using give next ok | grind [Later]

private theorem cursor_step {u d : Cursor} {l : Lifetime.Loans} {v : Option Nat}
    (p : poll l u true v = some d) : d.worker = u.worker ∧ d.rest = u.rest.tail := by
  cases op : u.rest with
  | nil => simp [poll,op] at p
  | cons k tail =>
    cases k <;> cases v <;>
      simp [poll, op, calls, guard, failure, relinquish, Lifetime.advance] at p ⊢ <;> grind

private theorem extend {a b : Cursor} (h : Later a b) (l : Lifetime.Loans) (es : List Entry) :
    (window l a.worker a es).1 ≤ (window l b.worker b es).1 := by
  induction es generalizing a b with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [window,advance,ite_true]
    cases ok : poll l a true e.2 with
    | none => exact Nat.zero_le _
    | some a' =>
      obtain ⟨b',yes,after⟩ := keep h ok
      simp only [yes]
      simpa only [(cursor_step ok).1, (cursor_step yes).1] using Nat.add_le_add_right (ih after) 1

def noAdmission : Event → Prop
  | .host (.admit _) => False
  | _ => True

def success : Event → Option (Option Nat)
  | .poll _ true v => some v
  | _ => none

private theorem neutral {l : Lifetime.Loans} {a b : Cursor} {e : Event}
    (ok : advance l a e = some b) (safe : noAdmission e) (other : success e = none) :
    Later a b := by
  cases e with
  | move w owner =>
    simp [advance] at ok
    grind [Later]
  | poll w yes v =>
    cases yes
    · cases op : a.rest with
      | nil => simp [advance, poll, op] at ok
      | cons k tail =>
        simp [advance, poll, op, guard, failure] at ok
        grind [Later]
    · contradiction
  | host e =>
    cases e <;> simp [noAdmission, advance, Lifetime.advance, failure] at safe ok
    all_goals try grind [Later]
    rename_i key more
    cases more <;> simp [Lifetime.State.complete] at ok
    all_goals grind [Later]

/-- Compare the same local suffix across an actual recorded segment.
    Remove exactly the committed entries. Poll stalls and worker changes
    consume none. Settlements can expose more of the remaining suffix. -/
theorem head_start {l : Lifetime.Loans} {a b : Cursor} {log : List Event}
    (ran : run l a log = some b) (safe : ∀ e ∈ log, noAdmission e)
    {played : List Entry} (matchLog : log.filterMap success = played.map Prod.snd)
    (rest : List Entry) :
    (window l a.worker a (played ++ rest)).1 ≤
      played.length + (window l b.worker b rest).1 := by
  induction log generalizing a played with
  | nil =>
    simp [run] at ran
    simp at matchLog
    simp [ran,matchLog]
  | cons e log ih =>
    simp only [run,Option.bind_eq_some_iff] at ran
    obtain ⟨m,step,runs⟩ := ran
    simp only [List.forall_mem_cons] at safe
    cases event : success e with
    | none =>
      have future := extend (neutral step safe.1 event) l (played ++ rest)
      exact Nat.le_trans future (ih runs safe.2 (played := played) (by simpa [event] using matchLog))
    | some v =>
      cases played with
      | nil => simp [event] at matchLog
      | cons p ps =>
        simp [event] at matchLog
        have got : poll l a true p.2 = some m := by
          cases e with
          | poll w ok u =>
            cases ok <;> simp [success] at event
            simp [advance] at step
            rw [← matchLog.1, ← event]
            exact step.2
          | _ => contradiction
        simpa [window, advance, got, (cursor_step got).1, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using Nat.succ_le_succ (ih runs safe.2 matchLog.2)

private theorem relax {g : Graph} {a b : List Nat} {k x y}
    (le : Below (counts a) (counts b)) (run : Rounds g a k x y) :
    Rounds g b k x y := by
  induction run with
  | nil => exact .nil
  | cons step _ ih =>
    refine .cons (fun i => ?_) ih
    rcases step i with idle | ⟨inc,free,ready⟩
    · exact .inl idle
    · exact .inr ⟨inc,Nat.lt_of_lt_of_le free (le i),ready⟩

private theorem follow {g : Graph} {limits : List Nat} {x y z k n}
    (a : Rounds g limits k x y) (b : Rounds g limits n y z) :
    Rounds g limits (n+k) x z := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

private theorem prefix_rounds {g : Graph} {us : List Nat} {x : Counts Nat}
    {rs : List (List Nat)} (ok : checkRounds g us x rs) (n : Nat) :
    Rounds g us n x (finish x (rs.take n)) := by
  induction n generalizing rs x with
  | zero => exact .nil
  | succ n ih =>
    cases rs with
    | nil => exact .cons (fun _ => .inl rfl) (by simpa using ih ok)
    | cons r rs =>
      simp only [checkRounds,Bool.and_eq_true,beq_iff_eq] at ok
      exact .cons (parallel (show r ⊆ ready g us x by rw [ok.1.2]; exact List.Subset.refl _))
        (ih ok.2)

/-- Starting early or waiting until settlement leads to identical final
    positions. Each early round can save at most one subsequent round. -/
theorem replan {g : Graph} {old updated : List Nat} {x y : Counts Nat} {k waited resumed}
    (start : Below x (counts old)) (larger : Below (counts old) (counts updated))
    (early : Rounds g old k x y) (wait : checkRounds g updated x waited)
    (resume : checkRounds g updated y resumed) :
    finish y resumed = finish x waited ∧
      resumed.length ≤ waited.length ∧ waited.length ≤ resumed.length + k := by
  have xy := (early.bounds start).1
  have byWaiting := (optimal wait).1
  have byMoving := follow (relax larger early) (optimal resume).1
  have lower := dominates resume xy byWaiting
  have upper := (optimal wait).2.2 _ _ byMoving
  have bound := (optimal resume).2.2 _ _ (prefix_rounds resume waited.length)
  have same : finish y resumed = finish x waited := by
    funext i
    exact Nat.le_antisymm (upper.2.1 i) (Nat.le_trans (lower i) (bound.2.1 i))
  have lower' : finish y (resumed.take waited.length) = finish y resumed := by
    funext i
    exact Nat.le_antisymm (bound.2.1 i) (by rw [same]; exact lower i)
  refine ⟨same,?_,upper.2.2 same⟩
  exact bound.2.2 lower'

private def reply (r : Reply) : Option (Option Nat) := if r.1 then some r.2 else none

private theorem replies {es ms rs} (h : agrees es ms rs) :
    (commits ms rs).map Prod.snd = rs.filterMap reply := by
  induction rs generalizing ms es with
  | nil => simp [commits]
  | cons r rs ih =>
    cases ms with
    | nil => cases es <;> simp [agrees] at h
    | cons m ms =>
      cases es with
      | nil => simp [agrees] at h
      | cons e es =>
        obtain ⟨ok,v⟩ := r
        cases ok <;> simp [agrees] at h <;> simpa [commits, reply] using ih h.2

private theorem values {a : Row} {p n word} (h : a.aligned p n word) :
    a.entries.map Prod.snd = a.service.log.filterMap success := by
  simp only [Row.aligned,Bool.and_eq_true] at h
  rw [Row.entries, replies h.2]
  suffices ∀ log, (attempts log).filterMap reply = log.filterMap success from this _
  intro log
  induction log with
  | nil => rfl
  | cons e es ih =>
    unfold attempts at *
    cases e with
    | poll _ ok _ => cases ok <;> simp [List.filterMap_cons,success,reply,ih]
    | _ => simp [List.filterMap_cons,success,ih]

/-- The two independent history checks fix the word and budget. At handoff
    also check that the original owner has only extended its event log. -/
def Continues (a b : Row) : Prop :=
  a.service.loans = b.service.loans ∧
  ∃ log, b.service.log = a.service.log ++ log ∧ ∀ e ∈ log, noAdmission e

private def limit (a : Row) (word : List Entry) :=
  let s := a.service
  a.entries.length + (window s.loans s.final.worker s.final (word.drop a.entries.length)).1

private theorem local_growth {a b : Row} {p n word} (before : a.aligned p n word)
    (after : b.aligned p n word) (history : Continues a b) :
    limit a word ≤ limit b word := by
  obtain ⟨same,log,eq,safe⟩ := history
  have payloads := values after
  rw [eq, List.filterMap_append, ← values before] at payloads
  have len := congrArg List.length payloads
  simp only [List.length_map, List.length_append] at len
  obtain ⟨played,did⟩ := List.prefix_of_prefix_length_le
    (role_prefix before).1 (role_prefix after).1 (by omega)
  obtain ⟨left,all⟩ := (role_prefix after).1
  rw [← did, List.map_append] at payloads
  have initial : b.service.initial = a.service.initial := by
    simp only [Row.aligned, Bool.and_eq_true, beq_iff_eq] at before after
    exact after.1.1.trans before.1.1.symm
  have ran := b.service.observed
  rw [initial, ← same, eq, Port.append, a.service.observed] at ran
  have step := head_start (l := a.service.loans) (a := a.service.final) (b := b.service.final)
    (log := log) (played := played) ran safe (List.append_cancel_left payloads.symm) left
  dsimp only [limit]
  rw [← all, List.drop_left, ← did, List.append_assoc, List.drop_left, List.length_append, ← same]
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left step _

private theorem at_role {ps bs vs ts n} {rows : List Row} {i : Nat} {a : Row} (h : aligned ps bs vs ts n rows)
    (row : rows[i]? = some a) : ∃ p, ps[i]? = some p ∧ a.aligned p n (expected bs vs ts i) := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp row
  have hp : i < ps.length := by rw [h.1.1.1]; exact hi
  refine ⟨ps[i],List.getElem?_eq_getElem hp,h.2 ((rows[i],ps[i]),i) ?_⟩
  apply List.mem_iff_getElem?.mpr
  refine ⟨i,?_⟩
  have hz : i < (rows.zip ps).length := by rw [List.length_zip]; omega
  simp [List.getElem?_eq_getElem hz]

theorem limits_grow {ps bs vs ts n xs ys}
    (before : aligned ps bs vs ts n xs) (after : aligned ps bs vs ts n ys)
    (history : ∀ (i : Nat) (a : Row), xs[i]? = some a → ∃ b, ys[i]? = some b ∧ Continues a b) :
    Below (counts (limitsFor bs vs ts xs)) (counts (limitsFor bs vs ts ys)) := by
  intro i
  cases ha : xs[i]? with
  | none => simp [counts,limitsFor,windows,ha]
  | some a =>
    obtain ⟨b,hb,update⟩ := history i a ha
    obtain ⟨p,hp,first⟩ := at_role before ha
    obtain ⟨q,hq,second⟩ := at_role after hb
    have : q = p := Option.some.inj (hq.symm.trans hp)
    subst q
    simpa [counts,limitsFor,windows,ha,hb,limit] using local_growth first second update

/-- Both cuts come from a linked match. Compare a full recheck after the
    change with one from the original positions using the new limits. -/
theorem reschedule {ps bs vs ts n xs ys k waited resumed}
    (before : aligned ps bs vs ts n xs) (after : aligned ps bs vs ts n ys)
    (history : ∀ (i : Nat) (a : Row), xs[i]? = some a → ∃ b, ys[i]? = some b ∧ Continues a b)
    (early : Rounds (graph bs) (limitsFor bs vs ts xs) k
      (counts (positions xs)) (counts (positions ys)))
    (wait : checkRounds (graph bs) (limitsFor bs vs ts ys) (counts (positions xs)) waited)
    (resume : checkRounds (graph bs) (limitsFor bs vs ts ys) (counts (positions ys)) resumed) :
    finish (counts (positions ys)) resumed = finish (counts (positions xs)) waited ∧
      resumed.length ≤ waited.length ∧ waited.length ≤ resumed.length + k := by
  apply replan _ (limits_grow before after history) early wait resume
  intro i
  cases h : xs[i]? <;> simp [counts,positions,limitsFor,windows,h]

/-- One fresh request on the same frame invalidates the old advice even
    though the program and its position are unchanged. -/
theorem new_loan :
    let r : Sequence.Resource := ⟨.buffer,0⟩
    let q : Lifetime.Key := ⟨7,1⟩
    let l : Lifetime.Loans := fun _ => [r]
    let c : Cursor := { rest := [.delegate r], held := [r] }
    let d : Cursor := { c with ledger := { issued := [q], live := [q] } }
    let es : List Entry := [(⟨"delegate",some 1,1⟩, none)]
    advance l c (.host (.admit q)) = some d ∧ window l 0 c es = (1,[]) ∧
      window l 0 d es = (0,[q]) := by decide

/-- At fixed positions a loan change is acceptable if every old batch
    stays legal after every old prefix, even one that left roles idle. -/
def Preserves (g : Graph) (old changed : List Nat) (x : Counts Nat) : Prop :=
  ∀ {n y z}, Rounds g old n x y → Round g old y z → Round g changed y z

/-- Keep every choice in the first d rounds, even after a prefix
    that left some roles idle. -/
def PreservesThrough (g : Graph) (old changed : List Nat) (x : Counts Nat) (d : Nat) : Prop :=
  ∀ {n y z}, n < d → Rounds g old n x y → Round g old y z → Round g changed y z

private theorem replay_through {g old changed x n y}
    (safe : PreservesThrough g old changed x n) (path : Rounds g old n x y) :
    Rounds g changed n x y := by
  induction path with
  | nil => exact .nil
  | cons step _ ih =>
    exact .cons (safe (Nat.succ_pos _) .nil step)
      (ih fun lt pre next => safe (Nat.succ_lt_succ lt) (.cons step pre) next)

private theorem idle (g limits x n) : Rounds g limits n x x := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons (fun _ => .inl rfl) ih

/-- Test a change against the old schedule and the new local limits.
    Only the windows of changed roles need to be checked. -/
theorem preservesThrough_iff {g old changed x rs}
    (first : checkRounds g old x rs) (valid : Below x (counts changed)) (d : Nat) :
    PreservesThrough g old changed x d ↔ Below (finish x (rs.take d)) (counts changed) := by
  constructor
  · intro safe
    exact ((replay_through safe (prefix_rounds first d)).bounds valid).2
  · intro enough n y z lt path choice i
    rcases choice i with stay | ⟨inc,_,can⟩
    · exact .inl stay
    have last : Rounds g old 1 y z := .cons choice .nil
    have advance := follow (follow path last) (idle g old z (d - (1+n)))
    rw [Nat.sub_add_cancel (by omega)] at advance
    have upper := dominates first (fun _ => Nat.le_refl _) advance i
    exact .inr ⟨inc, by have := enough i; omega, can⟩

private theorem finish_count (x : Counts Nat) (rs : List (List Nat)) (i : Nat) :
    finish x rs i = x i + (rs.filter fun batch => i ∈ batch).length := by
  induction rs generalizing x with
  | nil => rfl
  | cons batch rs ih =>
    change finish (together x batch) rs i = _
    rw [ih]
    by_cases mem : i ∈ batch <;> simp [together,mem] <;> omega

/-- For two reports of the same word at the same positions, comparing
    the number of appearances of each role decides whether all former
    choices survive. A lower local limit may still pass this test. -/
theorem preserves_iff {g old changed x earlier later}
    (first : checkRounds g old x earlier) (second : checkRounds g changed x later)
    (valid : Below x (counts changed)) :
    Preserves g old changed x ↔
      ∀ i : Nat, (earlier.filter fun rs => i ∈ rs).length ≤
        (later.filter fun rs => i ∈ rs).length := by
  constructor
  · intro safe i
    have path := replay_through (fun _ => safe) (optimal first).1
    have le := ((optimal second).2.2 _ _ path).2.1 i
    simpa only [finish_count,Nat.add_le_add_iff_left] using le
  · intro included n y z path choice
    apply (preservesThrough_iff first valid (n+1)).mpr _ (Nat.lt_succ_self _) path choice
    intro i
    have upper := ((optimal first).2.2 _ _ (prefix_rounds first (n+1))).2.1 i
    have bound := ((optimal second).1.bounds valid).2 i
    apply Nat.le_trans upper
    refine Nat.le_trans ?_ bound
    simpa only [finish_count, Nat.add_le_add_iff_left] using included i

/-- Keep the same program and logical ownership. Change only the worker
    and the physical request ledger. A retired slot stays retired. -/
def rebind (a b : Cursor) : Cursor :=
  { a with worker := b.worker, ledger := {b.ledger with retired := a.ledger.retired} }

def gives (r : Sequence.Resource) (ops : List Op) : Prop :=
  .release r ∈ ops ∨ .delegate r ∈ ops

private theorem recheck_step {a a' : Cursor} {l : Lifetime.Loans} {v : Option Nat}
    (ok : poll l a true v = some a') (m : Lifetime.Loans) (b d : Cursor) :
    poll m (rebind a b) true v = some d ↔ d = rebind a' b ∧
      ∀ r, gives r (a.rest.take 1) → Lifetime.Clear m b.ledger r := by
  cases op : a.rest with
  | nil => simp [poll,op] at ok
  | cons k tail =>
    cases k <;> cases v <;>
      simp [rebind, poll, op, calls, guard, failure, relinquish, Lifetime.advance,
        Lifetime.Clear, gives] at ok ⊢ <;> grind

/-- One local window check for the old word under a changed physical ledger. -/
theorem recheck_window {l : Lifetime.Loans} {a : Cursor} {es : List Entry} {k : Nat}
    (fits : k ≤ (window l a.worker a es).1) (m : Lifetime.Loans) (b : Cursor) :
    k ≤ (window m b.worker (rebind a b) es).1 ↔
      ∀ r, gives r (a.rest.take k) → Lifetime.Clear m b.ledger r := by
  induction es generalizing k a with
  | nil =>
    simp only [window, Nat.le_zero] at fits
    simp [fits, gives]
  | cons e es ih =>
    cases k with
    | zero => simp [gives]
    | succ k =>
      simp only [window, advance, ite_true] at fits
      cases ok : poll l a true e.2 with
      | none => simp [ok] at fits
      | some a' =>
        simp only [ok, Nat.succ_le_succ_iff] at fits
        rw [← (cursor_step ok).1] at fits
        have tail := ih fits
        have split : a.rest.take (k+1) = a.rest.take 1 ++ a'.rest.take k := by
          rw [(cursor_step ok).2]
          cases a.rest <;> simp
        rw [split]
        have parts (r : Sequence.Resource) :
            gives r (a.rest.take 1 ++ a'.rest.take k) ↔
              gives r (a.rest.take 1) ∨ gives r (a'.rest.take k) := by
          simp only [gives, List.mem_append]
          grind
        simp only [parts, window, advance, show (rebind a b).worker = b.worker from rfl, ite_true]
        cases changed : poll m (rebind a b) true e.2 with
        | none =>
          constructor
          · exact fun h => False.elim (Nat.not_succ_le_zero _ h)
          · intro all
            have ran := (recheck_step ok m b (rebind a' b)).mpr ⟨rfl,fun r p => all r (.inl p)⟩
            rw [changed] at ran
            contradiction
        | some d =>
          obtain ⟨rfl,head⟩ := (recheck_step ok m b d).mp changed
          rw [Nat.succ_le_succ_iff, tail]
          grind

/-- The local limit for each role after replacing its physical ledger,
    with no changes to the message word or the committed positions. -/
def changedLimits (bs : List Beat) (vs : List (Option Nat)) (ts : List (Nat × Nat))
    (rows : List Row) (m : Nat → Lifetime.Loans) (b : Nat → Cursor) : List Nat :=
  rows.zipIdx.map fun (r,i) =>
    let n := r.entries.length
    let c := rebind r.service.final (b i)
    n + (window (m i) c.worker c ((expected bs vs ts i).drop n)).1

def neededBy (ops : List Op) (rs : List (List Nat)) (i : Nat) (r : Sequence.Resource)
    (d : Nat) : Prop :=
  gives r (ops.take ((rs.take d).filter fun batch => i ∈ batch).length)

/-- All old choices through round d survive exactly when the proposed
    ledger leaves each slot needed by then free of borrowers. -/
theorem admission_iff {bs vs ts rows rs}
    (checked : checkRounds (graph bs) (limitsFor bs vs ts rows) (counts (positions rows)) rs)
    (m : Nat → Lifetime.Loans) (b : Nat → Cursor) (d : Nat) :
    PreservesThrough (graph bs) (limitsFor bs vs ts rows) (changedLimits bs vs ts rows m b)
      (counts (positions rows)) d ↔
    ∀ i row, rows[i]? = some row → ∀ r,
      neededBy row.service.final.rest rs i r d → Lifetime.Clear (m i) (b i).ledger r := by
  have valid : Below (counts (positions rows)) (counts (changedLimits bs vs ts rows m b)) := by
    intro i
    cases h : rows[i]? <;> simp [counts,positions,changedLimits,h]
  rw [preservesThrough_iff checked valid]
  have lo : Below (counts (positions rows)) (counts (limitsFor bs vs ts rows)) := by
    intro i
    cases h : rows[i]? <;> simp [counts,positions,limitsFor,windows,h]
  have upper := ((prefix_rounds checked d).bounds lo).2
  have atRow (i : Nat) (row : Row) (atI : rows[i]? = some row) :
      finish (counts (positions rows)) (rs.take d) i ≤ counts (changedLimits bs vs ts rows m b) i ↔
      ∀ r, neededBy row.service.final.rest rs i r d → Lifetime.Clear (m i) (b i).ledger r := by
    have was := upper i
    simp [finish_count, counts, positions, atI, limitsFor, windows] at was
    simpa [neededBy, finish_count, counts, positions, atI, changedLimits, rebind] using
      recheck_window was (m i) (b i)
  constructor
  · exact fun all i row h => (atRow i row h).mp (all i)
  · intro safe i
    cases h : rows[i]? with
    | some row => exact (atRow i row h).mpr (safe i row h)
    | none => simpa [counts,limitsFor,windows,changedLimits,h] using upper i

/-- It suffices to check absence at the end, or the two prefixes on
    either side of the reported one-based round. Zero encodes absence. -/
theorem first_round {ops rs i r t}
    (checked : if t = 0 then ¬ neededBy ops rs i r rs.length
      else neededBy ops rs i r t ∧ ¬ neededBy ops rs i r (t-1)) (d : Nat) :
    neededBy ops rs i r d ↔ 0 < t ∧ t ≤ d := by
  have mono {j k : Nat} (le : j ≤ k) : neededBy ops rs i r j → neededBy ops rs i r k := by
    have small := (List.take_prefix_take_left (l := rs) le).filter (fun batch => i ∈ batch)
    have inc := List.take_subset_take_left ops small.length_le
    exact fun h => Or.imp (fun p => inc p) (fun p => inc p) h
  split at checked
  · rename_i zero
    simp only [zero, Nat.lt_irrefl, false_and, iff_false]
    intro h
    apply checked
    simpa [neededBy, List.take_of_length_le (Nat.le_max_right d rs.length)] using
      mono (Nat.le_max_left d rs.length) h
  · rename_i nonzero
    constructor
    · intro h
      refine ⟨by omega,?_⟩
      exact Nat.le_of_not_gt fun gt => checked.2 (mono (by omega) h)
    · exact fun le => mono le.2 checked.1

/-- Recompute the condition in the emitted certificate from each row's
    remaining code. Zero in the proof corresponds to an omitted field. -/
def relinquishes (rows : List Row) (rs : List (List Nat)) (h : Holding) (d : Nat) : Bool :=
  let (i,r) := h.site
  let k := ((rs.take d).filter fun batch => i ∈ batch).length
  rows[i]?.any fun row =>
    let ops := row.service.final.rest.take k
    ops.contains (.delegate r) || ops.contains (.release r)

/-- The three premises on the report are checked by the linker. The
    physical owner must ensure that it lends only slots currently held. -/
theorem loan_iff {bs vs ts rows rs flight held} {times : List Nat}
    (checked : checkRounds (graph bs) (limitsFor bs vs ts rows) (counts (positions rows)) rs)
    (inventory : reported rows flight held)
    (fields : held.length = times.length ∧
      (held.zip times).all (fun (h,d) =>
        if d = 0 then !relinquishes rows rs h rs.length
        else relinquishes rows rs h d && !relinquishes rows rs h (d-1)))
    (m : Nat → Lifetime.Loans) (b : Nat → Cursor)
    (owned : ∀ i row, rows[i]? = some row → ∀ q ∈ (b i).ledger.live,
      ∀ r ∈ m i q, r ∈ row.service.final.held) (d : Nat) :
    PreservesThrough (graph bs) (limitsFor bs vs ts rows) (changedLimits bs vs ts rows m b)
      (counts (positions rows)) d ↔
    ∀ p ∈ held.zip times, 0 < p.2 → p.2 ≤ d →
      Lifetime.Clear (m p.1.site.1) (b p.1.site.1).ledger p.1.site.2 := by
  rw [admission_iff checked]
  have sites (i : Nat) (r : Sequence.Resource) :
      (∃ row, rows[i]? = some row ∧ r ∈ row.service.final.held) ↔
      ∃ p ∈ held.zip times, p.1.site = (i,r) := by
    have present := inventory.1.mem_iff (a := (i,r))
    rw [← List.map_fst_zip (Nat.le_of_eq fields.1), List.map_map] at present
    simpa [List.mem_zipIdx_iff_getElem?, Function.comp_def] using present.symm
  have whenNeeded (p) (mem : p ∈ held.zip times) {row}
      (atI : rows[p.1.site.1]? = some row) :
      neededBy row.service.final.rest rs p.1.site.1 p.1.site.2 d ↔ 0 < p.2 ∧ p.2 ≤ d := by
    apply first_round
    have h := List.all_eq_true.mp fields.2 p mem
    split <;> rename_i ht <;> simp [ht, relinquishes, atI, neededBy, gives, or_comm] at h ⊢ <;> exact h
  constructor
  · intro all p mem pos before
    obtain ⟨row,atI,_⟩ := (sites p.1.site.1 p.1.site.2).mpr ⟨p,mem,rfl⟩
    exact all _ row atI _ ((whenNeeded p mem atI).mpr ⟨pos,before⟩)
  · intro free i row atI r need q live loan
    obtain ⟨p,mem,here⟩ := (sites i r).mp ⟨row,atI,owned i row atI q live r loan⟩
    have test := whenNeeded p mem (row := row)
    rw [here] at test
    obtain ⟨pos,before⟩ := (test atI).mp need
    have clear := free p mem pos before
    rw [here] at clear
    exact clear q live loan

#print axioms loan_iff
#print axioms admission_iff
#print axioms first_round
#print axioms preservesThrough_iff
#print axioms recheck_window
#print axioms preserves_iff
#print axioms head_start
#print axioms limits_grow
#print axioms replan
#print axioms reschedule
#print axioms new_loan

end Koto.Port.Cut
