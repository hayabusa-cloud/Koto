import Proof.EndpointRender

/-! Recurring roles. An entry table closes a finite proof under all future
    replies. Only the proof carries keys, arguments and source continuations. -/
namespace Koto.Role
open Sequence (Action Resource)
open Branch (Code)
open EndpointTarget (Row actionTag)

abbrev Bits := List Bool

inductive Expr where
  | lit (v : Bool)
  | slot (i : Nat)
  | ite (test yes no : Expr)

def Expr.eval (env : Bits) : Expr → Bool
  | .lit v => v
  | .slot i => env[i]?.getD false
  | .ite t y n => if t.eval env then y.eval env else n.eval env

def Expr.scoped (width : Nat) : Expr → Bool
  | .lit _ => true
  | .slot i => i < width
  | .ite t y n => t.scoped width && y.scoped width && n.scoped width

inductive Body where
  | recv (rest : Body)
  | send (e : Expr) (rest : Body)
  | bind (e : Expr) (rest : Body)
  | branch (test : Expr) (yes no : Body)
  | become (label : Nat) (args : List Expr)
  | finish

structure Decl where
  width : Nat
  invariant : Expr
  body : Body

structure Key where
  label : Nat
  args : Bits
  deriving DecidableEq

structure Spec where
  decls : List Decl
  word : List Bool -- true sends, false receives
  owned : List Resource
  start : Key

/-- Check both syntactic arms before specializing any entry. -/
def typed (s : Spec) (width : Nat) (word : List Bool) : Body → Bool
  | .recv b => word.head? == some false && typed s (width + 1) word.tail b
  | .send e b => word.head? == some true && e.scoped width && typed s width word.tail b
  | .bind e b => e.scoped width && typed s (width + 1) word b
  | .branch t y n => t.scoped width && typed s width word y && typed s width word n
  | .become i args => word.isEmpty && args.all (Expr.scoped width) &&
      (s.decls[i]?.map Decl.width == some args.length)
  | .finish => word.isEmpty

inductive Plan where
  | send (a : Action) (rest : Plan)
  | receive (yes no : Plan)
  | again (key : Key)
  | done

def expand (rs : List Resource) (env : Bits) : Body → Plan
  | .recv b => .receive (expand rs (env ++ [true]) b) (expand rs (env ++ [false]) b)
  | .send e b => .send (.send (.bool (e.eval env))) (expand rs env b)
  | .bind e b => expand rs (env ++ [e.eval env]) b
  | .branch t y n => if t.eval env then expand rs env y else expand rs env n
  | .become i args => .again ⟨i, args.map (Expr.eval env)⟩
  | .finish => .send .close (rs.foldr (fun r p => .send (.release r) p) .done)

def enter (s : Spec) (k : Key) : Option Plan := do
  let d ← s.decls[k.label]?
  guard (d.width == k.args.length && d.invariant.eval k.args)
  return expand s.owned k.args d.body

/-- Exactly the declared transfers precede recurrence or cleanup. The frame
    survives a back edge. Terminal cleanup releases every binding in order. -/
inductive Follows (rs : List Resource) : List Bool → Plan → Prop where
  | recur : Follows rs [] (.again k)
  | finish : Follows rs [] (.send .close (rs.foldr (fun r p => .send (.release r) p) .done))
  | send : Follows rs w p → Follows rs (true :: w) (.send (.send (.bool b)) p)
  | recv : Follows rs w y → Follows rs w n → Follows rs (false :: w) (.receive y n)

theorem word_exact {s : Spec} {b : Body} {width : Nat} {word : List Bool}
    (h : typed s width word b = true) (env : Bits) :
    Follows s.owned word (expand s.owned env b) := by
  induction b generalizing width word env with
  | recv b ih =>
    cases word with
    | nil => simp [typed] at h
    | cons d w =>
      cases d <;> simp [typed] at h
      exact .recv (ih h _) (ih h _)
  | send e b ih =>
    cases word with
    | nil => simp [typed] at h
    | cons d w =>
      cases d <;> simp [typed] at h
      exact .send (ih h.2 _)
  | bind e b ih =>
    simp [typed] at h
    exact ih h.2 _
  | branch t y n iy ino =>
    simp [typed] at h
    rw [expand]
    split
    · exact iy h.1.2 _
    · exact ino h.2 _
  | become =>
    cases word <;> simp [typed] at h
    exact .recur
  | finish =>
    cases word <;> simp [typed] at h
    exact .finish

abbrev Entries := List (Key × Nat)

/-- A leaf names the exact next data and control state, even if a target
    implementation can share its address with another such state. -/
def fits (g : Code) (es : Entries) (pc : Nat) : Plan → Bool
  | .again k => es.contains (k, pc)
  | .done => g[pc]? == some (.ret .unit)
  | .send a p => match g[pc]? with
    | some (.action op next) => a == op && fits g es next p
    | _ => false
  | .receive y n => match g[pc]? with
    | some (.receive left right) => fits g es left y && fits g es right n
    | _ => false

def Plan.guarded : Plan → Bool
  | .again _ | .done => false
  | _ => true

def validates (s : Spec) (g : Code) (es : Entries) (e : Key × Nat) : Bool :=
  match enter s e.1 with
  | some p => p.guarded && fits g es e.2 p
  | none => false

def check (s : Spec) (g : Code) (es : Entries) : Bool :=
  !s.word.isEmpty && (s.owned.map (·.name)).Nodup &&
  s.decls.all (fun d => d.invariant.scoped d.width && typed s d.width s.word d.body) &&
  es.contains (s.start, 0) && es.all (validates s g es)

variable {s : Spec} {g : Code} {es : Entries} {pc : Nat} {k : Key}

theorem reentry (ok : check s g es = true) (atKey : fits g es pc (.again k) = true) :
    ∃ p, enter s k = some p ∧ p.guarded = true ∧ fits g es pc p = true := by
  simp only [check, Bool.and_eq_true] at ok
  have all := ok.2
  have h := List.all_eq_true.mp all (k, pc) (by simpa [fits] using atKey)
  change (match enter s k with
    | some p => p.guarded && fits g es pc p
    | none => false) = true at h
  split at h
  next p hp => exact ⟨p, hp, by simpa only [Bool.and_eq_true] using h⟩
  next => contradiction

theorem invariant (ok : check s g es = true) (atKey : fits g es pc (.again k) = true) :
    ∃ d, s.decls[k.label]? = some d ∧ d.width = k.args.length ∧
      d.invariant.eval k.args = true := by
  obtain ⟨_,h,_⟩ := reentry ok atKey
  simp [enter, Option.bind_eq_some_iff, guard] at h
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d, hd, h.1⟩

theorem turn_contract (ok : check s g es = true) (atKey : fits g es pc (.again k) = true) :
    ∃ p, enter s k = some p ∧ Follows s.owned s.word p ∧ fits g es pc p = true := by
  obtain ⟨p,h,_,hf⟩ := reentry ok atKey
  refine ⟨p,h,?_,hf⟩
  simp [enter, Option.bind_eq_some_iff, guard] at h
  obtain ⟨d,hd,_,rfl⟩ := h
  simp only [check, Bool.and_eq_true] at ok
  have ht := List.all_eq_true.mp ok.1.1.2 d (List.mem_of_getElem? hd)
  simp only [Bool.and_eq_true] at ht
  exact word_exact ht.2 _

structure Poll where
  commit : Bool
  bit : Bool

def Plan.poll (q : Poll) : Plan → Option (Nat × Plan)
  | .send a p => some (actionTag a, if q.commit then p else .send a p)
  | .receive y n => some (7, if q.commit then (if q.bit then y else n) else .receive y n)
  | .done => some (0, .done)
  | .again _ => none

def source (s : Spec) (q : Poll) : Plan → Option (Nat × Plan)
  | .again k => (enter s k).bind (Plan.poll q)
  | p => p.poll q

def target (g : Code) (q : Poll) (pc : Nat) : Option (Nat × Nat) :=
  (EndpointTarget.table g)[pc]?.map (fun r => (r.offer, r.next pc q.commit q.bit))

/-- One host poll, including a noncommitting retry, has the same observable
    operation and leaves related continuations. Recurrence costs no extra poll. -/
private theorem one {p : Plan} (q : Poll) (h : fits g es pc p = true)
    (active : ∀ key, p ≠ .again key) :
    ∃ op next dst, p.poll q = some (op, next) ∧ target g q pc = some (op, dst) ∧
      fits g es dst next = true := by
  cases p with
  | again k => exact False.elim (active k rfl)
  | done =>
    have found : g[pc]? = some (.ret .unit) := by simpa [fits] using h
    exact ⟨0,.done,pc,rfl,by simp [target, EndpointTarget.fetch, found, EndpointTarget.row,
      EndpointTarget.valueTag, Row.next],h⟩
  | send a p =>
    have keep := h
    simp only [fits] at h
    split at h <;> try contradiction
    rename_i op dst found
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl,tail⟩ := h
    cases q with
    | mk commit bit =>
      cases commit
      · exact ⟨_,_,pc,rfl,by simp [target, EndpointTarget.fetch, found,
          EndpointTarget.row, Row.next],keep⟩
      · exact ⟨_,_,dst,rfl,by simp [target, EndpointTarget.fetch, found,
          EndpointTarget.row, Row.next],tail⟩
  | receive y n =>
    have keep := h
    simp only [fits] at h
    split at h <;> try contradiction
    rename_i left right found
    simp only [Bool.and_eq_true] at h
    obtain ⟨yes,no⟩ := h
    cases q with
    | mk commit bit =>
      cases commit
      · exact ⟨_,_,pc,rfl,by simp [target, EndpointTarget.fetch, found,
          EndpointTarget.row, actionTag, Row.next],keep⟩
      · cases bit
        · exact ⟨_,_,right,rfl,by simp [target, EndpointTarget.fetch, found,
            EndpointTarget.row, actionTag, Row.next],no⟩
        · exact ⟨_,_,left,rfl,by simp [target, EndpointTarget.fetch, found,
            EndpointTarget.row, actionTag, Row.next],yes⟩

theorem step {p : Plan} (ok : check s g es = true) (q : Poll) (h : fits g es pc p = true) :
    ∃ op next dst, source s q p = some (op, next) ∧ target g q pc = some (op, dst) ∧
      fits g es dst next = true := by
  cases p with
  | again k =>
    obtain ⟨p, hp, hg, hf⟩ := reentry ok h
    rw [source, hp, Option.bind_some]
    exact one q hf (by intro i hi; subst p; contradiction)
  | done => exact one q h (by simp)
  | send => exact one q h (by simp)
  | receive => exact one q h (by simp)

def run {α : Type} (δ : Poll → α → Option (Nat × α)) (x : α) :
    List Poll → Option (List Nat × α)
  | [] => some ([], x)
  | q :: qs => do
    let (op, next) ← δ q x
    let (ops, last) ← run δ next qs
    return (op :: ops, last)

theorem simulation (ok : check s g es = true) (qs : List Poll) {p : Plan}
    (h : fits g es pc p = true) :
    ∃ ops next dst, run (source s) p qs = some (ops, next) ∧
      run (target g) pc qs = some (ops, dst) ∧ fits g es dst next = true := by
  induction qs generalizing pc p with
  | nil => exact ⟨[],p,pc,rfl,rfl,h⟩
  | cons q qs ih =>
    obtain ⟨op,n,d,hs,ht,hf⟩ := step ok q h
    obtain ⟨ops,next,dst,h1,h2,h3⟩ := ih hf
    exact ⟨op :: ops, next, dst, by simp [run,hs,h1], by simp [run,ht,h2], h3⟩

theorem preserves (ok : check s g es = true) (qs : List Poll) :
    ∃ ops next dst, run (source s) (.again s.start) qs = some (ops, next) ∧
      run (target g) 0 qs = some (ops, dst) ∧ fits g es dst next = true :=
  simulation ok qs (by simp only [check, Bool.and_eq_true] at ok; exact ok.1.2)

theorem poll_count {α : Type} {δ : Poll → α → Option (Nat × α)} {x y : α}
    {qs : List Poll} {ops : List Nat} (h : run δ x qs = some (ops,y)) :
    ops.length = qs.length := by
  induction qs generalizing x ops with
  | nil => simp [run] at h; simp [← h.1]
  | cons q qs ih =>
    simp [run,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,tail,rfl⟩ := h
    simp [ih tail]

end Koto.Role
