import Proof.JoinSelection

/-! One-shot delimited control for finite endpoints. Bindings local to a
    prompt have fresh names. A saved tail contains no control operators.
    Ordinary endpoint admission checks the resulting session and owners. -/
namespace Koto.Delimited

open Sequence (Ty)
open Surface (Expr)
open OwnedSurface (Line)
open JoinArguments (Source Scope Params)

/-- A hole and its answer may have different types. The annotation supplied
    at a shift is checked at every use, including in unselected branches. -/
inductive Term where
  | ret (value : Expr)
  | seq (line : Line) (rest : Term)
  | branch (test : Expr) (yes no : Term)
  | join (test : Expr) (params : Params) (yes no : List Expr) (rest : Term)
  | reset (x : String) (body rest : Term)
  | shift (x k : String) (hole : Ty) (clause rest : Term)
  | resume (x k : String) (arg : Expr) (rest : Term)

/-- Substitute a return frame at every exit of the delimited computation. -/
def splice (x : String) (tail : Source) : Source → Source
  | .ret v => .seq (.define x v) tail
  | .seq l p => .seq l (splice x tail p)
  | .branch t y n => .branch t (splice x tail y) (splice x tail n)
  | .join t ps y n p => .join t ps y n (splice x tail p)

/-- Interpret the control-free syntax with arbitrary line, choice and join
    semantics. The carrier can include an environment and pending session. -/
structure Algebra (α : Type) where
  line : Line → α → α
  branch : Expr → α → α → α
  join : Expr → Params → List Expr → List Expr → α → α

def meaning (a : Algebra α) (ret : Expr → α) : Source → α
  | .ret v => ret v
  | .seq l p => a.line l (meaning a ret p)
  | .branch t y n => a.branch t (meaning a ret y) (meaning a ret n)
  | .join t ps y n p => a.join t ps y n (meaning a ret p)

/-- The saved computation runs to a return before the caller's suffix.
    This remains true under any further return frame. -/
theorem splice_meaning (a : Algebra α) (ret : Expr → α) (p : Source) :
    meaning a ret (splice x tail p) =
      meaning a (fun v => a.line (.define x v) (meaning a ret tail)) p := by
  induction p <;> simp_all [meaning,splice]

private def scalars (ps : Params) : Bool :=
  ps.all fun p => match p.2 with | .scalar _ => true | .owner _ => false

/-- Only ordinary scalar definitions and tests can be forgotten. -/
def quiet : Source → Bool
  | .ret _ => true
  | .seq (.define _ _) p => quiet p
  | .seq _ _ => false
  | .branch _ y n => quiet y && quiet n
  | .join _ ps _ _ p => scalars ps && quiet p

inductive Mode where
  | outer
  | prompt
  | live (k x : String) (input answer : Ty) (saved : Source)
  | spent

private def outer : Mode → Bool
  | .outer => true
  | _ => false

private def canStop : Mode → Bool
  | .live _ _ _ _ p => quiet p
  | _ => true

private def bind (s : Scope) (x : String) (t : Ty) : Scope :=
  {s with values := (x,t) :: s.values}

private def lineOK (m : Mode) : Line → Bool
  | .move .. | .release .. => outer m
  | _ => true

/-- Reconstruct the original lexical program before join selection or
    specialization. Nested resets do not inherit a handler's resume name. -/
def lower (s : Scope) (m : Mode) : Term → Option (Source × Ty)
  | .ret v => do
    guard (canStop m)
    return (.ret v, ← v.infer s.values)
  | .seq l p => do
    guard (lineOK m l)
    let q ← lower (← JoinArguments.advance s l) m p
    return (.seq l q.1, q.2)
  | .branch t y n => do
    guard (t.infer s.values == some .bool)
    let l ← lower s m y
    let r ← lower s m n
    guard (l.2 == r.2)
    return (.branch t l.1 r.1, l.2)
  | .join t ps y n p => do
    guard ((outer m || scalars ps) && t.infer s.values == some .bool)
    let _ ← JoinArguments.arguments s ps y
    let _ ← JoinArguments.arguments s ps n
    let q ← lower (← JoinArguments.extend s ps) m p
    return (.join t ps y n q.1, q.2)
  | .reset x body p => do
    let b ← lower s .prompt body
    let q ← lower (bind s x b.2) m p
    return (splice x q.1 b.1, q.2)
  | .shift x k hole clause p => do
    let .prompt := m | none
    let saved ← lower (bind s x hole) .prompt p
    let h ← lower s (.live k x hole saved.2 saved.1) clause
    guard (h.2 == saved.2)
    return h
  | .resume z name v p => do
    let .live k x hole answer saved := m | none
    guard (name == k && v.infer s.values == some hole)
    let q ← lower (bind s z answer) .spent p
    return (.seq (.define x v) (splice z q.1 saved), q.2)

def expand (ds : OwnedSurface.Inputs) (p : Term) : Option Source :=
  (lower ⟨[],ds⟩ .outer p).map Prod.fst

/-- Count uses of the current clause's continuation along a syntactic
    path. A reset checks its body in a fresh prompt and restores the caller. -/
def uses : Term → List Bool → Nat
  | .ret _, _ | .shift .., _ => 0
  | .seq _ p, bs | .join _ _ _ _ p, bs | .reset _ _ p, bs => uses p bs
  | .branch _ y n, bs => if bs.headD false then uses y bs.tail else uses n bs.tail
  | .resume _ _ _ p, bs => 1 + uses p bs

def permitted : Mode → Nat → Prop
  | .live _ _ _ _ saved, n => n = 1 ∨ (n = 0 ∧ quiet saved = true)
  | _, n => n = 0

/-- Every path in an admitted clause consumes the claim exactly once or
    leaves a discardable continuation. In particular a saved close forces
    resumption even when the input happens to be ignored. -/
theorem usage (p : Term) {s m q} (ok : lower s m p = some q) (bs : List Bool) :
    permitted m (uses p bs) := by
  induction p generalizing s m q bs with
  | ret v =>
    cases m <;> simp [uses,permitted]
    apply Classical.byContradiction
    intro h
    simp [lower,canStop,h,guard] at ok
    contradiction
  | seq l p ih =>
    simp only [lower,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,hp,_⟩ := ok
    exact ih hp bs
  | branch t y n iy ino =>
    simp only [lower,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,hy,_,hn,_⟩ := ok
    simp only [uses]
    split
    · exact iy hy _
    · exact ino hn _
  | join t ps y n p ih =>
    simp only [lower,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := ok
    exact ih hp bs
  | reset x body p _ ih =>
    simp only [lower,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,hp,_⟩ := ok
    exact ih hp bs
  | shift =>
    cases m <;> simp [lower] at ok
    rfl
  | resume z name v p ih =>
    cases m <;> simp only [lower,Bind.bind,Option.bind_eq_some_iff] at ok <;> try contradiction
    obtain ⟨_,_,_,hp,_⟩ := ok
    have zero : uses p bs = 0 := ih hp bs
    exact Or.inl (by simp [uses,zero])

/-- Test for pending work before splicing, even in an unselected arm. -/
def Term.quiet : Term → Bool
  | .ret _ => true
  | .seq (.define _ _) p | .resume _ _ _ p => p.quiet
  | .seq _ _ => false
  | .branch _ p q | .reset _ p q | .shift _ _ _ p q => p.quiet && q.quiet
  | .join _ ps _ _ p => scalars ps && p.quiet

theorem quiet_splice (x : String) (tail p : Source) :
    quiet (splice x tail p) = (quiet p && quiet tail) := by
  induction p with
  | seq l => cases l <;> simp_all [quiet, splice]
  | branch => simp_all [quiet, splice]; grind
  | _ => simp_all [quiet, splice, Bool.and_assoc]

/-- A live suffix contributes its obligations until it is consumed.
    This relates a test on raw syntax to a test on the expanded endpoint. -/
theorem quiet_lower (p : Term) {s m q} (ok : lower s m p = some q) :
    quiet q.1 = (p.quiet && canStop m) := by
  induction p generalizing s m q with
  | ret v =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, h, _, _, rfl⟩ := ok
    simp [guard] at h
    simp [quiet, Term.quiet, h]
  | seq l p ih =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, _, hp, rfl⟩ := ok
    cases l <;> simp [quiet, Term.quiet, ih hp]
  | branch t y n iy ino =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, hy, _, hn, _, _, rfl⟩ := ok
    simp only [quiet, Term.quiet, iy hy, ino hn]
    grind
  | join t ps y n p ih =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, rfl⟩ := ok
    simp [quiet, Term.quiet, ih hp, Bool.and_assoc]
  | reset x b p ib ip =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, hb, _, hp, rfl⟩ := ok
    simp [quiet_splice, Term.quiet, ib hb, ip hp, canStop, Bool.and_assoc]
  | shift x k hole h p ih ip =>
    cases m <;> simp only [lower, Bind.bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok <;> try contradiction
    obtain ⟨_, hp, _, hh, _, _, rfl⟩ := ok
    simp [ih hh, Term.quiet, canStop, ip hp]
  | resume z name v p ih =>
    cases m <;> simp only [lower, Bind.bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok <;> try contradiction
    obtain ⟨_, _, _, hp, rfl⟩ := ok
    simp [quiet, quiet_splice, Term.quiet, ih hp, canStop, Bool.and_comm]

/-- The path budget counts a captured suffix once, at its definition.
    The two alternatives of a branch each receive the remaining budget. -/
def Term.work : Term → Nat
  | .ret _ => 1
  | .seq _ p | .join _ _ _ _ p | .resume _ _ _ p => p.work + 1
  | .reset _ b p | .shift _ _ _ b p => b.work + p.work + 1
  | .branch _ y n => max y.work n.work + 1

structure Saved where
  name : String
  input : String
  body : Term

structure Frame where
  binder : String
  rest : Term
  live : Option Saved

/-- Execute the lexical term with explicit return frames. Bind the hole on
    entry to a resumption, and bind the answer only when its body returns. -/
def drive (a : Algebra α) (ret : Expr → α) :
    Nat → Term → Option Saved → List Frame → Option α
  | 0, _, _, _ => none
  | _ + 1, .ret v, _, [] => some (ret v)
  | n + 1, .ret v, _, f :: fs =>
    (drive a ret n f.rest f.live fs).map (a.line (.define f.binder v))
  | n + 1, .seq l p, k, fs => (drive a ret n p k fs).map (a.line l)
  | n + 1, .branch t y z, k, fs => do
    return a.branch t (← drive a ret n y k fs) (← drive a ret n z k fs)
  | n + 1, .join t ps y z p, k, fs =>
    (drive a ret n p k fs).map (a.join t ps y z)
  | n + 1, .reset x b p, k, fs => drive a ret n b none (⟨x, p, k⟩ :: fs)
  | n + 1, .shift x name _ h p, none, fs =>
    drive a ret n h (some ⟨name, x, p⟩) fs
  | n + 1, .resume z name v p, some c, fs =>
    if name == c.name then
      (drive a ret n c.body none (⟨z, p, none⟩ :: fs)).map (a.line (.define c.input v))
    else none
  | _, _, _, _ => none

private def held : Option Saved → Nat
  | none => 0
  | some c => c.body.work

private def pending : List Frame → Nat
  | [] => 0
  | f :: fs => f.rest.work + held f.live + pending fs

private def Returns (a : Algebra α) (ret : Expr → α) (fs : List Frame) (finish : Expr → α) :=
  ∀ v k n, 1 + held k + pending fs ≤ n → drive a ret n (.ret v) k fs = some (finish v)

private def Models (a : Algebra α) (ret : Expr → α) (p : Term) (k : Option Saved) (q : Source) :=
  ∀ fs finish, Returns a ret fs finish → ∀ n, p.work + held k + pending fs ≤ n →
    drive a ret n p k fs = some (meaning a finish q)

private def Matches (a : Algebra α) (ret : Expr → α) : Mode → Option Saved → Prop
  | .live name x _ _ saved, some c =>
    c.name = name ∧ c.input = x ∧ Models a ret c.body none saved
  | .live .., none => False
  | _, k => k = none

private theorem push {a : Algebra α} {ret : Expr → α} {p k q fs finish}
    (x : String) (h : Models a ret p k q) (r : Returns a ret fs finish) :
    Returns a ret (⟨x, p, k⟩ :: fs) (fun v => a.line (.define x v) (meaning a finish q)) := by
  intro v live n budget
  simp only [pending] at budget
  cases n with
  | zero => omega
  | succ n =>
    rw [drive, h fs finish r n (by omega)]
    rfl

private theorem lower_frames (a : Algebra α) (ret : Expr → α) (p : Term) {s m q}
    (ok : lower s m p = some q) {k} (valid : Matches a ret m k) :
    Models a ret p k q.1 := by
  induction p generalizing s m q k with
  | ret v =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    intro fs finish r n budget
    exact r v k n budget
  | seq l p ih =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, _, hp, rfl⟩ := ok
    intro fs finish r n budget
    simp only [Term.work] at budget
    cases n with
    | zero => omega
    | succ n =>
      rw [drive, ih hp valid fs finish r n (by omega)]
      rfl
  | branch t y z iy iz =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, hy, _, hz, _, _, rfl⟩ := ok
    intro fs finish r n budget
    simp only [Term.work] at budget
    cases n with
    | zero => omega
    | succ n =>
      rw [drive, iy hy valid fs finish r n (by omega), iz hz valid fs finish r n (by omega)]
      rfl
  | join t ps y z p ih =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, rfl⟩ := ok
    intro fs finish r n budget
    simp only [Term.work] at budget
    cases n with
    | zero => omega
    | succ n =>
      rw [drive, ih hp valid fs finish r n (by omega)]
      rfl
  | reset x b p ib ip =>
    simp only [lower, Bind.bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, hb, _, hp, rfl⟩ := ok
    intro fs finish r n budget
    simp only [Term.work] at budget
    cases n with
    | zero => omega
    | succ n =>
      rw [drive, splice_meaning]
      exact ib hb (k := none) rfl _ _ (push x (ip hp valid) r) n
        (by simp only [held, pending] at *; omega)
  | shift x name hole h p ih ip =>
    cases m <;> simp only [lower, Bind.bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok <;> try contradiction
    obtain ⟨_, hp, _, hh, _, _, rfl⟩ := ok
    have empty : k = none := valid
    subst k
    intro fs finish r n budget
    simp only [Term.work, held] at budget
    cases n with
    | zero => omega
    | succ n =>
      rw [drive]
      exact ih hh (k := some ⟨name, x, p⟩) ⟨rfl, rfl, ip hp (k := none) rfl⟩
        fs finish r n (by simp only [held]; omega)
  | resume z name v p ih =>
    cases m <;> simp only [lower, Bind.bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok <;> try contradiction
    obtain ⟨_, guardOK, _, hp, rfl⟩ := ok
    cases k with
    | none => contradiction
    | some c =>
      obtain ⟨rfl, rfl, saved⟩ := valid
      simp [guard] at guardOK
      intro fs finish r n budget
      simp only [Term.work, held] at budget
      cases n with
      | zero => omega
      | succ n =>
        simp only [drive, guardOK.1, beq_self_eq_true, ↓reduceIte, meaning, splice_meaning]
        rw [saved _ _ (push z (ih hp (k := none) rfl) r) n (by simp only [held, pending]; omega)]
        rfl

/-- Every admitted endpoint has the same interpretation under return
    frames and static splicing, for any line, choice and join algebra. -/
theorem frames_exact (a : Algebra α) (ret : Expr → α) {ds p q n}
    (ok : expand ds p = some q) (enough : p.work ≤ n) :
    drive a ret n p none [] = some (meaning a ret q) := by
  simp only [expand, Option.map_eq_some_iff] at ok
  obtain ⟨_, h, rfl⟩ := ok
  have empty : Returns a ret [] ret := by
    intro v k fuel budget
    cases fuel with
    | zero => omega
    | succ => rfl
  exact lower_frames a ret p h (k := none) rfl [] ret empty n (by simpa [held, pending])

private def syntaxAlgebra : Algebra Source := ⟨.seq, .branch, .join⟩

def frames (p : Term) : Option Source :=
  drive syntaxAlgebra .ret p.work p none []

theorem frames_expand {ds p q} (ok : expand ds p = some q) : frames p = some q := by
  rw [frames, frames_exact _ _ ok (Nat.le_refl _)]
  clear ok
  induction q <;> simp_all [meaning, syntaxAlgebra]

/-- The stack reconstructs the term checked for discard, before constant
    folding, join selection, or specialization of a receive. -/
def admitted (ds : OwnedSurface.Inputs) (p : Term) (ok : (expand ds p).isSome = true) :
    {q : Source // frames p = some q ∧ quiet q = p.quiet} := by
  have h : expand ds p = some ((expand ds p).getD (.ret (.literal .unit))) := by
    cases e : expand ds p with
    | none => rw [e] at ok; contradiction
    | some => rfl
  refine ⟨_, frames_expand h, ?_⟩
  simp only [expand, Option.map_eq_some_iff] at h
  obtain ⟨_, hl, eq⟩ := h
  exact (congrArg quiet eq.symm).trans (by simpa [canStop] using quiet_lower p hl)

def fromFrames (ds : OwnedSurface.Inputs) (p : Term) : Option Surface.Program :=
  (frames p).bind (JoinSelection.elaborate ds)

theorem source_exact {ds p src} (ok : (expand ds p).isSome = true)
    (lexical : JoinSelection.elaborate ds (admitted ds p ok).val = some src) :
    fromFrames ds p = some src := by
  rw [fromFrames, (admitted ds p ok).property.1]
  exact lexical

/-- Every machine prefix has the same replies and state as a run starting
    from the program obtained by following the lexical return stack. -/
theorem machine_frames {ds p src b code pc s replies last}
    (origin : fromFrames ds p = some src)
    (specialized : Surface.specialize src [] = some b) (rep : Branch.Represents code pc b)
    (run : Branch.MachineRun code ⟨pc, s⟩ replies last) :
    ∃ start rest env tree, fromFrames ds p = some start ∧
      Surface.Run ⟨start, [], s⟩ replies ⟨rest, env, last.state⟩ ∧
      Surface.Specializes rest env tree ∧ Branch.Represents code last.position tree := by
  obtain ⟨rest, env, tree, step⟩ := Surface.machine_source_run specialized rep run
  exact ⟨src, rest, env, tree, origin, step⟩

end Koto.Delimited
