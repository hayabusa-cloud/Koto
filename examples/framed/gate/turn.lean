import GateProgram

/-! The room supplies one immutable visit. The player can carry at most one key.
    A grant spends it, even if the host must retry before accepting the reply. -/
namespace Gate
open Koto.Role Koto.EndpointTarget Recurring

structure Visit where
  foundKey : Bool
  mayEnter : Bool
  readWaits : Nat
  sendWaits : Nat

def entry (held : Bool) : Plan := .again ⟨0, [held]⟩

def sends (n : Nat) (rest : List Poll) : List Poll :=
  List.replicate n ⟨false, false⟩ ++ ⟨true, false⟩ :: rest

def reads (n : Nat) (found allowed : Bool) (rest : List Poll) : List Poll :=
  List.replicate n ⟨false, false⟩ ++ ⟨true, found⟩ :: ⟨true, allowed⟩ :: rest

def polls : List Visit → List Poll
  | [] => []
  | v :: vs => reads v.readWaits v.foundKey v.mayEnter (sends v.sendWaits (polls vs))

-- Specify what the player should hear and what is left for the next visit.
-- Refusal keeps an available key. Success always leaves an empty hand.
def turn (held found allowed : Bool) : Bool × Bool :=
  if held || found then (allowed, !allowed) else (false, false)

private def readBit := actionTag (.recv .bool)

private def offer (held found allowed : Bool) : Plan :=
  let (answer, keep) := turn held found allowed
  .send (.send (.bool answer)) (entry keep)

-- The first successful poll obtains the whole visit. The next one reads
-- the saved permission without consulting the queue again.
private def inbox (held : Bool) : Plan :=
  .receive (.receive (offer held true true) (offer held true false))
           (.receive (offer held false true) (offer held false false))

-- These are the only operations the client proof uses.
private structure Drives (δ : Poll → Plan → Option (Nat × Plan)) : Prop where
  start : ∀ held q, δ q (entry held) = (inbox held).poll q
  read : ∀ q y n, δ q (.receive y n) = (Plan.receive y n).poll q
  send : ∀ q a p, δ q (.send a p) = (Plan.send a p).poll q

private theorem decision {f : Contract.Transition} (h : contract.Conforms f)
    (held found allowed : Bool) :
    f [held] [found, allowed] = ([(turn held found allowed).1], [(turn held found allowed).2]) := by
  have proof := h [held] [found, allowed] rfl rfl
  generalize f [held] [found, allowed] = result at *
  obtain ⟨reply, next⟩ := result
  obtain ⟨size, width, ok⟩ := proof
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp (show reply.length = 1 from size)
  obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp (show next.length = 1 from width)
  have unique : ∀ a b c r n : Bool,
      contract.laws.all (Expr.eval [a,b,c,r,n]) = true → (r,n) = turn a b c := by decide
  have eq := unique held found allowed r n (List.all_eq_true.mpr ok)
  rw [← eq]

private theorem serves {f : Contract.Transition} (h : contract.Conforms f) :
    Drives (contract.poll f) where
  read := by intros; rfl
  send := by intros; rfl
  start := by
    intro held q
    let reply (bits : Bits × Bits) :=
      bits.1.foldr (fun b p => Plan.send (.send (.bool b)) p) (.again ⟨0, bits.2⟩)
    let read (b : Bool) := Plan.receive (reply (f [held] [b, true])) (reply (f [held] [b, false]))
    change (Plan.receive (read true) (read false)).poll q = _
    simp only [read, decision h]
    rfl

variable {δ : Poll → Plan → Option (Nat × Plan)}

-- Each blocked poll offers the same bit. Only the last attempt commits it.
private theorem retry (d : Drives δ) (n : Nat) (answer : Bool) (next : Plan) (rest : List Poll)
    (ops : List Nat) (last : Plan)
    (tail : run δ next rest = some (ops, last)) :
    run δ (.send (.send (.bool answer)) next) (sends n rest) =
      some (List.replicate (n + 1) (actionTag (.send (.bool answer))) ++ ops, last) := by
  induction n with
  | zero => simp [sends, run, d.send, Plan.poll, tail]
  | succ n ih =>
    rw [show sends (n + 1) rest = ⟨false, false⟩ :: sends n rest by
      simp [sends, List.replicate_succ]]
    simp [run, d.send, Plan.poll, ih, List.replicate_succ]

private theorem inputs (d : Drives δ) (held found allowed : Bool) (n : Nat) (rest : List Poll)
    (ops : List Nat) (last : Plan)
    (tail : run δ (offer held found allowed) rest = some (ops, last)) :
    run δ (entry held) (reads n found allowed rest) =
      some (List.replicate (n + 2) readBit ++ ops, last) := by
  have first (q : Poll) (qs : List Poll) :
      run δ (entry held) (q :: qs) = run δ (inbox held) (q :: qs) := by
    simp only [run, d.start, inbox, d.read]
  have start : run δ (entry held) (reads n found allowed rest) =
      run δ (inbox held) (reads n found allowed rest) := by
    cases n with
    | zero => exact first _ _
    | succ k => simp only [reads,List.replicate_succ,List.cons_append]; apply first
  rw [start]
  clear start
  induction n with
  | zero =>
    cases found <;> cases allowed <;> simp [reads,inbox,run,d.read,Plan.poll,tail,readBit,actionTag]
  | succ n ih =>
    rw [show reads (n + 1) found allowed rest = ⟨false,false⟩ :: reads n found allowed rest by
      simp [reads,List.replicate_succ]]
    have blocked : δ ⟨false,false⟩ (inbox held) = some (readBit,inbox held) := by
      rw [inbox, d.read]; rfl
    simp [run, blocked, ih, List.replicate_succ]

def expected (held : Bool) : List Visit → List Nat × Plan
  | [] => ([], entry held)
  | v :: vs =>
    let (answer, keep) := turn held v.foundKey v.mayEnter
    let (ops, last) := expected keep vs
    (List.replicate (v.readWaits + 2) readBit ++
      (List.replicate (v.sendWaits + 1) (actionTag (.send (.bool answer))) ++ ops), last)

private theorem visits (d : Drives δ) (held : Bool) (vs : List Visit) :
    run δ (entry held) (polls vs) = some (expected held vs) := by
  induction vs generalizing held with
  | nil => rfl
  | cons v vs ih =>
    rw [polls, expected]
    let decision := turn held v.foundKey v.mayEnter
    apply inputs d
    exact retry d v.sendWaits decision.1 _ _ _ _ (ih decision.2)

/-- Every implementation of the two gate laws offers the same replies,
    even if its graph layout, step function and helper definitions change. -/
theorem client {g : Koto.Branch.Code} (h : contract.Implements [false] g)
    (vs : List Visit) {ops : List Nat} {pc : Nat}
    (execution : run (target g) 0 (polls vs) = some (ops, pc)) :
    ops = (expected false vs).1 := by
  apply h.transfer (P := fun qs os => ∀ xs, qs = polls xs → os = (expected false xs).1) _ execution vs rfl
  intro f valid qs os last hs xs hx
  subst qs
  exact congrArg Prod.fst (Option.some.inj (hs.symm.trans (visits (serves valid) false xs)))

/-- The actual compiled graph offers the specified operations on every finite
    series of visits and ends at an entry matching the remaining inventory. -/
theorem series (vs : List Visit) :
    ∃ dst, run (target code) 0 (polls vs) = some ((expected false vs).1, dst) ∧
      fits code entries dst (expected false vs).2 = true := by
  obtain ⟨ops, last, dst, hs, ht, hf⟩ := every_prefix (polls vs)
  have drives : Drives (source spec) :=
    ⟨by intro held q; cases held <;> rfl, by intros; rfl, by intros; rfl⟩
  have eq := (visits drives false vs).symm.trans hs
  rw [Option.some.inj eq]
  exact ⟨dst, ht, hf⟩

#print axioms client
#print axioms series
end Gate
