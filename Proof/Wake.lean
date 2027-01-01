import Proof.Lifetime

/-! Compiling partial reports into a mask receiver. Slots index possible
worlds. The report masks and equal-answer classes are static data. -/
namespace Koto.Wake
variable {W R A : Type}

structure Source (W R A : Type) where
  worlds : List W
  full : ∀ w, w ∈ worlds
  allow : R → W → Bool
  output : W → A

def pack (p : W → Bool) : List W → Nat
  | [] => 0
  | w :: ws => (pack p ws <<< 1) ||| (if p w then 2^0 else 0)

theorem member (p : W → Bool) (ws : List W) (i : Nat) :
    (pack p ws).testBit i = true ↔ ∃ w, ws[i]? = some w ∧ p w = true := by
  induction ws generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases i with
    | zero => cases h : p x <;> simp [h]
    | succ i =>
      cases p x <;> simp only [ite_eq_left,ite_eq_right,Bool.false_eq_true,
        not_false_eq_true,Nat.testBit_two_pow,Nat.zero_testBit,List.getElem?_cons_succ] <;>
        simp [ih]

structure Image (R A : Type) where
  start : Nat
  mask : R → Nat
  rows : Array (A × Nat)

def eat (m : Image R A) (s : Nat) (r : R) := s &&& m.mask r

def inspect (m : Image R A) (s : Nat) : Option A :=
  if s = 0 then none else
    match m.rows[s.log2]? with
    | none => none
    | some (v,c) => if s &&& c = s then some v else none

namespace Source
variable (q : Source W R A)

def Fits (rs : List R) (x : W) := ∀ r ∈ rs, q.allow r x = true

def Stable (rs : List R) (a : A) :=
  (∃ x, q.Fits rs x) ∧ ∀ y, q.Fits rs y → q.output y = a

def survivors (rs : List R) (x : W) := rs.all (fun r => q.allow r x)

def remaining (rs : List R) := pack (q.survivors rs) q.worlds

theorem bits (rs : List R) (i : Nat) :
    (q.remaining rs).testBit i = true ↔ ∃ w, q.worlds[i]? = some w ∧ q.Fits rs w := by
  simp only [remaining,member,survivors,List.all_eq_true,Fits]

theorem exists_slot {rs : List R} {w : W} (ok : q.Fits rs w) :
    ∃ i, q.worlds[i]? = some w ∧ (q.remaining rs).testBit i = true := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp (q.full w)
  exact ⟨i,h,(q.bits rs i).mpr ⟨w,h,ok⟩⟩

theorem viable (rs : List R) : q.remaining rs ≠ 0 ↔ ∃ w, q.Fits rs w := by
  constructor
  · intro ne
    obtain ⟨w,_,yes⟩ := (q.bits _ _).mp (Nat.testBit_log2 ne)
    exact ⟨w,yes⟩
  · rintro ⟨w,ok⟩ eq
    obtain ⟨i,_,bit⟩ := q.exists_slot ok
    simp [eq] at bit

theorem width (rs : List R) : q.remaining rs < 2^q.worlds.length := by
  by_cases no : q.remaining rs = 0
  · rw [no]; exact Nat.pow_pos (by decide)
  apply (Nat.log2_lt no).mp
  obtain ⟨_,h,_⟩ := (q.bits _ _).mp (Nat.testBit_log2 no)
  exact (List.getElem?_eq_some_iff.mp h).choose

variable [DecidableEq A]

def compile : Image R A where
  start := q.remaining []
  mask r := pack (q.allow r) q.worlds
  rows := (q.worlds.map fun x =>
    (q.output x,pack (fun y => decide (q.output y = q.output x)) q.worlds)).toArray

theorem feed (rs : List R) (r : R) :
    eat q.compile (q.remaining rs) r = q.remaining (rs ++ [r]) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [eat,compile,Nat.testBit_and,Bool.and_eq_true,bits,member]
  cases e : q.worlds[i]? with
  | none => simp
  | some w => simp [Fits,or_imp,forall_and]

theorem resume (before after : List R) :
    after.foldl (eat q.compile) (q.remaining before) = q.remaining (before ++ after) := by
  induction after generalizing before with
  | nil => simp
  | cons r rs ih => rw [List.foldl_cons,feed,ih];simp

theorem coverage (rs : List R) (a : A) :
    q.remaining rs &&& pack (fun y => decide (q.output y = a)) q.worlds = q.remaining rs ↔
      ∀ y, q.Fits rs y → q.output y = a := by
  constructor
  · intro eq y fits
    obtain ⟨i,slot,bit⟩ := q.exists_slot fits
    rw [← eq,Nat.testBit_and,Bool.and_eq_true,member] at bit
    simpa [slot] using bit.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and,Bool.and_eq_true,member]
    refine ⟨And.left,fun v => ⟨v,?_⟩⟩
    obtain ⟨y,e,ok⟩ := (q.bits _ _).mp v
    exact ⟨y,e,decide_eq_true (h _ ok)⟩

theorem exact (rs : List R) (a : A) :
    inspect q.compile (q.remaining rs) = some a ↔ q.Stable rs a := by
  unfold Stable inspect
  rw [← q.viable]
  by_cases no : q.remaining rs = 0
  · simp [no]
  obtain ⟨y,slot,ok⟩ := (q.bits _ _).mp (Nat.testBit_log2 no)
  rw [ite_eq_right no]
  simp only [compile,List.getElem?_toArray,List.getElem?_map,slot,Option.map_some]
  by_cases fixed : ∀ w, q.Fits rs w → q.output w = q.output y
  · rw [ite_eq_left ((q.coverage _ _).mpr fixed)]
    exact ⟨fun e => ⟨no,fun w h => (fixed w h).trans (Option.some.inj e)⟩,
      fun h => congrArg some (h.2 _ ok)⟩
  · rw [ite_eq_right (mt (q.coverage _ _).mp fixed)]
    exact ⟨fun e => by contradiction,fun h => (fixed fun w hw =>
      (h.2 _ hw).trans (h.2 _ ok).symm).elim⟩

/-- A continuation can isolate a play. This premise is needed for the
lower bound. A verifier must also stay silent on contradictory evidence. -/
def Isolates := ∀ w, ∃ rs, ∀ y, q.Fits rs y ↔ y = w

def Equivalent (l r : List R) :=
  ∀ future a, q.Stable (l ++ future) a ↔ q.Stable (r ++ future) a

omit [DecidableEq A] in
theorem probe {w : W} {tail : List R} (test : ∀ y, q.Fits tail y ↔ y = w) (rs : List R) :
    q.Stable (rs ++ tail) (q.output w) ↔ q.Fits rs w := by
  have join (y : W) : q.Fits (rs ++ tail) y ↔ q.Fits rs y ∧ y = w := by
    rw [← test]
    simp [Fits,or_imp,forall_and]
  constructor
  · rintro ⟨⟨y,ok⟩,_⟩
    obtain ⟨yes,rfl⟩ := (join y).mp ok
    exact yes
  · intro h
    exact ⟨⟨w,(join w).mpr ⟨h,rfl⟩⟩,fun y ok => congrArg _ ((join y).mp ok).2⟩

theorem minimal (sep : q.Isolates) (l r : List R) :
    q.Equivalent l r ↔ q.remaining l = q.remaining r := by
  constructor
  · intro eq
    have same (w) : q.Fits l w ↔ q.Fits r w := by
      obtain ⟨tail,test⟩ := sep w
      rw [← q.probe test,← q.probe test]
      exact eq _ _
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [bits,same]
  · intro eq tail a
    rw [← q.exact,← q.exact,← q.resume,← q.resume,eq]

omit [DecidableEq A] in
theorem combine (l r : List R) :
    q.remaining l &&& q.remaining r = q.remaining (l ++ r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,bits]
  cases e : q.worlds[i]? <;> simp [Fits,or_imp,forall_and]

end Source
/-- The charged operations of one segment. A segment ends at a requested
inspection. A client requiring the earliest answer inspects every prefix. -/
inductive Op (R : Type) where
  | lookup (r : R)
  | intersect
  | empty
  | highest
  | fetch (n : Nat)
  | contains

inductive Code (R : Type) where
  | inspectNow
  | accept (r : R) (next : Code R)

def emit : List R → Code R
  | [] => .inspectNow
  | r :: rs => .accept r (emit rs)

structure Result (R A : Type) where
  state : Nat
  reply : Option A
  trace : List (Op R)

def execute (m : Image R A) : Code R → Nat → Result R A
  | .inspectNow,s =>
    if s = 0 then ⟨s,none,[.empty]⟩
    else
      match m.rows[s.log2]? with
      | none => ⟨s,none,[.empty,.highest,.fetch s.log2]⟩
      | some (v,c) =>
        ⟨s,if s &&& c = s then some v else none,[.empty,.highest,.fetch s.log2,.contains]⟩
  | .accept r next,s =>
    let tail := execute m next (s &&& m.mask r)
    {tail with trace := .lookup r :: .intersect :: tail.trace}

def direct (rs : List R) (endMask : Nat) : List (Op R) :=
  rs.flatMap (fun r => [.lookup r,.intersect]) ++
    if endMask = 0 then [.empty] else [.empty,.highest,.fetch endMask.log2,.contains]

variable [DecidableEq A] (q : Source W R A)

theorem lowering (before rs : List R) :
    execute q.compile (emit rs) (q.remaining before) =
    ⟨q.remaining (before ++ rs), inspect q.compile (q.remaining (before ++ rs)),
      direct rs (q.remaining (before ++ rs))⟩ := by
  induction rs generalizing before with
  | nil =>
    by_cases no : q.remaining before = 0
    · simp [execute,emit,inspect,direct,no]
    obtain ⟨w,slot,_⟩ := (q.bits _ _).mp (Nat.testBit_log2 no)
    simp [execute,emit,inspect,direct,no,Source.compile,slot]
  | cons r rs ih =>
    rw [emit,execute,show _ &&& _ = _ from q.feed before r,ih]
    simp [direct]

theorem segment (before rs : List R) (a : A) :
    let z := execute q.compile (emit rs) (q.remaining before)
    (z.reply = some a ↔ q.Stable (before ++ rs) a) ∧
      z.state = q.remaining (before ++ rs) ∧ z.trace = direct rs z.state := by
  rw [lowering]
  exact ⟨q.exact _ _,rfl,rfl⟩

/-- Having a publishable value cannot discharge a pending host loan.
The direct trace counts receiver operations only. -/
theorem safe_segment {loans : Lifetime.Loans} {first last : Lifetime.State}
    {events : List Lifetime.Event} (host : Lifetime.Run loans first events last)
    (safe : Lifetime.Safe loans first) (before rs : List R) (a : A) :
    let z := execute q.compile (emit rs) (q.remaining before)
    (z.reply = some a ↔ q.Stable (before ++ rs) a) ∧ z.trace = direct rs z.state ∧
      Lifetime.Safe loans last ∧ ∀ k ∈ first.live, ∀ u ∈ loans k, u ∈ last.retired →
        Lifetime.Event.cqe k false ∈ events :=
  ⟨(segment q before rs a).1,(segment q before rs a).2.2,host.preserves_safe safe,
    fun _ pending _ borrowed => Lifetime.retirement_requires_terminal host safe pending borrowed⟩

end Koto.Wake
