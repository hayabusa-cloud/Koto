import Proof.Audit

/-! Which worlds, answers and input values must a local proof test? -/
namespace Koto.Examples.Indices

variable {E : Type} (extendsTo : E → E → Prop)

def Stable (P : Nat → E → Prop) : Prop :=
  ∀ n e m f, m ≤ n → extendsTo e f → P n e → P m f

def AllTests (P : Nat → E → Prop) (n : Nat) (e : E) : Prop :=
  ∀ m f, m ≤ n → extendsTo e f → P m f

theorem stable_tests (trans : ∀ a b c, extendsTo a b → extendsTo b c → extendsTo a c)
    (P : Nat → E → Prop) : Stable extendsTo (AllTests extendsTo P) := by
  intro n e m f lower more tests j g least most
  exact tests j g (Nat.le_trans least lower) (trans e f g more most)

/-- Among stable predicates this is the weakest sufficient condition for
    passing the local test, including the current world itself. -/
theorem greatest (refl : ∀ e, extendsTo e e) (P C : Nat → E → Prop)
    (stable : Stable extendsTo C) :
    (∀ n e, C n e → AllTests extendsTo P n e) ↔ (∀ n e, C n e → P n e) := by
  constructor
  · intro tests n e h
    exact tests n e h n e (Nat.le_refl _) (refl e)
  · intro localTest n e h m f lower more
    exact localTest m f (stable n e m f lower more h)

def Input (n evidence : Nat) (a b : Bool) : Prop :=
  a = b ∨ (n ≤ 1 ∧ 0 < evidence)

theorem input_stable (a b) : Stable (· ≤ ·) (fun n e => Input n e a b) := by
  intro n e m f lower more h
  rcases h with equal | ⟨small, known⟩
  · exact Or.inl equal
  · exact Or.inr ⟨Nat.le_trans lower small, Nat.lt_of_lt_of_le known more⟩

theorem input_equivalence (n e) : Equivalence (Input n e) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun eq => Or.inl eq.symm) Or.inr
  trans h k := by
    rcases h with rfl | already
    · exact k
    · exact Or.inr already

def sender (b : Bool) : Branch.Program :=
  .seq (.send (.bool b)) (.seq .close (.pure .unit))

theorem sender_typed (b) :
    Branch.Typed (sender b) ⟨[],some (.send .bool .end)⟩ ⟨.unit,⟨[],none⟩⟩ :=
  .seq .send (.seq .close .pure)

def Passes (n e : Nat) : Prop :=
  ∀ a b, Input n e a b → HandlerCut.frontier (sender a) = HandlerCut.frontier (sender b)

theorem passes_iff (n e) : Passes n e ↔ 1 < n ∨ e = 0 := by
  constructor
  · intro passes
    by_cases large : 1 < n
    · exact Or.inl large
    · cases e with
      | zero => exact Or.inr rfl
      | succ e =>
        have clash := passes true false (Or.inr ⟨by omega, Nat.zero_lt_succ e⟩)
        cases clash
  · intro enough a b input
    rcases input with rfl | ⟨small,known⟩
    · rfl
    · rcases enough with large | rfl <;> omega

/-- Separate tests along the two axes both pass. One smaller positive
    index together with one additional persistent fact exposes the send. -/
theorem mixed_corner :
    (∀ m, m ≤ 2 → Passes m 0) ∧ (∀ f, 0 ≤ f → Passes 2 f) ∧
    ¬ AllTests (· ≤ ·) Passes 2 0 := by
  refine ⟨fun m _ => (passes_iff m 0).mpr (Or.inr rfl),
    fun f _ => (passes_iff 2 f).mpr (Or.inl (by decide)), ?_⟩
  intro all
  have impossible := (passes_iff 1 1).mp (all 1 1 (by decide) (by decide))
  omega

namespace Instantiation

open RecursiveFunctions (Term Ty Typed Value SourceRun Move Step)

def callback : Ty := .arr .unit .unit
def identity : Term := .lam (.var 0)
def returns : Term := .lam .unit
def useResult (f x : Term) : Term := .app (.app f x) .unit

theorem typing_scope :
    Typed [] identity (.arr callback callback) ∧
    ¬ Typed [] identity (.arr (.var 0) callback) := by
  refine ⟨.lam (.var rfl), ?_⟩
  intro h
  cases h with
  | lam body =>
    cases body with
    | var entry => cases entry

private theorem probe_typed (input : Typed [] x callback) :
    Typed [] (useResult identity x) .unit :=
  .app (.app typing_scope.1 input) .unit

private theorem stuck_on_self (run : SourceRun cost t v) (self : Step t t) : v = t := by
  induction run with
  | nil => rfl
  | cons move _ ih =>
    obtain rfl := RecursiveFunctions.deterministic move.step self
    exact ih self

/-- The abstract variable may relate every pair of closed callback values.
    Calling the returned callback is a single, well-typed result observation. -/
theorem concrete_probe :
    Typed [] (useResult identity returns) .unit ∧
    Typed [] (useResult identity RecursiveFunctions.loop) .unit ∧
    SourceRun 2 (useResult identity returns) .unit ∧
    (∀ cost v, SourceRun cost (useResult identity RecursiveFunctions.loop) v → ¬ Value v) := by
  refine ⟨probe_typed (.lam .unit), probe_typed (RecursiveFunctions.loop_type _ _), ?_, ?_⟩
  · have first : Move 1 (useResult identity returns) (.app returns .unit) :=
      .fn (.beta .lam)
    have second : Move 1 (.app returns .unit) .unit := .beta .unit
    exact SourceRun.cons first (SourceRun.cons second .nil)
  · intro cost v run value
    cases run with
    | nil => cases value
    | cons first tail =>
      have entry : Step (useResult identity RecursiveFunctions.loop)
          (.app RecursiveFunctions.loop .unit) := .fn (.beta .recFun)
      cases RecursiveFunctions.deterministic first.step entry
      have self := RecursiveFunctions.loop_unfold (x := Term.unit) Value.unit
      have eq := stuck_on_self tail self
      exact value.no_step (eq ▸ self)

end Instantiation

namespace Answers
open Kernel Kernel.Relational Kernel.Relational.Sequencing

/-- Both frames expect a Boolean. One returns the answer and the other
    returns true regardless of what the caller supplied. -/
def echo : Term Bool := .ret (.var 0)
def yes : Term Bool := .ret (.lit true)
def allow : Gate Bool Unit := ⟨fun _ _ => true,fun _ _ _ _ => true⟩

def ask (k : Term Bool) : Term Bool := .bind (.perform .ask (.lit true)) k

theorem typed (I : Interface Bool) (s : Sequence.State)
    (input : I.input .ask true) (all : ∀ b, I.answer .ask b) :
    Typed I [] (fun _ _ => True) s (ask echo) (I.answer .ask) s ∧
    Typed I [] (fun _ _ => True) s (ask yes) (I.answer .ask) s :=
  ⟨.bind (.perform (.lit input) trivial) (.ret (.var rfl)),
   .bind (.perform (.lit input) trivial) (.ret (.lit (all true)))⟩

def waiting (h : Installed.Host) (k : Term Bool) : Node Bool Unit :=
  ⟨.parked .ask true [.bind k],⟨(),0,1⟩,h⟩

def replied (h : Installed.Host) (a : Bool) : Node Bool Unit :=
  ⟨.active (.ret (.lit a)),⟨(),1,0⟩,h⟩

variable (P : Program Bool) (loans : Lifetime.Loans) (h : Installed.Host)

theorem save (k : Term Bool) :
    advance P allow loans ⟨.active (ask k),⟨(),0,1⟩,h⟩ .save = some (waiting h k) := rfl

theorem resume (k : Term Bool) (b : Bool) :
    advance P allow loans (waiting h k) (.resume 0 () b) =
      some (attach k (replied h b)) := rfl

private theorem unchanged (cs : List (Label Bool Unit))
    (run : execute P allow loans (replied h true) cs = some x) :
    ∃ j, x = replied j true := by
  induction cs generalizing h with
  | nil => exact ⟨_,(Option.some.inj run).symm⟩
  | cons c cs ih =>
    rw [execute,Option.bind_eq_some_iff] at run
    obtain ⟨_,step,tail⟩ := run
    cases c with
    | silent | save | resume => contradiction
    | io e =>
      cases e with
      | poll => contradiction
      | host e =>
        simp only [advance,replied,Option.map_eq_some_iff] at step
        obtain ⟨_,_,rfl⟩ := step
        exact ih _ tail

local notation "R" => sameRunner P allow loans

/-- After one legal answer, all future observations agree, even if the
    owner takes further steps before the return is consumed. -/
theorem after_true (n : Nat) :
    Agree R n (attach echo (replied h true)) (attach yes (replied h true)) := by
  have same (j : Installed.Host) (m : Nat) : Agree R m (replied j true) (replied j true) :=
    Nodes.bounded (Programs.diagonal P) (g := allow) (f := allow)
      ⟨rfl,by intros; subst_vars; rfl⟩ (fun _ _ eq => eq)
      (.atCut (.active (diagonal (answer true)))) _ _
  apply sufficient (same h n)
  intro cs x y v u _ reached left right
  obtain ⟨j,rfl⟩ := unchanged P loans h _ reached.left
  have inputs : cs.map Command.left = cs.map Command.right := by
    apply List.map_congr_left
    intro c _
    obtain ⟨_,_,pair⟩ := c
    cases pair with
    | resume e => cases e; rfl
    | _ => rfl
  obtain ⟨a,b⟩ := reached
  rw [inputs] at a
  have eq : y = replied j true := Option.some.inj (b.symm.trans a)
  subst y
  change some true = some v at left
  change some true = some u at right
  cases left
  cases right
  exact same j _

/-- The shared current readout and the matching true transition cannot
    discharge the test for false, even at a single unit of visible cost. -/
theorem before_answer (n : Nat) :
    read P id (waiting h echo) = read P id (waiting h yes) ∧
    ¬ Agree R (n+1) (waiting h echo) (waiting h yes) := by
  refine ⟨rfl,?_⟩
  intro agree
  let no : Command (@Eq Bool) Unit :=
    ⟨.resume 0 () false,.resume 0 () false,.resume rfl⟩
  let go : Command (@Eq Bool) Unit := ⟨.silent,.silent,.silent⟩
  have both := (bounded_iff _).mp agree [no,go] (Nat.succ_le_succ (Nat.zero_le n))
  have eq : Observation.returned false = Observation.returned true :=
    congrArg Prod.fst (Option.some.inj both)
  cases eq

#koto_audit typed
#koto_audit save
#koto_audit resume
#koto_audit after_true
#koto_audit before_answer

end Answers

namespace HostBound
open Kernel Kernel.Internal Koto.Observation Koto.Observation.Inspection

variable {V W : Type} {P : Program V} {g : Gate V W} {loans : Lifetime.Loans}
  {t : Clock W} {h : Installed.Host} {k n : Nat} {p : Term V}

local notation "M" => machine P g loans

/-- A certificate for a chain of internal instructions ending in a return. -/
inductive Chain (P : Program V) : Term V → Nat → Prop where
  | done {p a} : inspect P p = .done a → Chain P p 0
  | next {p q n} : inspect P p = .next q → Chain P q n → Chain P p (n+1)

private theorem path (run : Chain P p n) :
    ∃ z, Delay M ⟨.active p,t,h⟩ n z := by
  induction run with
  | done => exact ⟨_,.nil⟩
  | next step _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.cons (by simp [machine,advance,step]) tail⟩

private theorem bound (run : Chain P p n)
    (delay : Delay M ⟨.active p,t,h⟩ i z) : i ≤ n := by
  induction run generalizing i with
  | done eq =>
    cases delay with
    | nil => exact Nat.le_refl 0
    | cons step => simp [machine,advance,eq] at step
  | next eq _ ih =>
    cases delay with
    | nil => exact Nat.zero_le _
    | cons step tail =>
      simp [machine,advance,eq] at step
      subst_vars
      exact Nat.succ_le_succ (ih tail)

private theorem remains (run : Chain P p n)
    (cut : Cut M ⟨.active p,t,h⟩ es z) :
    ∃ q m j, z = ⟨.active q,t,j⟩ ∧ Chain P q m ∧ m ≤ n := by
  induction cut with
  | start => exact ⟨_,_,_,rfl,run,Nat.le_refl _⟩
  | silent _ a ih =>
    obtain ⟨q,m,j,rfl,ok,le⟩ := ih
    cases ok with
    | done eq => simp [machine,advance,eq] at a
    | next eq tail =>
      simp [machine,advance,eq] at a
      exact ⟨_,_,_,a.symm,tail,Nat.le_of_succ_le le⟩
  | @event _ _ c _ _ a ih =>
    obtain ⟨q,m,j,rfl,ok,le⟩ := ih
    obtain ⟨ne,step⟩ := a
    cases c with
    | silent => contradiction
    | resume => contradiction
    | save =>
      cases ok with
      | done eq => simp [advance,eq] at step
      | next eq => simp [advance,eq] at step
    | io e =>
      cases e with
      | poll =>
        cases ok with
        | done eq => simp [advance,eq] at step
        | next eq => simp [advance,eq] at step
      | host =>
        simp only [advance,Option.map_eq_some_iff] at step
        obtain ⟨_,_,rfl⟩ := step
        exact ⟨_,_,_,rfl,ok,le⟩

theorem chain_iff (run : Chain P p n) :
    Realizable (observe M (probe P id)) ⟨.active p,t,h⟩ (Node V W) k ↔ n ≤ k := by
  rw [node_iff]
  constructor
  · intro lim
    obtain ⟨_,d⟩ := path (g := g) (loans := loans) (t := t) (h := h) run
    exact lim .start d
  · intro le es u i v cut delay
    obtain ⟨_,_,_,rfl,suffix,less⟩ := remains run cut
    exact Nat.le_trans (bound suffix delay) (Nat.le_trans less le)

def decidePath (f : Nat → Bool) : Term Nat :=
  .branch f (.var 0) (.bind (.ret (.lit 0)) (.ret (.lit 0))) (.ret (.lit 0))

theorem typed (I : Interface Nat) (s : Sequence.State) (f : Nat → Bool) :
    Typed I [fun _ => True] (fun _ _ => False) s (decidePath f) (fun _ => True) s :=
  .branch (A := fun _ => True) (.var rfl)
    (.bind (A := fun _ => True) (.ret (.lit trivial)) (.ret (.lit trivial)))
    (.ret (.lit trivial))

variable (prog : Program Nat) (gate : Gate Nat W) (debt : Lifetime.Loans)
  (time : Clock W) (host : Installed.Host)

def admits (D : Nat → Prop) (f : Nat → Bool) (k : Nat) :=
  ∀ i, D i →
    Realizable (observe (machine prog gate debt) (probe prog id))
      ⟨.active ((decidePath f).sub (single i)),time,host⟩ (Node Nat W) k

local notation "accepts" => admits prog gate debt time host

theorem open_iff (D : Nat → Prop) (f : Nat → Bool) (k : Nat) :
    accepts D f k ↔ ∀ i, D i → (if f i then 2 else 1) ≤ k := by
  have cost (i : Nat) :
      Chain prog ((decidePath f).sub (single i)) (if f i then 2 else 1) := by
    cases eq : f i with
    | false =>
      exact .next (q := .ret (.lit 0))
        (by simp [decidePath,Term.sub,Atom.sub,single,inspect,Atom.read,eq]) (.done rfl)
    | true =>
      exact .next (q := .bind (.ret (.lit 0)) (.ret (.lit 0)))
        (by simp [decidePath,Term.sub,Atom.sub,single,inspect,Atom.read,eq])
        (.next (q := .ret (.lit 0)) rfl (.done rfl))
  exact forall_congr' fun i => imp_congr_right fun _ => chain_iff (cost i)

theorem safe_two (D : Nat → Prop) (f : Nat → Bool) : accepts D f 2 := by
  rw [open_iff]
  intro i _
  split <;> decide

/-- Samples of the constantly false callback certify one step exactly
    when every possible input has been examined. -/
theorem samples_iff (D : Nat → Prop) (seen : List Nat) :
    (∀ f, (∀ i ∈ seen, f i = false) → accepts D f 1) ↔ ∀ i, D i → i ∈ seen := by
  constructor
  · intro all i ok
    apply Decidable.byContradiction
    intro missing
    let f := fun j => decide (j = i)
    have looks : ∀ j ∈ seen, f j = false := by
      intro j member
      have ne : j ≠ i := by rintro rfl; exact missing member
      simp [f,ne]
    have fast := (open_iff prog gate debt time host D f 1).mp (all f looks) i ok
    simp [f] at fast
  · intro cover f agree
    rw [open_iff]
    intro i ok
    simp [agree i (cover i ok)]

/-- An arbitrary state space and a query chosen after each reply.
    Only finite accepting runs are recorded. Rejection or divergence
    needs no accepting derivation. -/
inductive Accept {X : Type} (step : X → Option (Nat × (Bool → X))) (f : Nat → Bool) :
    X → List Nat → Prop where
  | yes : step x = none → Accept step f x []
  | ask : step x = some (i,next) → Accept step f (next (f i)) rest →
      Accept step f x (i :: rest)

variable {X : Type} {step : X → Option (Nat × (Bool → X))} {start : X} {seen : List Nat}

theorem replay {f g : Nat → Bool} (run : Accept step f start seen)
    (agree : ∀ i ∈ seen, g i = f i) : Accept step g start seen := by
  induction run with
  | yes h => exact .yes h
  | @ask x i next rest h _ ih =>
    apply Accept.ask h
    rw [agree i (by simp)]
    exact ih (fun j hj => agree j (List.mem_cons_of_mem i hj))

theorem required (D : Nat → Prop)
    (sound : ∀ f xs, Accept step f start xs → accepts D f 1)
    (run : Accept step (fun _ => false) start seen) : ∀ i, D i → i ∈ seen :=
  (samples_iff prog gate debt time host D seen).mp
    (fun f h => sound f seen (replay run h))

/-- A sound checker limited to calls cannot even accept this single
    fast callback on an unbounded domain. It may use unbounded memory
    and need not terminate on any of the other inputs. -/
theorem no_finite_test
    (sound : ∀ f xs, Accept step f start xs → accepts (fun _ => True) f 1)
    (run : Accept step (fun _ => false) start seen) : False := by
  have all := required prog gate debt time host _ sound run
  have mem : seen.sum+1 ∈ seen := all _ trivial
  have small (xs : List Nat) (i : Nat) (h : i ∈ xs) : i ≤ xs.sum := by
    induction xs with
    | nil => contradiction
    | cons j xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | tail
      · omega
      · have := ih tail
        omega
  exact Nat.not_succ_le_self _ (small _ _ mem)

/-- A proved upper bound admits the same worker at any larger budget.
    The action, simulation and initial rank are unchanged. -/
theorem relax {X E Y : Type} {S : Machine X E} {x : X} (ok : Realizable S x Y n)
    (fits : n ≤ k) : Realizable S x Y k := by
  obtain ⟨act,y,R,i,det,sim,start⟩ := ok
  exact ⟨act,y,R,i,det,⟨fun h => Nat.le_trans (sim.bound h) fits,
    sim.decrease,sim.progress,sim.forward,sim.backward⟩,start⟩

/-- With two steps available, admission never calls the predicate.
    A tighter budget is checked against the declared input domain. -/
def admitFinite (xs : List Nat) (f : Nat → Bool) (k : Nat) : Bool :=
  if 2 ≤ k then true
  else xs.all fun i => decide ((if f i then 2 else 1) ≤ k)

theorem finite_iff (D : Nat → Prop) (xs : List Nat) (f : Nat → Bool) (k : Nat)
    (cover : ∀ i, D i ↔ i ∈ xs) :
    admitFinite xs f k = true ↔ accepts D f k := by
  rw [open_iff]
  unfold admitFinite
  split
  · exact iff_of_true rfl (by intro i _; split <;> omega)
  · simp only [List.all_eq_true,decide_eq_true_eq,cover]

#guard admitFinite [] (fun _ => true) 0
#guard admitFinite [0,1] (fun i => i == 2) 1
#guard !admitFinite [0,1,2] (fun i => i == 2) 1
#guard admitFinite [0,1,2] (fun i => i == 2) 2

#koto_audit relax
#koto_audit finite_iff
#koto_audit chain_iff
#koto_audit typed
#koto_audit open_iff
#koto_audit safe_two
#koto_audit samples_iff
#koto_audit replay
#koto_audit required
#koto_audit no_finite_test
end HostBound

#koto_audit stable_tests
#koto_audit greatest
#koto_audit input_stable
#koto_audit input_equivalence
#koto_audit sender_typed
#koto_audit passes_iff
#koto_audit mixed_corner
#koto_audit Instantiation.typing_scope
#koto_audit Instantiation.concrete_probe

end Koto.Examples.Indices
