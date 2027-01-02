import Proof.Audit
import SourceInference

/-! A join tree has one principal payload scheme. When can a compiler
    forget the chosen instance before interpreting the policy table? -/
namespace Koto.SourceSelection.Reports
open Principal OutcomeJoin

/-- Each hole in a constructor scheme is independent. Combining two
    reports constrains corresponding positions to the same type. -/
def combine (c : Scheme → Scheme → Scheme) (p q : Option Scheme) : Option Scheme := do
  return c (← p) (← q)

def meet : Scheme → Scheme → Option Scheme
  | .fresh, b => some b
  | a, .fresh => some a
  | .unit, .unit => some .unit
  | .bool, .bool => some .bool
  | .prod a b, .prod c d => combine .prod (meet a c) (meet b d)
  | .sum a b, .sum c d => combine .sum (meet a c) (meet b d)
  | _, _ => none

def admits (s : Option Scheme) (t : Ty) := ∃ p, s = some p ∧ p.fits t = true

theorem combine_spec (p q : Option Scheme) (t : Ty) :
    (admits (combine .prod p q) t ↔
      match t with | .prod a b => admits p a ∧ admits q b | _ => False) ∧
    (admits (combine .sum p q) t ↔
      match t with | .sum a b => admits p a ∧ admits q b | _ => False) := by
  cases p <;> cases q <;> cases t <;> simp [combine,admits,Scheme.fits]

theorem meet_spec (p q : Scheme) (t : Ty) :
    admits (meet p q) t ↔ p.fits t = true ∧ q.fits t = true := by
  have some_iff (a : Scheme) (t : Ty) : admits (some a) t ↔ a.fits t = true := by simp [admits]
  have no (t : Ty) : ¬ admits none t := by simp [admits]
  induction p generalizing q t with
  | prod a b l r | sum a b l r =>
    cases q <;> try simp only [meet,some_iff,Scheme.fits,and_true]
    all_goals cases t <;> simp [no,(combine_spec ..).1, (combine_spec ..).2,
      Scheme.fits,l,r,and_left_comm,and_assoc]
  | _ => cases q <;> cases t <;> simp [meet,some_iff,no,Scheme.fits]

def witness : Scheme → Ty
  | .fresh | .unit => .unit
  | .bool => .bool
  | .prod a b => .prod (witness a) (witness b)
  | .sum a b => .sum (witness a) (witness b)

theorem inhabited (p : Scheme) : p.fits (witness p) = true := by
  induction p <;> simp_all [witness,Scheme.fits]

inductive Tree where
  | ok | blocked | more
  | fail (v : Expr)
  | join (a b : Tree)

inductive Accept (t : Ty) : Tree → Prop where
  | ok : Accept t .ok
  | blocked : Accept t .blocked
  | more : Accept t .more
  | fail : Typed v (.sum .bool t) → Accept t (.fail v)
  | join : Accept t a → Accept t b → Accept t (.join a b)

/-- Infer the right summand of Bool + t. All control constructors
    leave it free. A mismatched report makes inference fail. -/
def inferTree : Tree → Option Scheme
  | .ok | .blocked | .more => some .fresh
  | .fail (.inl (.lit _)) => some .fresh
  | .fail (.inr v) => some (infer v)
  | .fail _ => none
  | .join a b => do meet (← inferTree a) (← inferTree b)

theorem leaf (v : Expr) (t : Ty) :
    admits (inferTree (.fail v)) t ↔ Typed v (.sum .bool t) := by
  rw [← Principal.principal]
  cases v with
  | inl a => cases a <;> simp [admits,inferTree,infer,Scheme.fits]
  | _ => simp [admits,inferTree,infer,Scheme.fits]

theorem principal (e : Tree) (t : Ty) : admits (inferTree e) t ↔ Accept t e := by
  induction e with
  | ok => exact ⟨fun _ => .ok,fun _ => ⟨_,rfl,rfl⟩⟩
  | blocked => exact ⟨fun _ => .blocked,fun _ => ⟨_,rfl,rfl⟩⟩
  | more => exact ⟨fun _ => .more,fun _ => ⟨_,rfl,rfl⟩⟩
  | fail v => rw [leaf]; exact ⟨Accept.fail,fun h => by cases h; assumption⟩
  | join a b left right =>
    have both : Accept t (.join a b) ↔ Accept t a ∧ Accept t b :=
      ⟨fun h => by cases h; constructor <;> assumption,fun h => .join h.1 h.2⟩
    rw [both,← left,← right]
    cases ha : inferTree a <;> cases hb : inferTree b <;>
      simp [inferTree,ha,hb,meet_spec,show ∀ z, admits (some z) t ↔ z.fits t = true by
        simp [admits],show ¬ admits none t by simp [admits]]

theorem instances (e : Tree) : (∃ p, inferTree e = some p) ↔ ∃ t, Accept t e := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨witness p,(principal _ _).mp ⟨p,h,inhabited p⟩⟩
  · rintro ⟨t,d⟩
    obtain ⟨p,h,_⟩ := (principal _ _).mpr d
    exact ⟨p,h⟩

variable {π : Policy} {t u : Ty} {e : Tree}

/-- Source reduction with the policy fixed at one ground carrier. -/
inductive Eval (π : Policy) (t : Ty) : Tree → Outcome (Carrier t) → Prop where
  | ok : Eval π t .ok .ok
  | blocked : Eval π t .blocked .wouldBlock
  | more : Eval π t .more .errMore
  | fail (a : Carrier t) : Eval π t (.fail a.val) (.fail a)
  | join : Eval π t a x → Eval π t b y →
      Eval π t (.join a b) (OutcomeJoin.join (π.algebra t) (π.conflict t) x y)

def fold (π : Policy) (t : Ty) : Tree → Option (Outcome (Carrier t))
  | .ok => some .ok
  | .blocked => some .wouldBlock
  | .more => some .errMore
  | .fail v =>
      if ok : (infer v).fits (.sum .bool t) = true then some (.fail ⟨v,Principal.sound ok⟩)
      else none
  | .join a b => do return OutcomeJoin.join (π.algebra t) (π.conflict t) (← fold π t a) (← fold π t b)

theorem fold_spec : fold π t e = some v ↔ Eval π t e v := by
  constructor
  · induction e generalizing v with
    | ok => intro h; cases Option.some.inj h; exact .ok
    | blocked => intro h; cases Option.some.inj h; exact .blocked
    | more => intro h; cases Option.some.inj h; exact .more
    | fail a =>
      rw [fold]
      split
      · rename_i ok
        intro h
        cases Option.some.inj h
        exact .fail ⟨a,Principal.sound ok⟩
      · intro h; contradiction
    | join a b left right =>
      simp only [fold,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
      rintro ⟨x,p,y,q,rfl⟩
      exact .join (left p) (right q)
  · intro h
    induction h with
    | ok | blocked | more => rfl
    | fail a => simp [fold,Principal.complete a.property]
    | join _ _ l r => simp [fold,l,r]

theorem evaluates (π : Policy) : (∃ v, Eval π t e v) ↔ Accept t e := by
  constructor
  · rintro ⟨v,h⟩
    induction h with
    | ok => exact .ok
    | blocked => exact .blocked
    | more => exact .more
    | fail a => exact .fail a.property
    | join _ _ l r => exact .join l r
  · intro h
    induction h with
    | ok => exact ⟨_,.ok⟩
    | blocked => exact ⟨_,.blocked⟩
    | more => exact ⟨_,.more⟩
    | fail h => exact ⟨_,.fail ⟨_,h⟩⟩
    | join _ _ l r =>
      obtain ⟨_,x⟩ := l
      obtain ⟨_,y⟩ := r
      exact ⟨_,.join x y⟩

def erase (x : Outcome (Carrier t)) := x.map Subtype.val

theorem erased {x : Outcome (Carrier t)} {y : Outcome (Carrier u)} :
    erase x = erase y ↔ Related (fun a b => a.val = b.val) x y := by
  constructor
  · cases x <;> cases y <;> simp [erase,Outcome.map] <;> first | constructor | exact fun h => .fail h
  · intro h; cases h <;> simp_all [erase,Outcome.map]

/-- Every related pair of reports has a single source spelling. This
    gives necessity without assuming the context can quote a policy. -/
theorem quote_pair {x : Outcome (Carrier t)} {y : Outcome (Carrier u)}
    (π : Policy) (h : Related (fun a b => a.val = b.val) x y) :
    ∃ e, Eval π t e x ∧ Eval π u e y := by
  cases h with
  | ok => exact ⟨_,.ok,.ok⟩
  | wouldBlock => exact ⟨_,.blocked,.blocked⟩
  | errMore => exact ⟨_,.more,.more⟩
  | @fail a b eq =>
    have right := Eval.fail (π := π) b
    rw [← eq] at right
    exact ⟨_,.fail a,right⟩

def Same (π : Policy) (t u : Ty) :=
  ∀ e x y, Eval π t e x → Eval π u e y → erase x = erase y

def Compatible (π : Policy) (t u : Ty) :=
  Agrees π t u id ∧ erase (π.conflict t).result = erase (π.conflict u).result

/-- Two local tests characterize agreement on trees of arbitrary depth.
    A failing test always has a counterexample with just two leaves. -/
theorem local_iff (π : Policy) (t u : Ty) : Same π t u ↔ Compatible π t u := by
  let R : Carrier t → Carrier u → Prop := fun a b => a.val = b.val
  have tests : Compatible π t u ↔
      Preserves (Related R) (join (π.algebra t) (π.conflict t))
        (join (π.algebra u) (π.conflict u)) := by
    rw [related_join_iff,Compatible,erased]
    constructor
    · rintro ⟨f,c⟩
      exact ⟨fun {a x b y} ax by' => f a b x y ax by',c⟩
    · rintro ⟨f,c⟩
      exact ⟨fun a b x y ax by' => f ax by',c⟩
  rw [tests]
  constructor
  · intro same a x b y ax by'
    obtain ⟨p,l,r⟩ := quote_pair π ax
    obtain ⟨q,m,n⟩ := quote_pair π by'
    exact erased.mp (same (.join p q) _ _ (.join l m) (.join r n))
  · intro merge e x y left right
    apply erased.mpr
    induction left generalizing y with
    | ok => cases right; exact .ok
    | blocked => cases right; exact .wouldBlock
    | more => cases right; exact .errMore
    | fail a =>
      generalize eq : a.val = v at right
      cases right
      exact .fail eq
    | join _ _ l r =>
      cases right with
      | join p q => exact merge (l _ p) (r _ q)

/-- Pick an inhabitant to witness the existence of a compiler. This
    choice is sound for all instances exactly under the tests below. -/
def realize (π : Policy) (e : Tree) : Option (Outcome Expr) := do
  let p ← inferTree e
  return erase (← fold π (witness p) e)

def Correct (π : Policy) (f : Tree → Option (Outcome Expr)) :=
  (∀ e, f e = none ↔ ¬ ∃ t, Accept t e) ∧
  ∀ e t x, Eval π t e x → f e = some (erase x)

theorem realizes (π : Policy) (laws : ∀ t u, Compatible π t u) : Correct π (realize π) := by
  have selected (e : Tree) (p : Scheme) (h : inferTree e = some p) :
      ∃ x, Eval π (witness p) e x ∧ realize π e = some (erase x) := by
    obtain ⟨x,ev⟩ := (evaluates π).mpr ((principal e _).mp ⟨p,h,inhabited p⟩)
    exact ⟨x,ev,by simp [realize,h,fold_spec.mpr ev]⟩
  constructor
  · intro e
    rw [← instances]
    cases h : inferTree e with
    | none => simp [realize,h]
    | some p =>
      obtain ⟨_,_,ok⟩ := selected e p h
      simp [ok]
  · intro e t x ev
    obtain ⟨p,h⟩ := (instances e).mpr ⟨t,(evaluates π).mp ⟨x,ev⟩⟩
    obtain ⟨y,run,ok⟩ := selected e p h
    rw [ok,(local_iff π _ _).mpr (laws _ _) e y x run ev]

theorem compiler_iff (π : Policy) : (∃ f, Correct π f) ↔ ∀ t u, Compatible π t u := by
  constructor
  · rintro ⟨f,_,result⟩ t u
    apply (local_iff π t u).mp
    intro e x y l r
    exact Option.some.inj ((result e t x l).symm.trans (result e u y r))
  · exact fun h => ⟨realize π,realizes π h⟩

theorem counterexample : ¬ ∃ f, Correct table f := by
  intro h
  have agree := (compiler_iff _).mp h .unit .bool
  have all := (forget_iff table .unit .bool).mpr
    (fun a b c d ac bd => congrArg onError (agree.1 a b c d ac bd))
  exact Bool.noConfusion (all exampleQuery true false ambiguous.2.1 ambiguous.2.2)

def uniform : Policy where
  algebra _ := OutcomeJoin.Source.flat ⟨.inl (.lit true),.inl .lit⟩
  conflict _ := .defer

theorem uniform_compatible (t u : Ty) : Compatible uniform t u := by
  refine ⟨?_,rfl⟩
  intro a b c d ac bd
  have eq : a = b ↔ c = d := by rw [Subtype.ext_iff,Subtype.ext_iff,ac,bd]
  simp only [uniform,OutcomeJoin.Source.flat,eq,id]
  split
  · exact ac
  · rfl

theorem uniform_correct : Correct uniform (realize uniform) :=
  realizes uniform uniform_compatible

def mixed : Policy where
  algebra := uniform.algebra
  conflict t := if t = .unit then .defer else .progress

theorem conflict_needed : (∀ t u, Agrees mixed t u id) ∧ ¬ ∃ f, Correct mixed f := by
  refine ⟨fun t u => (uniform_compatible t u).1,fun h => ?_⟩
  have bad := ((compiler_iff _).mp h .unit .bool).2
  contradiction

theorem inconsistent : inferTree (.join (.fail (.inr .unit)) (.fail (.inr (.lit false)))) = none :=
  rfl

/-- A closed report expression with a fixed observer can be folded into
    a typed initial value. Compare every possible source derivation. -/
def emit (π : Policy) (observe : Outcome Expr → Bool) (t : Ty) (e : Tree) :
    Option (SourceEntry.Body Bool) :=
  (fold π t e).map fun v => .pure (.lit (observe (erase v))) (fun _ => True)

theorem specializes (π : Policy) (observe : Outcome Expr → Bool)
    (h : Accept t e) (I : Kernel.Interface Bool) (D : SourceEntry.Definitions Bool)
    (s : Sequence.State) :
    ∃ p, emit π observe t e = some p ∧
      SourceEntry.Derive I Γ s p ⟨SourceEntry.empty,fun _ => True,s⟩ ∧
      ∀ b, Kernel.inspect D.lower p.lower = .done b ↔
        ∃ v, Eval π t e v ∧ observe (erase v) = b := by
  obtain ⟨v,run⟩ := (evaluates π).mpr h
  have chosen := fold_spec.mpr run
  refine ⟨.pure (.lit (observe (erase v))) (fun _ => True),by simp [emit,chosen],
    .pure (.lit trivial),fun b => ?_⟩
  change Kernel.Decision.done (observe (erase v)) = .done b ↔ _
  constructor
  · exact fun eq => ⟨v,run,Kernel.Decision.done.inj eq⟩
  · rintro ⟨y,ev,obs⟩
    cases Option.some.inj (chosen.symm.trans (fold_spec.mpr ev))
    exact congrArg _ obs

/-- The open continuation may itself perform operations or change
    session state. The specialized report contributes no new effect. -/
theorem bind_report (π : Policy) (observe : Outcome Expr → Bool) (h : Accept t e)
    {I : Kernel.Interface Bool} (D : SourceEntry.Definitions Bool)
    (tail : SourceEntry.Derive I [(fun _ => True)] s q X) :
    ∃ v p, Eval π t e v ∧ emit π observe t e = some p ∧
      SourceEntry.Derive I [] s (.bind p q) X ∧
      SourceEntry.Contract I D (.bind p q) (q.sub (Kernel.single (observe (erase v)))) ∧
      Kernel.Step D.lower (SourceEntry.Body.bind p q).lower
        (q.sub (Kernel.single (observe (erase v)))).lower := by
  obtain ⟨v,ev⟩ := (evaluates π).mpr h
  let p : SourceEntry.Body Bool := .pure (.lit (observe (erase v))) (fun _ => True)
  have step : SourceEntry.Contract I D (.bind p q) (q.sub (Kernel.single (observe (erase v)))) :=
    .pureBind rfl
  have typed : SourceEntry.Derive I [] s p ⟨SourceEntry.empty,fun _ => True,s⟩ :=
    .pure (.lit trivial)
  have effects : SourceEntry.union SourceEntry.empty X.effects = X.effects := by
    funext o state
    exact propext (or_iff_right (fun h => h))
  refine ⟨v,p,ev,by simp [emit,p,fold_spec.mpr ev],?_,step,step.lower⟩
  simpa only [SourceEntry.seq,effects] using SourceEntry.Derive.bind typed tail

/-- Every Boolean observation of a report can use the very same
    source body at either instance exactly when the local tests pass. -/
theorem context_iff (π : Policy) (t u : Ty) :
    (∀ e, Accept t e → Accept u e → ∀ observe,
      emit π observe t e = emit π observe u e) ↔ Compatible π t u := by
  rw [← local_iff]
  constructor
  · intro all e x y l r
    have eq := all e ((evaluates π).mp ⟨x,l⟩) ((evaluates π).mp ⟨y,r⟩)
      (fun z => decide (erase x = z))
    simpa [emit,fold_spec.mpr l,fold_spec.mpr r,eq_comm] using eq
  · intro same e a b observe
    obtain ⟨x,l⟩ := (evaluates π).mpr a
    obtain ⟨y,r⟩ := (evaluates π).mpr b
    simp [emit,fold_spec.mpr l,fold_spec.mpr r,same e x y l r]

/-- Sharing through a fixed continuation. The Boolean test is free
    to inspect every field of the report, but later code may erase the
    resulting distinction. Check the two instances before sharing. -/
def ShareThrough (π : Policy) (t u : Ty) (k : Bool → B) :=
  ∀ e x y, Eval π t e x → Eval π u e y → ∀ observe : Outcome Expr → Bool,
    k (observe (erase x)) = k (observe (erase y))

theorem share_iff (π : Policy) (t u : Ty) (k : Bool → B) :
    ShareThrough π t u k ↔ Compatible π t u ∨ k false = k true := by
  rw [← local_iff]
  constructor
  · intro agree
    by_cases constant : k false = k true
    · exact .inr constant
    left
    intro e x y l r
    by_cases eq : erase x = erase y
    · exact eq
    have h := agree e x y l r (fun z => decide (z = erase y))
    exact (constant (by simpa [eq] using h)).elim
  · rintro (same | constant) e x y l r observe
    · rw [same e x y l r]
    · cases observe (erase x) <;> cases observe (erase y) <;> first | rfl | exact constant | exact constant.symm

/-- A closed report supplies a flag among other ordinary inputs.
    A single returned handle is independent of the selected instance
    for this entire family of consumers. -/
theorem handle_sharing (π : Policy) (t u : Ty) {s : LexicalOwnership.Schema}
    (σ : OwnershipPlan.Assignment) (flags : Bool → List Bool)
    (size : ∀ b, (flags b).length = n)
    (body : SourceData.Has (SourceData.inputs s n) p (.token k) Δ) :
    ShareThrough π t u (fun b => SourceData.eval (SourceData.args σ s (flags b)) p) := by
  obtain ⟨_,_,_,_,result⟩ := SourceData.select body
  apply (share_iff ..).mpr
  exact .inr ((result σ _ (size false)).trans (result σ _ (size true)).symm)

/-- Both branches leave the same caller. Exchanging the two results
    still makes the mixed-control policy observable. -/
theorem ordered_pair :
    ¬ ShareThrough mixed .unit .bool
      (fun b => SourceData.eval (SourceData.args SourceData.names SourceType.Calls.schema [b])
        SourceData.Test.swap) := by
  rw [share_iff]
  rintro (compat | same)
  · have h := compat.2
    contradiction
  · exact SourceData.Test.pair_changes.2 same

#koto_audit share_iff
#koto_audit handle_sharing
#koto_audit ordered_pair

#koto_audit meet_spec
#koto_audit principal
#koto_audit instances
#koto_audit fold_spec
#koto_audit evaluates
#koto_audit local_iff
#koto_audit compiler_iff
#koto_audit counterexample
#koto_audit uniform_correct
#koto_audit conflict_needed
#koto_audit inconsistent
#koto_audit specializes
#koto_audit bind_report
#koto_audit context_iff

end Koto.SourceSelection.Reports
