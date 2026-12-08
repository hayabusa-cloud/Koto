import Proof.LexicalOwnership
import Proof.Execution

/-! Normalize lexical ownership at compile time. A plan records where returned and
    residual handles come from and the order in which the host must release the rest. -/
namespace Koto.OwnershipPlan

open Ground (Ty Val)
open Sequence (Resource Kind)
open LexicalOwnership (Row Schema Pat Term Eval names shape check)

deriving instance DecidableEq for Ground.Val

structure Plan (t : Ty) where
  value : Val t
  residual : Row
  releases : List Resource
  deriving DecidableEq

/-- Kind-preserving substitution of physical identities. It does not rename source variables. -/
abbrev Assignment := Kind → Nat → Nat

def handle (σ : Assignment) (r : Resource) : Resource := ⟨r.kind, σ r.kind r.name⟩

def value (σ : Assignment) : Val t → Val t
  | .unit => .unit
  | .token (k := k) n => .token (σ k n)
  | .pair a b => .pair (value σ a) (value σ b)

def row (σ : Assignment) (s : Row) : Row := s.map (fun (x,r) => (x, handle σ r))

def Plan.assign (p : Plan t) (σ : Assignment) : Plan t :=
  ⟨OwnershipPlan.value σ p.value, row σ p.residual, p.releases.map (handle σ)⟩

@[simp] private theorem row_names (σ : Assignment) (s : Row) : names (row σ s) = names s := by
  simp [row, names, List.map_map, Function.comp_def]

@[simp] private theorem row_append (σ : Assignment) (a b : Row) : row σ (a++b) = row σ a ++ row σ b :=
  List.map_append

private theorem pattern_assign (p : Pat t) (v : Val t) (σ : Assignment) :
    row σ (p.bind v) = p.bind (value σ v) := by
  induction p <;> cases v <;> simp_all [Pat.bind, value, row, handle]

theorem substitute (d : Eval .lexical s e v out freed) (σ : Assignment) :
    Eval .lexical (row σ s) e (value σ v) (row σ out) (freed.map (handle σ)) := by
  induction d with
  | unit => exact .unit
  | get pre post x n k fresh =>
    simpa [row, value, handle] using
      (Eval.get (sc := .lexical) (row σ pre) (row σ post) x (σ k n) k (by simpa using fresh))
  | pair _ _ left right => simpa [value] using Eval.pair left right
  | bind p distinct fresh _ _ closed rhs body =>
    rw [row_append, pattern_assign] at body
    simpa using Eval.bind (sc := .lexical) p distinct (by simpa using fresh) rhs body
      (by simpa [LexicalOwnership.Scope.exit] using closed)
  | release _ ih => simpa [handle, value] using Eval.release ih

/-- Remove the first lexical occurrence, exactly as in the source lookup judgment. -/
private def takeHandle (x : Nat) (k : Kind) : Row → Option (Nat × Row)
  | [] => none
  | (y,r) :: rest =>
    if x = y then if r.kind = k then some (r.name,rest) else none
    else (takeHandle x k rest).map (fun (n,out) => (n,(y,r)::out))

private theorem take_get (pre post : Row) (h : x ∉ names pre) :
    takeHandle x k (pre ++ (x,⟨k,n⟩)::post) = some (n,pre++post) := by
  induction pre with
  | nil => simp [takeHandle]
  | cons entry pre ih =>
    obtain ⟨y,r⟩ := entry
    have fresh : x ≠ y ∧ x ∉ names pre := by simpa [names] using h
    simp [takeHandle, fresh.1, ih fresh.2]

/-- Evaluate only origin flow and the release word. Lexical admission is checked separately. -/
def evaluate : Term t → Row → Option (Plan t)
  | .unit, s => some ⟨.unit,s,[]⟩
  | .get (k := k) x, s => (takeHandle x k s).map fun (n,out) => ⟨.token n,out,[]⟩
  | .pair a b, s => do
    let l ← evaluate a s
    let r ← evaluate b l.residual
    return ⟨.pair l.value r.value,r.residual,l.releases ++ r.releases⟩
  | .bind p rhs body, s => do
    let l ← evaluate rhs s
    let r ← evaluate body (p.bind l.value ++ l.residual)
    return ⟨r.value,r.residual,l.releases ++ r.releases⟩
  | .release (k := k) e, s => do
    let r ← evaluate e s
    let .token n := r.value
    return ⟨.unit,r.residual,r.releases ++ [⟨k,n⟩]⟩

theorem eval_plan (d : Eval .lexical s e v out freed) : evaluate e s = some ⟨v,out,freed⟩ := by
  induction d with
  | unit => rfl
  | get pre post x n k fresh => simp [evaluate, take_get _ _ fresh]
  | pair _ _ left right => simp [evaluate,left,right]
  | bind _ _ _ _ _ _ rhs body => simp [evaluate,rhs,body]
  | release _ ih => simp [evaluate,ih]

/-- Distinct lexical input names stand for independent resources of their declared kinds. -/
def origins (s : Schema) : Row := s.map (fun (x,k) => (x,⟨k,x⟩))

@[simp] theorem shape_origins (s : Schema) : shape (origins s) = s := by
  simp [shape, origins, List.map_map, Function.comp_def]

/-- Admission excludes an unspent pattern variable even if evaluation can produce raw data. -/
def compile (e : Term t) (s : Schema) : Option (Plan t) := do
  let _ ← check e s
  evaluate e (origins s)

theorem compile_spec (e : Term t) (s : Schema) (p : Plan t) :
    compile e s = some p ↔ Eval .lexical (origins s) e p.value p.residual p.releases := by
  obtain ⟨v,out,freed⟩ := p
  constructor
  · intro compiled
    obtain ⟨schema,ok,raw⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨w,r,l,d,_⟩ := LexicalOwnership.check_realizes e (origins s) (by simpa using ok)
    cases Option.some.inj ((eval_plan d).symm.trans raw)
    exact d
  · intro d
    have ok := d.checks
    rw [shape_origins] at ok
    simp [compile,ok,eval_plan d]

/-- The origin plan gives exactly the observable source behavior at every assignment,
    including the concrete identities in products and the order of releases. -/
theorem instantiate {e : Term t} {s : Schema} {p : Plan t} (ok : compile e s = some p)
    (σ : Assignment) (actual : Plan t) :
    Eval .lexical (row σ (origins s)) e actual.value actual.residual actual.releases ↔
      actual = p.assign σ := by
  have source := substitute ((compile_spec e s p).mp ok) σ
  constructor
  · intro d
    obtain ⟨v,r,l⟩ := actual
    exact Option.some.inj ((eval_plan d).symm.trans (eval_plan source))
  · rintro rfl; exact source

/-- Interpret an origin in the caller's lexical input. Only its declared keys are used. -/
def assignment (s : Row) : Assignment := fun _ x => ((s.lookup x).map Resource.name).getD 0

private theorem lookup_member {s : Row} (unique : (names s).Nodup) (member : (x,r) ∈ s) :
    s.lookup x = some r := by
  induction s with
  | nil => cases member
  | cons entry tail ih =>
    obtain ⟨y,q⟩ := entry
    have fresh : y ∉ names tail ∧ (names tail).Nodup := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | later
    · cases same; simp
    · have ne : x ≠ y := by rintro rfl; exact fresh.1 (List.mem_map_of_mem (f:=Prod.fst) later)
      simp [List.lookup_cons,beq_false_of_ne ne,ih fresh.2 later]

theorem represents (s : Row) (unique : (names s).Nodup) :
    row (assignment s) (origins (shape s)) = s := by
  change (((s.map _).map _).map _) = s
  simp only [List.map_map]
  apply Eq.trans (b := s.map id) _ (List.map_id _)
  apply List.map_congr_left
  intro a member
  obtain ⟨x,⟨k,n⟩⟩ := a
  change (x, (⟨k,assignment s k x⟩ : Resource)) = (x,⟨k,n⟩)
  simp [assignment, lookup_member unique member]

theorem compile_admitted (e : Term t) (s : Schema) :
    (∃ p, compile e s = some p) ↔ ∃ out, check e s = some out := by
  constructor
  · rintro ⟨p,h⟩; exact ⟨_,by simpa using ((compile_spec ..).mp h).checks⟩
  · rintro ⟨out,h⟩
    obtain ⟨v,r,l,deriv,_⟩ := LexicalOwnership.check_realizes e (origins s) (by simpa using h)
    exact ⟨⟨v,r,l⟩,(compile_spec ..).mpr deriv⟩

/-- Distinct lexical names give a physically admissible experiment with independent inputs. -/
theorem distinct_origins {s : Schema} (distinct : (s.map Prod.fst).Nodup) :
    ((origins s).map Prod.snd).Nodup := by
  induction s with
  | nil => simp [origins]
  | cons head tail ih =>
    obtain ⟨x,k⟩ := head
    have h := List.nodup_cons.mp distinct
    refine List.nodup_cons.mpr ⟨?_,ih h.2⟩
    intro member
    obtain ⟨⟨y,j⟩,mem,same⟩ := List.mem_map.mp (by simpa [origins,List.map_map,Function.comp_def] using member :
       (⟨k,x⟩ : Resource) ∈ tail.map (fun p => ⟨p.2,p.1⟩))
    cases same
    exact h.1 (List.mem_map_of_mem (f:=Prod.fst) mem)

/-- Equality is decided on one independent input and is complete for observations of
    returned handles, the caller row and every release in order on unique physical inputs. -/
theorem exact {s : Schema} (fresh : (s.map Prod.fst).Nodup) {e f : Term t}
    (pe : compile e s = some p) (qf : compile f s = some q) :
    p = q ↔ ∀ actual : Row, shape actual = s → (actual.map Prod.snd).Nodup → ∀ v out releases,
      (Eval .lexical actual e v out releases ↔ Eval .lexical actual f v out releases) := by
  constructor
  · rintro rfl actual sh _ v out releases
    have namesOK : (names actual).Nodup := by simpa [← sh] using fresh
    have init : row (assignment actual) (origins s) = actual := sh ▸ represents actual namesOK
    have le := instantiate pe (assignment actual) (⟨v,out,releases⟩ : Plan t)
    have ri := instantiate qf (assignment actual) (⟨v,out,releases⟩ : Plan t)
    rw [init] at le ri
    exact le.trans ri.symm
  · intro same
    have serves := (same (origins s) (shape_origins s) (distinct_origins fresh) _ _ _).mp
      ((compile_spec ..).mp pe)
    exact Option.some.inj (((compile_spec ..).mpr serves).symm.trans qf)

private theorem remove_locals {locals mid out : Row} (sub : out.Sublist (locals ++ mid))
    (closed : ∀ a ∈ locals, a ∉ out) : out.Sublist mid := by
  induction locals generalizing out with
  | nil => exact sub
  | cons a rest ih =>
    cases sub with
    | cons _ shorter => exact ih shorter (fun b mem => closed b (List.mem_cons_of_mem _ mem))
    | cons_cons _ _ => exact False.elim (closed a List.mem_cons_self List.mem_cons_self)

/-- Outgoing caller entries retain both their physical identity and their order. -/
theorem residual_sublist (d : Eval .lexical input e v out freed) : out.Sublist input := by
  induction d with
  | unit => exact List.Sublist.refl _
  | get pre post x n k _ => exact (List.sublist_cons_self _ post).append_left pre
  | pair _ _ left right => exact right.trans left
  | bind p distinct fresh rhs body closed left right =>
    apply List.Sublist.trans _ left
    apply remove_locals right
    intro a localEntry outerEntry
    have hx := List.mem_map_of_mem (f:=Prod.fst) localEntry
    rw [← LexicalOwnership.names, p.names_bind] at hx
    exact closed a.1 hx (List.mem_map_of_mem (f:=Prod.fst) outerEntry)
  | release _ ih => exact ih

/-- Compose separately compiled plans by wiring the returned value and the outer
    residual to the body's origin names. Only the release words are sequenced. -/
def plug (pat : Pat a) (p : Plan a) (q : Plan b) : Plan b :=
  let r := q.assign (assignment (pat.bind p.value ++ p.residual))
  ⟨r.value,r.residual,p.releases ++ r.releases⟩

theorem compile_bind {s : Schema} (unique : (s.map Prod.fst).Nodup) (pat : Pat a)
    (distinct : pat.locals.Nodup) (fresh : ∀ x ∈ pat.locals, x ∉ s.map Prod.fst)
    (lhs : compile rhs s = some p)
    (body : compile e (pat.declarations ++ shape p.residual) = some q)
    (closed : ∀ x ∈ pat.locals, x ∉ names q.residual) :
    compile (.bind pat rhs e) s = some (plug pat p q) := by
  have left := (compile_spec ..).mp lhs
  let inputs := pat.bind p.value ++ p.residual
  have namesS : names (origins s) = s.map Prod.fst := by simp [names,origins,List.map_map,Function.comp_def]
  have leftSub := (residual_sublist left).map Prod.fst
  have entryNames : names inputs = pat.locals ++ names p.residual := by
    change names (_ ++ _) = _; simp only [names, List.map_append]; rw [← LexicalOwnership.names,pat.names_bind]
  have uniqueInputs : (names inputs).Nodup := by
    rw [entryNames, List.nodup_append]
    exact ⟨distinct,(namesS ▸ unique : (names (origins s)).Nodup).sublist leftSub,
      fun x hx y hy eq => fresh x hx (namesS ▸ leftSub.subset (eq ▸ hy))⟩
  have sh : shape inputs = pat.declarations ++ shape p.residual := by
    change shape (_ ++ _) = _; rw [LexicalOwnership.shape_append,LexicalOwnership.shape_bind]
  have right := substitute ((compile_spec ..).mp body) (assignment inputs)
  rw [← sh, represents inputs uniqueInputs] at right
  apply (compile_spec ..).mpr
  exact .bind pat distinct (namesS ▸ fresh) left right (by simpa [plug,Plan.assign,LexicalOwnership.Scope.exit] using closed)

private theorem filter_by_keys {input out : Row} (sub : out.Sublist input)
    (unique : (input.map Prod.snd).Nodup) (keep : Resource → Bool)
    (ok : ∀ r ∈ input.map Prod.snd, keep r = true ↔ r ∈ out.map Prod.snd) :
    input.filter (fun x => keep x.2) = out := by
  induction sub with
  | slnil => rfl
  | @cons kept tail a sub ih =>
    have fresh := List.nodup_cons.mp unique
    have drop : keep a.2 = false := by
      cases h : keep a.2 with
      | false => rfl
      | true => exact False.elim (fresh.1 ((sub.map Prod.snd).subset ((ok _ List.mem_cons_self).mp h)))
    simpa [List.filter_cons,drop] using ih fresh.2 (fun r m => ok r (List.mem_cons_of_mem _ m))
  | @cons_cons kept tail a sub ih =>
    have fresh := List.nodup_cons.mp unique
    have head : keep a.2 = true := (ok _ List.mem_cons_self).mpr List.mem_cons_self
    have rest (r) (member : r ∈ tail.map Prod.snd) : keep r = true ↔ r ∈ kept.map Prod.snd := by
      have ne : r ≠ a.2 := by rintro rfl; exact fresh.1 member
      simpa [List.map_cons,ne] using ok r (List.mem_cons_of_mem _ member)
    simp [head,ih fresh.2 rest]

/-- Reconstruct the entire caller row from the return value and the release word.
    Physical uniqueness makes the complement a set; filtering preserves caller order. -/
def leftover (input : Row) (v : Val t) (freed : List Resource) : Row :=
  input.filter (fun entry => decide (LexicalOwnership.weight entry.2 v = 0 ∧ entry.2 ∉ freed))

theorem recover_residual (d : Eval .lexical s e v out freed) (unique : (s.map Prod.snd).Nodup) :
    leftover s v freed = out := by
  unfold leftover
  apply filter_by_keys (residual_sublist d) unique (fun r => decide (LexicalOwnership.weight r v = 0 ∧ r ∉ freed))
  intro r present
  have upper := List.nodup_iff_count.mp unique r
  have positive := List.count_pos_iff.mpr present
  have conservation := d.conserves r
  unfold LexicalOwnership.count at conservation
  simp only [decide_eq_true_eq, ← List.count_pos_iff]
  omega

/-- The residual needed to compile a continuation is reconstructible. These two
    components suffice to decide all caller observations of an admitted program. -/
def Plan.observation (p : Plan t) := (p.value,p.releases)

theorem observation_complete {s : Schema} (fresh : (s.map Prod.fst).Nodup)
    {e f : Term t} (left : compile e s = some p) (right : compile f s = some q) :
    p.observation = q.observation ↔ p = q := by
  constructor
  · obtain ⟨v,r,l⟩ := p; obtain ⟨w,o,h⟩ := q
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have a := recover_residual ((compile_spec ..).mp left) (distinct_origins fresh)
    have b := recover_residual ((compile_spec ..).mp right) (distinct_origins fresh)
    cases a.symm.trans b; rfl
  · rintro rfl; rfl

theorem observed_iff {s : Schema} (fresh : (s.map Prod.fst).Nodup)
    {e f : Term t} (left : compile e s = some p) (right : compile f s = some q) :
    p.observation = q.observation ↔ ∀ actual : Row, shape actual = s →
      (actual.map Prod.snd).Nodup → ∀ v freed,
      ((∃ out, Eval .lexical actual e v out freed) ↔ ∃ out, Eval .lexical actual f v out freed) := by
  constructor
  · intro same actual sh uq v l
    have behaves := (exact fresh left right).mp ((observation_complete fresh left right).mp same) actual sh uq
    exact exists_congr (fun out => behaves v out l)
  · intro same
    have input := (compile_spec ..).mp left
    obtain ⟨out,d⟩ := (same _ (shape_origins s) (distinct_origins fresh) _ _).mp ⟨p.residual,input⟩
    have other := (compile_spec ..).mp right
    have aligned : (⟨p.value,out,p.releases⟩ : Plan _) = q :=
      Option.some.inj ((eval_plan d).symm.trans (eval_plan other))
    have seen := congrArg Plan.observation aligned
    exact seen

/-- Decide admitted programs on a schema with distinct input names. -/
def equivalent? (s : Schema) (e f : Term t) : Option Bool := do
  let p ← compile e s
  let q ← compile f s
  if (s.map Prod.fst).Nodup then return decide (p.observation = q.observation) else none

theorem equivalent_iff (fresh : (s.map Prod.fst).Nodup) {e f : Term t}
    (pe : compile e s = some p) (qf : compile f s = some q) :
    equivalent? s e f = some true ↔ ∀ actual : Row, shape actual = s →
      (actual.map Prod.snd).Nodup → ∀ v out releases,
      (Eval .lexical actual e v out releases ↔ Eval .lexical actual f v out releases) := by
  simpa [equivalent?,pe,qf,fresh] using (observation_complete fresh pe qf).trans (exact fresh pe qf)

/-- Only committed releases remove authority. Every other token stays in the host's original order. -/
def remaining (owned releases : List Resource) := releases.foldl List.erase owned

def instructions (releases : List Resource) : Sequence.Flat :=
  ⟨releases.map Sequence.Action.release, .unit⟩

private theorem enough_tail {owned rs : List Resource} {a : Resource} (h : ∀ r : Resource, (a::rs).count r ≤ owned.count r) :
    ∀ r : Resource, rs.count r ≤ (owned.erase a).count r := by
  intro r; have bound := h r
  by_cases eq : r=a
  · subst r; simp at bound ⊢; omega
  · simpa [List.count_cons,beq_false_of_ne (Ne.symm eq),List.count_erase_of_ne eq] using bound

private theorem release_typed (rs owned : List Resource) (sess : Option Sequence.Session)
    (h : ∀ r, rs.count r ≤ owned.count r) : Sequence.Typed (instructions rs).raise
      ⟨owned,sess⟩ ⟨.unit,⟨remaining owned rs,sess⟩⟩ := by
  induction rs generalizing owned with
  | nil => exact .pure
  | cons a rest ih =>
    have bound := h a
    have mem : a ∈ owned := List.count_pos_iff.mp (by simp at bound; omega)
    exact .seq (.release mem) (ih (owned.erase a) (enough_tail h))

private theorem remaining_count (rs owned : List Resource) (r : Resource)
    (h : ∀ t, rs.count t ≤ owned.count t) :
    (remaining owned rs).count r + rs.count r = owned.count r := by
  induction rs generalizing owned with
  | nil => simp [remaining]
  | cons a rest ih =>
    have tail := ih (owned.erase a) (enough_tail h)
    have bound := h r
    change (remaining (owned.erase a) rest).count r + (a::rest).count r = owned.count r
    by_cases eq : r=a
    · subst r; simp at tail bound ⊢; omega
    · simp [List.count_cons,beq_false_of_ne (Ne.symm eq)] at bound ⊢; simpa [List.count_erase_of_ne eq] using tail

/-- A source release contributes exactly one host instruction, even when its operand
    first evaluates a nested cleanup. All binding and product constructors are static. -/
def releaseCount : Term t → Nat
  | .unit | .get _ => 0
  | .pair a b | .bind _ a b => releaseCount a + releaseCount b
  | .release operand => releaseCount operand + 1

theorem release_count (d : Eval .lexical s e v out freed) : freed.length = releaseCount e := by
  induction d <;> simp_all [releaseCount]

theorem instruction_count (ok : compile e s = some p) (σ : Assignment) :
    (instructions (p.assign σ).releases).code.length = releaseCount e := by
  simpa [instructions,Plan.assign] using release_count ((compile_spec ..).mp ok)

/-- A checked lexical execution supplies the actual release operands to the ordinary
    endpoint machine. Its post-state retains both returned handles and caller leftovers. -/
theorem endpoint (d : Eval .lexical s e v out releases) (unique : (s.map Prod.snd).Nodup)
    (sess : Option Sequence.Session) :
    Sequence.check (instructions releases).raise ⟨s.map Prod.snd,sess⟩ =
      some ⟨.unit,⟨remaining (s.map Prod.snd) releases,sess⟩⟩ ∧
    ∀ r, (remaining (s.map Prod.snd) releases).count r =
      LexicalOwnership.weight r v + LexicalOwnership.count r out := by
  have enough (r : Resource) : releases.count r ≤ (s.map Prod.snd).count r := by
    have c := d.conserves r; unfold LexicalOwnership.count at c; omega
  refine ⟨Sequence.check_iff.mpr ⟨unique,release_typed _ _ sess enough⟩,?_⟩
  intro r; have before := remaining_count _ _ r enough
  have conserve := d.conserves r; unfold LexicalOwnership.count at conserve ⊢; omega

/-- An arbitrary direct cost on release actions gives exactly the same cost after
    compilation. Names, pairs and binds generate zero endpoint instructions. -/
theorem cost (p : Plan t) (σ : Assignment) (charge : Sequence.Action → Nat) :
    (Sequence.lower (instructions (p.assign σ).releases).raise).actionCost charge =
      (p.releases.map (fun r => charge (.release (handle σ r)))).sum := by
  simp [Sequence.lower_raise,Sequence.Flat.actionCost,instructions,Plan.assign,List.map_map,Function.comp_def]

/-- Every observed prefix of the installed release word preserves the source's endpoint
    judgment, distinct physical ownership and all outstanding keyed loans. -/
theorem host_prefix {s : Row} (fresh : (names s).Nodup) (unique : (s.map Prod.snd).Nodup)
    (ok : compile e (shape s) = some p) (sess : Option Sequence.Session)
    (run : Execution.Run loans
      ⟨⟨(instructions (p.assign (assignment s)).releases).raise,⟨s.map Prod.snd,sess⟩⟩,{}⟩ events last) :
    let frees := (p.assign (assignment s)).releases
    last.source.state.WF ∧
    Sequence.Typed last.source.program last.source.state ⟨.unit,⟨remaining (s.map Prod.snd) frees,sess⟩⟩ ∧
    Lifetime.Safe loans last.lifetime ∧ Lifetime.WellFormed last.lifetime ∧ Execution.Owned loans last ∧
    ∃ target, Sequence.MachineRun ⟨instructions frees,0,⟨s.map Prod.snd,sess⟩⟩
      (events.flatMap Execution.Event.observations) target ∧ target.view = last.source := by
  have d := (instantiate ok (assignment s) (p.assign (assignment s))).mpr rfl
  rw [represents s fresh] at d
  have h := Execution.checked_execution_preserves (endpoint d unique sess).1 run
  obtain ⟨m,lowered,view⟩ := run.lowered
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,m,by simpa [Sequence.start,Sequence.lower_raise] using lowered,view⟩

end Koto.OwnershipPlan
