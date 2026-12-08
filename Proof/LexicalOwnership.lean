import Proof.Ground

/-! Source names and token identities are distinct. A pattern introduces
    temporary names for components of a value. The caller receives a value
    and an outer residual. Release is the only operation recorded here. -/
namespace Koto.LexicalOwnership

open Ground (Ty Val)
open Sequence (Kind Resource)

abbrev Row := List (Nat × Resource)
def names (s : Row) := s.map Prod.fst
def count (r : Resource) (s : Row) := (s.map Prod.snd).count r

inductive Pat : Ty → Type where
  | unit : Pat .unit
  | handle (x : Nat) : Pat (.resource k)
  | pair : Pat a → Pat b → Pat (.prod a b)

def Pat.locals : Pat t → List Nat
  | .unit => []
  | .handle x => [x]
  | .pair p q => p.locals ++ q.locals

def Pat.bind : {t : Ty} → Pat t → Val t → Row
  | _, .unit, .unit => []
  | .resource k, .handle x, .token n => [(x, ⟨k,n⟩)]
  | _, .pair p q, .pair a b => p.bind a ++ q.bind b

def weight (r : Resource) : {t : Ty} → Val t → Nat
  | _, .unit => 0
  | .resource k, .token n => if (⟨k,n⟩ : Resource) == r then 1 else 0
  | _, .pair a b => weight r a + weight r b

theorem Pat.names_bind (p : Pat t) (v : Val t) : names (p.bind v) = p.locals := by
  induction p <;> cases v <;> simp_all [Pat.bind, Pat.locals, names]

theorem Pat.count_bind (p : Pat t) (v : Val t) (r : Resource) :
    count r (p.bind v) = weight r v := by
  induction p <;> cases v <;> simp_all [Pat.bind, weight, count, List.count_cons]

inductive Term : Ty → Type where
  | unit : Term .unit
  | get (x : Nat) : Term (.resource k)
  | pair : Term a → Term b → Term (.prod a b)
  | bind : Pat a → Term a → Term b → Term b
  | release : Term (.resource k) → Term .unit

inductive Scope where
  | uncheckedExit | lexical

def Scope.exit : Scope → List Nat → Row → Prop
  | .uncheckedExit, _, _ => True
  | .lexical, locals, out => ∀ x ∈ locals, x ∉ names out

inductive Eval (sc : Scope) : {t : Ty} → Row → Term t → Val t → Row → List Resource → Prop where
  | unit : Eval sc s .unit .unit s []
  | get (pre post : Row) (x n : Nat) (k : Kind) (lookup : x ∉ names pre) :
      Eval sc (pre ++ (x,⟨k,n⟩) :: post) (.get x) (.token (k := k) n) (pre ++ post) []
  | pair : Eval sc s a v mid l → Eval sc mid b w out r →
      Eval sc s (.pair a b) (.pair v w) out (l ++ r)
  | bind (p : Pat a) (distinct : p.locals.Nodup) (fresh : ∀ x ∈ p.locals, x ∉ names s) :
      Eval sc s rhs v mid l → Eval sc (p.bind v ++ mid) body w out r →
      sc.exit p.locals out → Eval sc s (.bind p rhs body) w out (l ++ r)
  | release {k : Kind} {e : Term (.resource k)} : Eval sc s e (.token n) out freed →
      Eval sc s (.release e) .unit out (freed ++ [⟨k,n⟩])

/-- Both scope policies conserve tokens. Checking the exit also ensures
    that every residual name belongs to the caller's scope. -/
theorem Eval.conserves (d : Eval sc input e v out freed) (r : Resource) :
    count r input = weight r v + count r out + freed.count r := by
  induction d with
  | unit => simp [weight]
  | get => simp [count, weight, List.count_cons]; omega
  | pair _ _ left right => simp [weight]; omega
  | bind p _ _ _ _ _ rhs body =>
    have hc (l m : Row) : count r (l ++ m) = count r l + count r m := by simp [count]
    rw [hc, Pat.count_bind] at body
    simp only [List.count_append]
    omega
  | release _ ih => simp [weight, List.count_cons] at *; omega

theorem Eval.outer_names (d : Eval .lexical input e v out freed) : names out ⊆ names input := by
  induction d with
  | unit => exact List.Subset.refl _
  | get pre post x n k _ =>
    simp only [names, List.map_append, List.map_cons]
    intro i h
    rw [List.mem_append] at h ⊢
    exact h.imp_right (List.mem_cons_of_mem _)
  | pair _ _ left right => exact right.trans left
  | bind p _ _ _ _ close rhs body =>
    intro x h
    have atEntry := body h
    simp only [names, List.map_append, List.mem_append] at atEntry
    rcases atEntry with localName | outerName
    · exact False.elim (close x (p.names_bind _ ▸ localName) h)
    · exact rhs outerName
  | release _ ih => exact ih

theorem Eval.forget_scope (d : Eval .lexical input e v out freed) : Eval .uncheckedExit input e v out freed := by
  induction d with
  | unit => exact .unit
  | get pre post x n k lookup => exact .get pre post x n k lookup
  | pair _ _ left right => exact .pair left right
  | bind p distinct fresh _ _ _ rhs body => exact .bind p distinct fresh rhs body trivial
  | release _ ih => exact .release ih

theorem unit_residual (d : Eval sc input .unit v out freed) : out = input := by cases d; rfl

private theorem unit_body (d : Eval sc input (.bind p rhs .unit) w out freed) :
    ∃ v mid, out = p.bind v ++ mid ∧ sc.exit p.locals out := by
  cases d with
  | bind _ _ _ _ body ex => exact ⟨_, _, unit_residual body, ex⟩

theorem unused_local (hx : x ∈ p.locals) :
    ¬ Eval .lexical input (.bind p rhs .unit) w out freed := by
  intro d
  obtain ⟨v, mid, eq, closed⟩ := unit_body d
  apply closed x hx
  rw [eq]
  change x ∈ (p.bind v ++ mid).map Prod.fst
  rw [List.map_append]
  exact List.mem_append_left _ (p.names_bind v ▸ hx : x ∈ names (p.bind v))

private def fd (n : Nat) : Resource := ⟨.fd,n⟩
private def alias (a x : Nat) : Term .unit :=
  .bind (.handle (k := .fd) x) (.get a) .unit

theorem lost_name (a x n : Nat) (diff : x ≠ a) :
    Eval .uncheckedExit [(a,fd n)] (alias a x) .unit [(x,fd n)] [] ∧
    ¬ Eval .uncheckedExit [(a,fd n)] .unit .unit [(x,fd n)] [] ∧
    ¬ Eval .lexical [(a,fd n)] (alias a x) .unit [(x,fd n)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · apply Eval.bind (sc := .uncheckedExit) (.handle x) (by simp [Pat.locals]) (by simpa [Pat.locals, names] using diff)
      (.get [] [] a n .fd (by simp [names])) .unit trivial
  · intro d
    exact diff (by simpa [names] using congrArg names (unit_residual d))
  · intro d
    exact diff (by simpa [names] using d.outer_names (by simp [names] : x ∈ names [(x,fd n)]))

theorem return_same (a x n : Nat) (frame : Row) (fresh : x ∉ names ((a,fd n) :: frame)) :
    Eval .lexical ((a,fd n) :: frame) (.bind (.handle (k := .fd) x) (.get a) (.get (k := .fd) x))
      (.token n) frame [] := by
  apply Eval.bind (sc := .lexical) (.handle x) (by simp [Pat.locals]) (by simpa [Pat.locals, fd] using fresh)
      (.get [] frame a n .fd (by simp [names])) (.get [] frame x n .fd (by simp [names]))
  simpa [Scope.exit, Pat.locals] using (fun h => fresh (List.mem_cons_of_mem _ h) : x ∉ names frame)

/-- Evaluating the operand of the outer release can itself release a handle. -/
theorem release_order (a b n m : Nat) :
    Eval .lexical [(a,fd n),(b,fd m)]
      (.release (.bind .unit (.release (.get (k := .fd) a)) (.get (k := .fd) b)))
      .unit [] [fd n,fd m] := by
  exact .release (.bind .unit (by simp [Pat.locals]) (by simp [Pat.locals])
    (.release (.get [] [(b,fd m)] a n .fd (by simp [names])))
    (.get [] [] b m .fd (by simp [names])) (by simp [Scope.exit, Pat.locals]))

/-- The checker sees lexical variables and resource kinds. Physical handle
    identities, return values and release histories are execution data. -/
abbrev Schema := List (Nat × Kind)
def shape (s : Row) : Schema := s.map (fun entry => (entry.1,entry.2.kind))
def Pat.declarations : Pat t → Schema
  | .unit => []
  | .handle (k := k) x => [(x,k)]
  | .pair p q => p.declarations ++ q.declarations

theorem shape_bind (p : Pat t) (v : Val t) : shape (p.bind v) = p.declarations := by
  induction p <;> cases v <;> simp_all [shape, Pat.bind, Pat.declarations]

@[simp] theorem shape_names (s : Row) : (shape s).map Prod.fst = names s := by
  simp [shape, names, List.map_map, Function.comp_def]

theorem shape_append (a b : Row) : shape (a ++ b) = shape a ++ shape b := List.map_append

def lookup (x : Nat) (k : Kind) : Schema → Option Schema
  | [] => none
  | (y,j) :: rest =>
    if x = y then (if k = j then some rest else none)
    else List.cons (y,j) <$> lookup x k rest

theorem lookup_get (pre post : Row) (h : x ∉ names pre) :
    lookup x k (shape (pre ++ (x,⟨k,n⟩) :: post)) = some (shape (pre ++ post)) := by
  induction pre with
  | nil => simp [shape, lookup]
  | cons entry pre ih =>
    rcases entry with ⟨y,r⟩
    have fresh : x ≠ y ∧ x ∉ names pre := by simpa [names] using h
    simpa [shape, lookup, fresh.1] using congrArg (Option.map (List.cons (y,r.kind))) (ih fresh.2)

def check : {t : Ty} → Term t → Schema → Option Schema
  | _, .unit, s => some s
  | .resource k, .get x, s => lookup x k s
  | _, .pair a b, s => (check a s).bind (check b)
  | _, .release e, s => check e s
  | _, .bind p rhs body, s =>
    if p.locals.Nodup ∧ ∀ x ∈ p.locals, x ∉ s.map Prod.fst then
      let bodyResult := (check rhs s).bind (fun mid => check body (p.declarations ++ mid))
      bodyResult.filter (fun out => decide (∀ x ∈ p.locals, x ∉ out.map Prod.fst))
    else none

theorem bind_check :
    check (.bind p rhs body) s = some out ↔
      (p.locals.Nodup ∧ ∀ x ∈ p.locals, x ∉ s.map Prod.fst) ∧
      (∃ mid, check rhs s = some mid ∧ check body (p.declarations ++ mid) = some out) ∧
      (∀ x ∈ p.locals, x ∉ out.map Prod.fst) := by
  by_cases fresh : p.locals.Nodup ∧ ∀ x ∈ p.locals, x ∉ s.map Prod.fst
  · rw [check, ite_eq_left fresh, Option.filter_eq_some_iff, Option.bind_eq_some_iff]
    exact ⟨fun h => ⟨fresh,h.1,of_decide_eq_true h.2⟩,
      fun h => ⟨h.2.1,decide_eq_true h.2.2⟩⟩
  · rw [check, ite_eq_right fresh]
    constructor
    · intro h
      cases h
    · intro h
      exact (fresh h.1).elim

theorem Eval.checks (d : Eval .lexical s e v out freed) : check e (shape s) = some (shape out) := by
  induction d with
  | unit => rfl
  | get _ _ _ _ _ hit => exact lookup_get _ _ hit
  | pair _ _ a b => simp [check,a,b]
  | bind p distinct fresh _ _ closed rhs body =>
    apply bind_check.mpr
    exact ⟨⟨distinct, by simpa using fresh⟩, ⟨_,rhs,by simpa [shape_append,shape_bind] using body⟩,
      by simpa [Scope.exit] using closed⟩
  | release _ ih => exact ih

/-- Any concrete execution of an admitted term already satisfies every
    lexical exit. Rechecking names during execution contributes no behavior. -/
theorem Eval.of_checked (d : Eval .uncheckedExit s e v out freed) (ok : check e (shape s) = some result) :
    result = shape out ∧ Eval .lexical s e v out freed := by
  induction d generalizing result with
  | unit => exact ⟨(Option.some.inj ok).symm, .unit⟩
  | get pre post x n k hit =>
    exact ⟨Option.some.inj (ok.symm.trans (lookup_get pre post hit)), .get pre post x n k hit⟩
  | pair _ _ a b =>
    obtain ⟨_,ha,hb⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rfl,da⟩ := a ha
    obtain ⟨rfl,db⟩ := b hb
    exact ⟨rfl, .pair da db⟩
  | bind p distinct fresh _ _ _ rhs body =>
    obtain ⟨_, ⟨_,hr,hb⟩,closed⟩ := bind_check.mp ok
    obtain ⟨rfl,dr⟩ := rhs hr
    obtain ⟨rfl,db⟩ := body (by simpa [shape_append,shape_bind] using hb)
    exact ⟨rfl, .bind p distinct fresh dr db (by simpa [Scope.exit] using closed)⟩
  | release _ ih =>
    obtain ⟨rfl,dr⟩ := ih ok
    exact ⟨rfl, .release dr⟩

theorem erasure_exact (ok : check e (shape s) = some result) :
    Eval .uncheckedExit s e v out freed ↔ Eval .lexical s e v out freed :=
  ⟨fun d => (d.of_checked ok).2, Eval.forget_scope⟩

private theorem lookup_split (s : Row) (ok : lookup x k (shape s) = some result) :
    ∃ pre n post, s = pre ++ (x,⟨k,n⟩) :: post ∧ x ∉ names pre ∧ shape (pre ++ post) = result := by
  induction s generalizing result with
  | nil => simp [shape, lookup] at ok
  | cons entry rest ih =>
    obtain ⟨y,j,n⟩ := entry
    change (if x = y then (if k = j then some (shape rest) else none)
      else List.cons (y,j) <$> lookup x k (shape rest)) = some result at ok
    by_cases same : x = y
    · subst y
      by_cases kind : k = j
      · subst j
        exact ⟨[], n, rest, rfl, by simp [names], by simpa using ok⟩
      · simp [kind] at ok
    · rw [ite_eq_right same] at ok
      cases found : lookup x k (shape rest) with
      | none => simp [found] at ok
      | some tail =>
        rw [found] at ok
        have head : (y,j) :: tail = result := Option.some.inj ok
        obtain ⟨pre,m,post,rfl,free,rfl⟩ := ih found
        refine ⟨(y,⟨j,n⟩) :: pre,m,post,rfl,?_,?_⟩
        · simpa [names] using And.intro same free
        · exact head

/-- Every checker success executes for every assignment of physical identities
    to its input schema. The residual has exactly the inferred names and kinds. -/
theorem check_realizes (e : Term t) (s : Row) (ok : check e (shape s) = some result) :
    ∃ value out freed, Eval .lexical s e value out freed ∧ shape out = result := by
  induction e generalizing s result with
  | unit => exact ⟨.unit, s, [], .unit, Option.some.inj ok⟩
  | get x =>
    obtain ⟨pre,n,post,rfl,free,eq⟩ := lookup_split s ok
    exact ⟨_,_,[],.get pre post x n _ free,eq⟩
  | pair _ _ left right =>
    obtain ⟨_,ha,hb⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,mid,l,da,rfl⟩ := left s ha
    obtain ⟨w,out,r,db,eq⟩ := right mid hb
    exact ⟨.pair v w,out,l ++ r,.pair da db,eq⟩
  | bind p _ _ rhs body =>
    obtain ⟨⟨distinct,fresh⟩,⟨_,hr,hb⟩,closed⟩ := bind_check.mp ok
    obtain ⟨v,mid,l,dr,rfl⟩ := rhs s hr
    obtain ⟨w,out,r,db,rfl⟩ := body (p.bind v ++ mid) (by simpa [shape_append,shape_bind] using hb)
    exact ⟨w,out,l ++ r,.bind p distinct (by simpa using fresh) dr db
      (by simpa [Scope.exit] using closed),rfl⟩
  | release _ ih =>
    obtain ⟨v,out,freed,d,eq⟩ := ih s ok
    cases v
    exact ⟨.unit,out,_,.release d,eq⟩

end Koto.LexicalOwnership
