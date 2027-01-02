import Proof.OwnedContext

/-! Source arguments. Names and kinds determine admission. Identities and
    guard observations enter only at closing time. -/
namespace Koto.SourceEntry
open Sequence (Resource Kind)
open LexicalOwnership (Schema Term Pat Eval check lookup shape)
open OwnershipPlan (origins compile row Assignment)

inductive Take (x : Nat) (k : Kind) : Schema → Schema → Prop where
  | here : Take x k ((x,k) :: s) s
  | there : x ≠ y → Take x k s t → Take x k ((y,j) :: s) ((y,j) :: t)

theorem take_iff : Take x k s t ↔ lookup x k s = some t := by
  constructor
  · intro h
    induction h with
    | here => simp [lookup]
    | there ne _ ih => simp [lookup,ne,ih]
  · induction s generalizing t with
    | nil => simp [lookup]
    | cons a s ih =>
      obtain ⟨y,j⟩ := a
      rw [lookup]
      split
      · split
        · rintro h
          cases Option.some.inj h
          subst_vars
          exact .here
        · simp
      · intro found
        obtain ⟨_,ok,rfl⟩ := Option.map_eq_some_iff.mp found
        exact .there (by assumption) (ih ok)

/-- This phase transfers the result to the body. Release belongs to
    explicit actions of the computation, never to argument evaluation. -/
inductive Use : {t : Ground.Ty} → Schema → Term t → Schema → Prop where
  | unit : Use s .unit s
  | var : Take x k s t → Use s (.get (k := k) x) t
  | pair : Use s a u → Use u b t → Use s (.pair a b) t
  | bind (p : Pat a) : p.locals.Nodup → (∀ x ∈ p.locals, x ∉ s.map Prod.fst) →
      Use s e u → Use (p.declarations ++ u) body t →
      (∀ x ∈ p.locals, x ∉ t.map Prod.fst) → Use s (.bind p e body) t

def transfers : Term t → Bool
  | .unit | .get _ => true
  | .pair a b | .bind _ a b => transfers a && transfers b
  | .release _ => false

theorem check_iff {e : Term a} : Use s e t ↔ transfers e = true ∧ check e s = some t := by
  induction e generalizing s t with
  | unit =>
    simp only [transfers,check,true_and,Option.some.injEq]
    constructor
    · intro d; cases d; rfl
    · rintro rfl; exact .unit
  | get =>
    simp only [transfers,check,true_and,← take_iff]
    constructor
    · intro d; cases d; assumption
    · exact Use.var
  | pair _ _ l r =>
    simp only [transfers,Bool.and_eq_true,check,Option.bind_eq_some_iff]
    constructor
    · intro d
      cases d with
      | pair h j =>
        exact ⟨⟨(l.mp h).1,(r.mp j).1⟩,_,(l.mp h).2,(r.mp j).2⟩
    · rintro ⟨⟨u,v⟩,_,m,n⟩
      exact .pair (l.mpr ⟨u,m⟩) (r.mpr ⟨v,n⟩)
  | bind p _ _ l r =>
    rw [transfers,Bool.and_eq_true,LexicalOwnership.bind_check]
    constructor
    · intro d
      cases d with
      | bind _ nd fr h j ex =>
        exact ⟨⟨(l.mp h).1,(r.mp j).1⟩,⟨nd,fr⟩,⟨_,(l.mp h).2,(r.mp j).2⟩,ex⟩
    · rintro ⟨⟨u,v⟩,⟨nd,fr⟩,⟨_,m,n⟩,ex⟩
      exact .bind p nd fr (l.mpr ⟨u,m⟩) (r.mpr ⟨v,n⟩) ex
  | release =>
    constructor
    · intro d; cases d
    · simp [transfers]

theorem no_release {e : Term t} (d : Eval sc s e v out freed)
    (ok : transfers e = true) : freed = [] := by
  induction d with
  | unit | get => rfl
  | pair _ _ l r | bind _ _ _ _ _ _ l r =>
    simp only [transfers,Bool.and_eq_true] at ok
    rw [l ok.1,r ok.2,List.append_nil]
  | release => simp [transfers] at ok

/-- No plan or result is an input. The same schema selects a single
    symbolic origin for all admissible physical assignments. -/
theorem Use.plan {e : Term (.resource k)} (d : Use s e t) :
    ∃ x out, compile e s = some ⟨.token x,out,[]⟩ ∧ shape out = t := by
  obtain ⟨clean,h⟩ := check_iff.mp d
  obtain ⟨v,out,freed,ev,eq⟩ := LexicalOwnership.check_realizes e (origins s)
    (by simpa using h : check e (shape (origins s)) = some t)
  cases v
  cases no_release ev clean
  exact ⟨_,_,(OwnershipPlan.compile_spec ..).mpr ev,by first | exact eq | exact eq.symm⟩

/-- The source semantics performs the lexical pattern substitutions
    without consulting the static scope check. -/
theorem source_iff {e : Term (.resource k)}
    (plan : compile e s = some ⟨.token x,out,[]⟩) (σ : Assignment) :
    Eval .uncheckedExit (row σ (origins s)) e (.token n) rest l ↔
      n = σ k x ∧ rest = row σ out ∧ l = [] := by
  have chosen : Eval .lexical (row σ (origins s)) e (.token (σ k x)) (row σ out) [] :=
    (OwnershipPlan.instantiate plan σ _).mpr rfl
  constructor
  · intro raw
    have ev := (raw.of_checked chosen.checks).2
    have same := Option.some.inj ((OwnershipPlan.eval_plan ev).symm.trans
      (OwnershipPlan.eval_plan chosen))
    cases same
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact chosen.forget_scope

open GuardRead (Body Guard)
variable {C A : Type} {b : Body C A Resource}

/-- Reads may branch on the entire report. No branch can smuggle an
    unrelated constructed owner into its result. -/
inductive Reads : Body C A Resource → Prop where
  | move : Reads (.give .name)
  | borrow : (∀ a, Reads (k a)) → Reads (.read (.check .name c) k)
  | query : (∀ a, Reads (k a)) → Reads (.read (.policy f c) k)

theorem reads_iff : Reads b ↔ GuardRead.Typed .name b := by
  constructor
  · intro d
    induction d with
    | move => exact .give .name
    | borrow _ ih => exact .read .borrow ih
    | query _ ih => exact .read .policy ih
  · intro d
    generalize e : GuardRead.Slot.name = s at d
    induction d with
    | give move => subst s; cases move; exact .move
    | read test _ ih =>
      subst s
      cases test
      · exact .borrow ih
      · exact .query ih

/-- Independently read the named owner. A test records a result and
    continues with the same owner. Only the last rule transfers it. -/
inductive Observe (owner : Guard C A Resource) :
    Body C A Resource → List A → Guard C A Resource → Prop where
  | borrow : Observe owner (k (owner.policy c)) xs v →
      Observe owner (.read (.check .name c) k) (owner.policy c :: xs) v
  | query : Observe owner (k (f c)) xs v →
      Observe owner (.read (.policy f c) k) (f c :: xs) v
  | move : Observe owner (.give .name) [] owner

theorem Reads.exact (d : Reads b) (owner : Guard C A Resource) :
    Observe owner b xs v ↔ (xs,v) = b.run owner := by
  induction d generalizing xs v with
  | move =>
    constructor
    · intro h; cases h; rfl
    · simp [GuardRead.Body.run,GuardRead.Owner.resolve]; rintro rfl rfl; exact .move
  | @borrow k c _ ih =>
    change _ ↔ (xs,v) = (owner.policy c :: ((k (owner.policy c)).run owner).1,
      ((k (owner.policy c)).run owner).2)
    constructor
    · intro h
      cases h with
      | borrow p => rw [← (ih _).mp p]
    · rintro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .borrow ((ih _).mpr rfl)
  | @query k f c _ ih =>
    change _ ↔ (xs,v) = (f c :: ((k (f c)).run owner).1,((k (f c)).run owner).2)
    constructor
    · intro h
      cases h with
      | query p => rw [← (ih _).mp p]
    · rintro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .query ((ih _).mpr rfl)

theorem Reads.substitution (d : Reads b) (owner env : Guard C A Resource) :
    GuardRead.Typed (.focus owner.focus) (b.subst true owner) ∧
    ∀ xs v, Observe owner b xs v ↔
      (xs,v) = (b.subst true owner).run env ∧ v = owner := by
  obtain ⟨typed,law⟩ := OwnedContext.project (reads_iff.mp d) owner env
  have eq := GuardRead.observations owner env b
  refine ⟨typed,fun xs v => ?_⟩
  rw [d.exact]
  grind

end Koto.SourceEntry
