import Proof.Principal
import Proof.OutcomeJoin
import Proof.SourceExecution

/-! An omitted sum alternative can select an observable instance inside
    a closed Boolean expression. Keep this choice distinct from the
    proof that the payload inhabits the selected carrier. -/
namespace Koto.SourceSelection
open Principal OutcomeJoin

/-- The failure case returns the Boolean on the left and false on the
    right. Every nonfailure arm also returns false. -/
structure Query where
  first : Expr
  second : Expr

def onError : Expr → Bool
  | .inl (.lit b) => b
  | _ => false

abbrev Carrier (t : Ty) := {v : Expr // Typed v (.sum .bool t)}

structure Policy where
  algebra : ∀ t, Algebra (Carrier t)
  conflict : ∀ t, Conflict (algebra t)

/-- Typing of match on the join of two failures. Both inputs must
    agree on one sum type. The output is always Bool. -/
inductive Checks (q : Query) (t : Ty) : Ty → Prop where
  | intro : Typed q.first (.sum .bool t) → Typed q.second (.sum .bool t) → Checks q t .bool

def fits (q : Query) (t : Ty) : Bool :=
  (infer q.first).fits (.sum .bool t) && (infer q.second).fits (.sum .bool t)

theorem principal : fits q t = true ↔ Checks q t .bool := by
  rw [fits,Bool.and_eq_true,Principal.principal,Principal.principal]
  exact ⟨fun ⟨a,b⟩ => .intro a b,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

/-- J-FAIL-MERGE followed by O-MATCH-FAIL and the case on the sum.
    Different witnesses of value typing carry no runtime information. -/
inductive Returns (π : Policy) (q : Query) (t : Ty) : Bool → Prop where
  | merge (a b : Carrier t) : a.val = q.first → b.val = q.second →
      join (π.algebra t) (π.conflict t) (.fail a) (.fail b) = .fail z →
      Returns π q t (onError z.val)

theorem runs (π : Policy) (ok : Checks q t .bool) : ∃ v, Returns π q t v := by
  cases ok with
  | intro a b => exact ⟨_,.merge ⟨_,a⟩ ⟨_,b⟩ rfl rfl rfl⟩

theorem result (h : Returns π q t v)
    (a b : Carrier t) (x : a.val = q.first) (y : b.val = q.second) :
    v = onError ((π.algebra t).merge a b).val := by
  cases h with
  | merge c d u w step =>
    cases (Subtype.ext (u.trans x.symm) : c = a)
    cases (Subtype.ext (w.trans y.symm) : d = b)
    cases Outcome.fail.inj step
    rfl

theorem determined (x : Returns π q t v) (y : Returns π q t w) : v = w := by
  cases x with
  | merge a b first second step =>
    cases Outcome.fail.inj step
    exact (result y a b first second).symm

/-- The two instantiations only need to agree on inputs admitted by both.
    Necessity uses two failures. Sufficiency works even for an observer
    that forgets part of the merged payload. -/
def Agrees (π : Policy) (t u : Ty) (observe : Expr → B) : Prop :=
  ∀ (a b : Carrier t) (c d : Carrier u), a.val = c.val → b.val = d.val →
    observe ((π.algebra t).merge a b).val = observe ((π.algebra u).merge c d).val

theorem forget_iff (π : Policy) (t u : Ty) :
    (∀ q x y, Returns π q t x → Returns π q u y → x = y) ↔ Agrees π t u onError := by
  constructor
  · intro same a b c d ac bd
    exact same ⟨a.val,b.val⟩ _ _ (.merge a b rfl rfl rfl)
      (.merge c d ac.symm bd.symm rfl)
  · intro agree q x y a b
    cases a with
    | merge p q first second step =>
      cases b with
      | merge r s first' second' step' =>
        cases Outcome.fail.inj step
        cases Outcome.fail.inj step'
        exact agree p q r s (first.trans first'.symm) (second.trans second'.symm)

theorem all_observers (π : Policy) (t u : Ty) :
    Agrees π t u id ↔ ∀ f : Expr → Bool, Agrees π t u f := by
  constructor
  · intro agree f a b c d x y
    exact congrArg f (agree a b c d x y)
  · intro every a b c d x y
    have h := every (fun z => decide (((π.algebra t).merge a b).val = z)) a b c d x y
    simpa using h

/-- With a fixed carrier the two source compatibility obligations
    hold at equality, independently of which semilattice is selected. -/
theorem lawful (π : Policy) (t : Ty) :
    Preserves (Related Eq) (join (π.algebra t) (π.conflict t))
      (join (π.algebra t) (π.conflict t)) := by
  apply (related_join_iff Eq ..).mpr
  refine ⟨?_,?_⟩
  · rintro a _ b _ rfl rfl; rfl
  cases (π.conflict t).result <;> constructor
  rfl

/-- One policy table, with a flat join at every payload type. The
    mixed control decision is the same throughout the table. -/
def table : Policy where
  algebra t := OutcomeJoin.Source.flat
    (⟨.inl (.lit (decide (t = .unit))),.inl .lit⟩ : Carrier t)
  conflict _ := .defer

def exampleQuery : Query := ⟨.inl (.lit true),.inl (.lit false)⟩

theorem ambiguous :
    (∀ t, Checks exampleQuery t .bool) ∧
    Returns table exampleQuery .unit true ∧ Returns table exampleQuery .bool false := by
  refine ⟨fun t => .intro (.inl .lit) (.inl .lit),?_,?_⟩
  · exact .merge (t := .unit) ⟨.inl (.lit true),.inl .lit⟩ ⟨.inl (.lit false),.inl .lit⟩
      rfl rfl (z := ⟨.inl (.lit true),.inl .lit⟩) rfl
  · exact .merge (t := .bool) ⟨.inl (.lit true),.inl .lit⟩ ⟨.inl (.lit false),.inl .lit⟩
      rfl rfl (z := ⟨.inl (.lit false),.inl .lit⟩) rfl

theorem cannot_forget :
    ¬ ∃ eval : Query → Ty → Bool, ∀ q t v, Checks q t .bool → Returns table q t v →
      eval q .bool = v := by
  rintro ⟨_,correct⟩
  obtain ⟨typed,a,b⟩ := ambiguous
  exact Bool.noConfusion ((correct _ _ _ (typed _) a).symm.trans (correct _ _ _ (typed _) b))

/-- Given the ground instance, this specialization emits a Boolean
    literal. No type argument or policy lookup remains in the body. -/
def select (π : Policy) (q : Query) (t : Ty) (d : Checks q t .bool) : Bool :=
  let a : Carrier t := ⟨q.first,by cases d; assumption⟩
  let b : Carrier t := ⟨q.second,by cases d; assumption⟩
  onError ((π.algebra t).merge a b).val

theorem selected (π : Policy) (d : Checks q t .bool) : Returns π q t (select π q t d) :=
  .merge ⟨q.first,by cases d; assumption⟩ ⟨q.second,by cases d; assumption⟩ rfl rfl rfl

def emit (π : Policy) (d : Checks q t .bool) : SourceEntry.Body Bool :=
  .pure (.lit (select π q t d)) (fun _ => True)

theorem specialize (π : Policy) (d : Checks q t .bool)
    (I : Kernel.Interface Bool) (D : SourceEntry.Definitions Bool) (s : Sequence.State) :
    SourceEntry.Derive I [] s (emit π d) ⟨SourceEntry.empty,fun _ => True,s⟩ ∧
      ∀ v, Returns π q t v ↔ Kernel.inspect D.lower (emit π d).lower = .done v := by
  refine ⟨.pure (.lit trivial),fun v => ?_⟩
  change _ ↔ Kernel.Decision.done (select π q t d) = .done v
  exact ⟨fun h => congrArg _ (determined (selected π d) h),
    fun h => Kernel.Decision.done.inj h ▸ selected π d⟩

end Koto.SourceSelection
