import Proof.Audit

/-! Which representations support every local program? Every literal
    needs an encoding. Every branch test must recover the same answer.
    Together these characterize the relations that suffice uniformly
    for the annotated source language. -/
namespace Koto.SourceEntry.Representation
open Kernel
variable {V U W : Type} {R : V → U → Prop}

structure Codec (R : V → U → Prop) where
  write : V → U
  read : U → V
  total : ∀ v, R v (write v)
  exact : ∀ v u, R v u → read u = v

/-- A value may have many encodings. No encoding may stand for two
    distinct values if every Boolean test is available. -/
def Faithful (R : V → U → Prop) :=
  (∀ v, ∃ u, R v u) ∧ ∀ v w u, R v u → R w u → v = w

theorem codec_iff (defaultValue : V) : Nonempty (Codec R) ↔ Faithful R := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun v => ⟨_,c.total v⟩,fun _ _ _ a b => (c.exact _ _ a).symm.trans (c.exact _ _ b)⟩
  · rintro ⟨total,unique⟩
    classical
    let read (u : U) := if h : ∃ v, R v u then h.choose else defaultValue
    refine ⟨⟨fun v => (total v).choose,read,fun v => (total v).choose_spec,?_⟩⟩
    intro v u hit
    unfold read
    split
    · rename_i ok
      exact unique _ _ _ ok.choose_spec hit
    · exact False.elim (by apply ‹¬ ∃ v, R v u›; exact ⟨v,hit⟩)

namespace Codec
variable (c : Codec R)

def atom : Atom V → Atom U
  | .var i => .var i
  | .lit v => .lit (c.write v)
  | .map f a => .map (c.write ∘ f ∘ c.read) (atom a)
  | .pair f a b => .pair (fun x y => c.write (f (c.read x) (c.read y))) (atom a) (atom b)

theorem atoms (v : Atom V) : Relational.Atoms R v (c.atom v) := by
  induction v with
  | var => exact .var
  | lit => exact .lit (c.total _)
  | map f _ ih =>
    exact .map (fun x y h => by simpa [Function.comp_def,c.exact x y h] using c.total (f x)) ih
  | pair f _ _ l r =>
    exact .pair (fun a b d e h k => by rw [c.exact a b h,c.exact d e k]; exact c.total _) l r

def args : Arguments V → Arguments U
  | .nil => .nil
  | .cons a f rest => .cons (c.atom a) (f ∘ c.read) (args rest)

theorem operands (v : Arguments V) : Relational.Operands R v (c.args v) := by
  induction v with
  | nil => exact .nil
  | cons a f _ ih => exact .cons (c.atoms a) (fun x y h => congrArg f (c.exact x y h).symm) ih

def image := Image.direct (fun v u => c.write v = u)

theorem roundtrip (v : V) : c.read (c.write v) = v := c.exact _ _ (c.total v)

def body : Body V → Body U
  | .pure a A => .pure (c.atom a) (c.image.sort A)
  | .letIn a A p => .letIn (c.atom a) (c.image.sort A) (body p)
  | .bind p q => .bind (body p) (body q)
  | .map p f A => .map (body p) (c.write ∘ f ∘ c.read) (c.image.sort A)
  | .thenDo p q => .thenDo (body p) (body q)
  | .branch b a p q => .branch (b ∘ c.read) (c.atom a) (body p) (body q)
  | .perform o a => .perform o (c.atom a)
  | .handle i p => .handle i (body p)
  | .call i a => .call i (c.atom a)
  | .eval e xs τ => .eval e (c.args xs) τ
  | .action a => .action a

theorem related (p : Body V) : Related R p (c.body p) := by
  induction p with
  | pure => exact .pure (c.atoms _)
  | letIn _ _ _ ih => exact .letIn (c.atoms _) ih
  | bind _ _ l r => exact .bind l r
  | map _ f _ ih =>
    exact .map ih (fun x y h => by simpa [Function.comp_def,c.exact x y h] using c.total (f x))
  | thenDo _ _ l r => exact .thenDo l r
  | branch b _ _ _ l r =>
    exact .branch (fun x y h => congrArg b (c.exact x y h).symm) (c.atoms _) l r
  | perform => exact .perform (c.atoms _)
  | handle _ _ ih => exact .handle ih
  | call => exact .call (c.atoms _)
  | eval => exact .eval (c.operands _)
  | action => exact .action

def arm : ClauseBody V → ClauseBody U
  | .stop p => .stop (c.body p)
  | .resume a p => .resume (c.atom a) (c.body p)
  | .bind p q => .bind (c.body p) (arm q)
  | .branch f a p q => .branch (f ∘ c.read) (c.atom a) (arm p) (arm q)

theorem clauses (p : ClauseBody V) : Clauses R p (c.arm p) := by
  induction p with
  | stop => exact .stop (c.related _)
  | resume => exact .resume (c.atoms _) (c.related _)
  | bind _ _ ih => exact .bind (c.related _) ih
  | branch b _ _ _ l r =>
    exact .branch (fun x y h => congrArg b (c.exact x y h).symm) (c.atoms _) l r

def wait : Retry V → Retry U
  | .report => .report
  | .yieldTo p => .yieldTo (c.body p)
  | .backoff p => .backoff (c.body p)

def front (f : Front V) : Front U :=
  ⟨c.write ∘ f.done ∘ c.read,c.write ∘ f.blocked ∘ c.read,c.write ∘ f.more ∘ c.read,c.write f.unit⟩

def boundary : Boundary V → Boundary U
  | .handler m p arms => .handler m (c.body p) fun i => (arms i).map c.arm
  | .reset arms => .reset fun i => c.arm (arms i)
  | .policy r f => .policy (c.wait r) (c.front f)

theorem boundaries (b : Boundary V) : Boundaries R b (c.boundary b) := by
  cases b with
  | reset => exact .reset fun _ => c.clauses _
  | handler m p arms =>
    refine .handler (c.related p) fun i => ?_
    cases arms i with
    | none => exact .none
    | some p => exact .both (c.clauses p)
  | policy r f =>
    refine .policy ?_ ⟨?_,?_,?_,c.total f.unit⟩
    · cases r with
      | report => exact .report
      | yieldTo => exact .yieldTo (c.related _)
      | backoff => exact .backoff (c.related _)
    all_goals intro x y h; simp only [front,Function.comp_apply,c.exact x y h]; exact c.total _

def program (D : Definitions V) : Definitions U :=
  ⟨c.body ∘ D.method,c.boundary ∘ D.boundary,c.write ∘ D.pureValue,fun a => c.write ∘ D.reply a⟩

theorem definitions (D : Definitions V) : RelatedDefinitions R D (c.program D) :=
  ⟨fun _ => c.related _,fun _ => c.boundaries _,fun _ => c.total _,fun _ _ => c.total _⟩

/-- The declaration image uses the selected encoding. Only canonical
    answers may therefore cross the translated gate. -/
def canonical : Codec (fun v u => c.write v = u) where
  write := c.write
  read := c.read
  total _ := rfl
  exact _ _ h := h ▸ c.roundtrip _

def gate [DecidableEq U] (g : Gate V W) : Gate U W :=
  ⟨g.extendsTo,fun w o a v =>
    decide (c.write (c.read v) = v) && g.permits w o (c.read a) (c.read v)⟩

theorem gates [DecidableEq U] (g : Gate V W) :
    Relational.Gates (fun v u => c.write v = u) g (c.gate g) := by
  refine ⟨rfl,?_⟩
  rintro w o x _ y _ rfl rfl
  simp [gate,c.roundtrip]

theorem valid [DecidableEq U] {g : Gate V W} {I : Interface V}
    (h : g.Valid I ambient) : (c.gate g).Valid (c.image.signature I) ambient := by
  refine ⟨h.extend,?_⟩
  rintro w o _ y world ⟨a,arg,rfl⟩ pass
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq,c.roundtrip] at pass
  exact ⟨_,h.answer _ _ _ _ world arg pass.2,pass.1⟩

end Codec

/-- Literal and branch tests in a one-variable context already force
    the condition needed by the entire structural translation. -/
theorem all_programs (defaultValue : V) (I : Interface V) (s : Sequence.State) :
    (∀ p X, Derive I [(fun _ => True)] s p X → ∃ q, Related R p q) ↔ Faithful R := by
  constructor
  · intro sim
    let A : SortOf V := fun _ => True
    have echo : Derive I [A] s (.pure (.var 0) A) ⟨empty,A,s⟩ := .pure (.var rfl)
    constructor
    · intro v
      have typed : Derive I [A] s (.pure (.lit v) A) ⟨empty,A,s⟩ := .pure (.lit trivial)
      obtain ⟨_,h⟩ := sim _ _ typed
      cases h with
      | pure a => cases a with | lit h => exact ⟨_,h⟩
    · intro v w u hv hw
      classical
      let test (x : V) := decide (v = x)
      have d : Derive I [A] s (.branch test (.var 0) (.pure (.var 0) A) (.pure (.var 0) A))
          ⟨union empty empty,A,s⟩ := .branch (.var rfl) echo echo
      obtain ⟨_,h⟩ := sim _ _ d
      cases h with
      | branch ok a _ _ =>
        cases a
        have eq : test v = test w := (ok v u hv).trans (ok w u hw).symm
        simpa [test] using eq
  · intro faithful p X _
    obtain ⟨c⟩ := (codec_iff (R := R) defaultValue).mpr faithful
    exact ⟨_,c.related p⟩

namespace Codec
variable (c : Codec R) {I : Interface V} {D : Definitions V} {g : Gate V W}
  {slots : Installed.Slots} {u : Inputs V W} {e : Source C A V k}

def wrapper : Wrapper V → Wrapper U
  | .bind p => .bind (c.body p)
  | .handle h => .handle h

theorem frames (ks : List (Wrapper V)) (p : Body V) :
    c.body (surround ks p) = surround (ks.map c.wrapper) (c.body p) := by
  induction ks with
  | nil => rfl
  | cons h _ ih => cases h <;> simp [surround,wrapper,body,ih]

def source (e : Source C A V k) :=
  e.change (c.write ∘ e.encode) (c.body e.body) (e.frames.map c.wrapper)

def label : Label V W → Label U W
  | .silent => .silent
  | .save => .save
  | .resume n w x => .resume n w (c.write x)
  | .io e => .io e

theorem labels (ls : List (Label V W)) : Relational.History R ls (ls.map c.label) := by
  induction ls with
  | nil => exact .nil
  | cons l _ ih =>
    refine .cons ?_ ih
    cases l with
    | silent => exact .silent
    | save => exact .save
    | resume => exact .resume (c.total _)
    | io => exact .io

end Codec

namespace Codec
variable (c : Codec R) {I : Interface V} {D : Definitions V}
  {Γ : Context V} {X : Port V} {g : Gate V W}

/-- Every translated sort is the direct image under the chosen write
    function. The answer sort cannot acquire an extra value by accident. -/
theorem has (d : Has Γ a A) : Has (Γ.map c.image.sort) (c.atom a) (c.image.sort A) := by
  induction d with
  | var e => exact .var (by simp [e])
  | lit ok => exact .lit ⟨_,ok,rfl⟩
  | map _ f ih =>
    refine .map ih ?_
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,f x h,by simp [c.roundtrip]⟩
  | pair _ _ f l r =>
    refine .pair l r ?_
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,f x y h k,by rw [c.roundtrip,c.roundtrip]⟩

theorem fits (d : Arguments.Fits Γ a Δ) :
    Arguments.Fits (Γ.map c.image.sort) (c.args a) Δ := by
  induction d with
  | nil => exact .nil
  | cons h f _ ih =>
    refine .cons (c.has h) ?_ ih
    rintro _ ⟨x,v,rfl⟩
    simpa only [Function.comp_apply,c.roundtrip] using f x v

theorem derive (d : Derive I Γ s p X) :
    Derive (c.image.signature I) (Γ.map c.image.sort) s (c.body p) (c.image.port X) := by
  induction d with
  | pure h => exact .pure (c.has h)
  | letIn h _ inner => exact .letIn (c.has h) inner
  | bind _ _ l r => exact .bind l r
  | map _ f ih =>
    refine .map ih ?_
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,f x h,by simp [c.roundtrip]⟩
  | thenDo _ _ l r => exact .thenDo l r
  | branch h _ _ l r => exact .branch (c.has h) l r
  | perform h => exact .perform (c.has h)
  | handle _ ext sort endState ih => exact .handle ih ext (congrArg c.image.sort sort) endState
  | call h => exact .call (c.has h)
  | eval p xs => exact .eval p (c.fits xs)
  | action ok => exact .action ok

theorem at_port (h : AtPort I Γ s p X) :
    AtPort (c.image.signature I) (Γ.map c.image.sort) s (c.body p) (c.image.port X) := by
  obtain ⟨d,p,inc⟩ := h
  exact ⟨d,c.derive p,inc⟩

theorem clause (d : ClauseType I A s Z X Γ t b) :
    ClauseType (c.image.signature I) (c.image.sort A) s (c.image.port Z) (c.image.port X)
      (Γ.map c.image.sort) t (c.arm b) := by
  induction d with
  | stop eq h => exact .stop eq (c.at_port h)
  | resume a tail => exact .resume (c.has a) (c.at_port tail)
  | bind h row _ ih => exact .bind (c.derive h) row ih
  | branch a _ _ l r => exact .branch (c.has a) l r

theorem retry (r : Retry V) (ok : r.accepts I f s X) :
    (c.wait r).accepts (c.image.signature I) (c.front f) s (c.image.port X) := by
  cases r with
  | report =>
    refine ⟨ok.1,?_⟩
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,ok.2 x h,by simp [front,c.roundtrip]⟩
  | yieldTo p | backoff p =>
    obtain ⟨unit,A,typed⟩ := ok
    exact ⟨⟨_,unit,rfl⟩,c.image.sort A,c.at_port typed⟩

theorem covers (d : Covers I X Y b) :
    Covers (c.image.signature I) (c.image.port X) (c.image.port Y) (c.boundary b) := by
  cases d with
  | reset arms ret done forward cuts =>
    exact .reset _ (congrArg c.image.sort ret) done forward (fun i s row => c.clause (cuts i s row))
  | policy r f eq ret forward more blocked =>
    refine .policy _ _ eq ?_ forward ?_ (fun s h => c.retry r (blocked s h))
    · rintro _ ⟨v,h,rfl⟩
      exact ⟨_,ret v h,by simp [front,c.roundtrip]⟩
    · intro s row
      refine ⟨(more s row).1,?_⟩
      rintro _ ⟨x,h,rfl⟩
      exact ⟨_,(more s row).2 x h,by simp [front,c.roundtrip]⟩
  | handler m p arms ret forward hit =>
    have select (o : Op) :
        questions (fun i => (arms i).map c.arm) o = (questions arms o).map c.arm := by
      cases o <;> rfl
    refine .handler m _ _ (c.at_port ret) ?_ ?_
    · intro o s row miss
      rw [select] at miss
      exact forward o s row (by simpa using miss)
    · intro o s b row found
      rw [select,Option.map_eq_some_iff] at found
      obtain ⟨q,raw,rfl⟩ := found
      obtain ⟨same,ty⟩ := hit o s q row raw
      cases m <;> exact ⟨same,c.clause ty⟩

theorem wellFormed (wf : WellFormed I D) :
    WellFormed (c.image.signature I) (c.program D) where
  method i := c.at_port (wf.method i)
  boundary h := c.covers (wf.boundary h)
  pureValue v τ val ty := ⟨_,wf.pureValue v τ val ty,rfl⟩
  reply a b := ⟨_,wf.reply a b,rfl⟩

theorem judgment {e : Source C A V k} (d : Judgment I Γ s session e t X) :
    Judgment (c.image.signature I) (Γ.map c.image.sort) s session (c.source e) t (c.image.port X) := by
  have sort : (c.source e).sort = c.image.sort e.sort := by
    funext v
    apply propext
    exact ⟨fun ⟨xs,h⟩ => ⟨_,⟨xs,rfl⟩,h⟩,fun ⟨_,⟨xs,rfl⟩,h⟩ => ⟨xs,h⟩⟩
  cases d with
  | letOwner arg reads body neutral =>
    refine .letOwner arg reads ?_ neutral
    rw [sort]
    have typed := c.derive body
    rw [c.frames] at typed
    exact typed

theorem supplies {u : Inputs V W} (h : Supplies Γ s slots u) :
    Supplies (Γ.map c.image.sort) s slots (u.change (c.atom ∘ u.values)) := by
  refine ⟨?_,h.fresh,h.unique,h.fits⟩
  intro i B eq
  rw [List.getElem?_map] at eq
  obtain ⟨A,mem,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact c.has (h.ordinary i A mem)

def unlabel : Label U W → Label V W
  | .silent => .silent
  | .save => .save
  | .resume n w x => .resume n w (c.read x)
  | .io e => .io e

theorem retract (ls : List (Label V W)) : (ls.map c.label).map c.unlabel = ls := by
  induction ls with
  | nil => rfl
  | cons h t ih => cases h <;> simp [label,unlabel,c.roundtrip,ih]

/-- An answer outside the selected image cannot produce an extra
    successful history, even when its decoded value would be legal. -/
theorem recover [DecidableEq U] {J : Interface U} {E : Definitions U}
    (h : History J E (c.gate g) loans m ls n) :
    (ls.map c.unlabel).map c.label = ls := by
  induction h with
  | nil => rfl
  | cons step _ ih =>
    rw [List.map_cons,List.map_cons,ih]
    cases step with
    | answer _ pass =>
      simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at pass
      rw [unlabel,label,pass.1]
    | _ => rfl

/-- From a single derivation and a value codec, construct both initial
    configurations and their reusable invariants. The transformed
    definitions and gate require no separate compatibility premise. -/
theorem execution [DecidableEq U] {u : Inputs V W} {e : Source C A V k}
    (loans : Lifetime.Loans) (d : Judgment I Γ s session e t X)
    (wf : WellFormed I D) (inputs : Supplies Γ s slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) :
    let k := c.canonical
    let E := k.program D
    let f := c.gate g
    let u' := u.change (k.atom ∘ u.values)
    ∃ a b, (∀ x, Enter s e u x ↔ x = a) ∧
      (∀ y, Enter s (k.source e) u' y ↔ y = b) ∧
      a.observations = b.observations ∧ a.owner = b.owner ∧ a.caller = b.caller ∧
      Linked I D g ambient slots loans X a (start e u a) ∧
      Linked (c.image.signature I) E f ambient slots loans (c.image.port X)
        b (start (k.source e) u' b) ∧
      (∀ ls, (execute D.lower g loans a.node ls).map (Relational.read D.lower id) =
        (execute E.lower f loans b.node (ls.map k.label)).map (Relational.read E.lower c.read)) ∧
      ∀ rs y, execute E.lower f loans b.node rs = some y →
        (rs.map k.unlabel).map k.label = rs ∧
        ∃ x, execute D.lower g loans a.node (rs.map k.unlabel) = some x ∧
          Relational.read D.lower id x = Relational.read E.lower c.read y := by
  intro k E f u'
  have pair := c.canonical.related (surround e.frames e.body)
  rw [c.canonical.frames] at pair
  obtain ⟨a,b,first,second,obs,same,rest,_,eq⟩ :=
    owned_adequacy (left := id) (right := c.read) (τ := c.canonical.atom ∘ u.values)
      (code := c.write ∘ e.encode) loans d wf (c.canonical.definitions D) gate (c.gates g) inputs world
      (fun i => c.canonical.atoms (u.values i)) (fun _ => rfl) pair
      (fun x y h => (c.canonical.exact x y h).symm)
  obtain ⟨a',l,_,_,_,_,hl⟩ := soundness loans d wf inputs gate world
  obtain ⟨b',r,_,_,_,_,hr⟩ :=
    soundness loans (c.canonical.judgment d) (c.canonical.wellFormed wf) (c.canonical.supplies inputs) (c.valid gate) world
  cases (l a).mp ((first a).mpr rfl)
  cases (r b).mp ((second b).mpr rfl)
  have sameRun := fun ls => eq ls _ (c.canonical.labels ls)
  refine ⟨a,b,first,second,obs,same,rest,hl,hr,sameRun,?_⟩
  intro rs y ran
  have entered := (r b).mpr rfl
  obtain ⟨_,hist,_⟩ := (hr.accepts rs y).mp (by rw [start_lower entered]; exact ran)
  have valid : (rs.map k.unlabel).map k.label = rs := c.canonical.recover hist
  refine ⟨valid,?_⟩
  have paired := sameRun (rs.map k.unlabel)
  rw [valid,ran,Option.map_some] at paired
  exact Option.map_eq_some_iff.mp paired

end Codec

/-- Adding a private field is permitted. Identifying both possible
    Boolean replies with a single value is observable. -/
theorem extra_field (seed : B) :
    Faithful (fun v (u : V × B) => u.1 = v) :=
  ⟨fun v => ⟨(v,seed),rfl⟩,fun _ _ _ h k => h.symm.trans k⟩

theorem collapse :
    ¬ Faithful (fun (_ : Bool) (_ : Unit) => True) :=
  fun h => Bool.noConfusion (h.2 true false () trivial trivial)

def tagged (seed : B) : Codec (fun v (u : V × B) => u.1 = v) :=
  ⟨fun v => (v,seed),Prod.fst,fun _ => rfl,fun _ _ h => h⟩

theorem extra_reply (g : Gate Bool W) (w : W) (o : Op) (a b : Bool) :
    ((tagged false).gate g).permits w o (a,false) (b,false) = g.permits w o a b ∧
    ((tagged false).gate g).permits w o (a,false) (b,true) = false := by
  simp [Codec.gate,tagged]

#koto_audit codec_iff
#koto_audit all_programs
#koto_audit Codec.related
#koto_audit Codec.definitions
#koto_audit Codec.derive
#koto_audit Codec.wellFormed
#koto_audit Codec.judgment
#koto_audit Codec.valid
#koto_audit Codec.supplies
#koto_audit Codec.retract
#koto_audit Codec.recover
#koto_audit Codec.execution
#koto_audit extra_field
#koto_audit collapse
#koto_audit extra_reply

end Koto.SourceEntry.Representation
