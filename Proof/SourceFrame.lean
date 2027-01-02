import Proof.SourceEntry
import Proof.SourceSubstitution

/-! Typing the source context before constructing a continuation. A
    request may pass through total maps and discarded results. Rebuild
    the context for any answer variable, even at an empty sort. -/
namespace Koto.SourceEntry
open Kernel
open Sequence (State Action)
variable {V : Type} {I : Interface V} {D : Definitions V} {Γ : Context V}
  {X Y : Port V}

theorem Body.sub_id (p : Body V) : p.sub Atom.var = p := by
  have atom (a : Atom V) : a.sub Atom.var = a := by induction a <;> simp_all only [Atom.sub]
  have args (xs : Arguments V) : xs.sub Atom.var = xs := by
    induction xs <;> simp_all only [Arguments.sub]
  have same : under (V := V) Atom.var = Atom.var := by funext i; cases i <;> rfl
  induction p <;> simp_all only [Body.sub]

theorem Derive.append (d : Derive I Γ s p X) (extra : Context V) :
    Derive I (Γ ++ extra) s p X := by
  have rho : Assign Γ (Γ ++ extra) Atom.var := by
    intro i A h
    exact (Has.var h).append extra
  simpa only [Body.sub_id] using d.sub rho

theorem Derive.atPort (d : Derive I Γ s p X) : AtPort I Γ s p X :=
  ⟨_,d,.refl _⟩

theorem AtPort.widen (d : AtPort I Γ s p X) (inc : Sub X.effects δ) :
    AtPort I Γ s p ⟨δ,X.result,X.finish⟩ := by
  obtain ⟨_,p,row⟩ := d
  exact ⟨_,p,row.trans inc⟩

theorem AtPort.thenBind (a : AtPort I Γ s p X)
    (b : AtPort I (X.result :: Γ) X.finish q Y) : AtPort I Γ s (.bind p q) (seq X Y) := by
  obtain ⟨d,p,row⟩ := a
  obtain ⟨e,q,ext⟩ := b
  have body := Derive.bind p q
  exact ⟨union d e,body,fun _ _ h => Or.imp (row _ _) (ext _ _) h⟩

theorem AtPort.handle (a : AtPort I Γ s p (I.region h).inside) :
    Derive I Γ s (.handle h p) (I.region h).outside := by
  obtain ⟨_,p,row⟩ := a
  exact .handle p row rfl rfl

def Boundary.ret (A : SortOf V) : Boundary V → Body V
  | .handler _ p _ => p
  | .reset _ => .pure (.var 0) A
  | .policy _ f => .pure (.map f.done (.var 0)) A

def Retry.blocked (B : SortOf V) (f : Front V) : Retry V → ClauseBody V
  | .report => .stop (.pure (.map f.blocked (.var 0)) B)
  | .yieldTo p | .backoff p =>
      .bind p (.resume (.lit f.unit) (.pure (.var 0) B))

def Boundary.arm (B : SortOf V) : Boundary V → Op → Option (Depth × ClauseBody V)
  | .handler m _ arms, o => (questions arms o).map fun c => (m,c)
  | .reset arms, .shift i => some (.deep, arms i)
  | .policy r f, .blocked => some (.deep,r.blocked B f)
  | .policy _ f, .more => some (.deep,.stop (.pure (.map f.more (.var 0)) B))
  | _, _ => none

def lookup (I : Interface V) (D : Definitions V) (h : Nat) :=
  (D.boundary h).arm (I.region h).outside.result

theorem Boundary.arm_lower (b : Boundary V) (B : SortOf V) (o : Op) :
    b.lower.lookup o = (b.arm B o).map (fun a => (a.1,a.2.lower)) := by
  cases b with
  | handler m ret arms =>
    cases o <;> simp [arm,Boundary.lower,questions,generic,Function.comp_def]
  | reset => cases o <;> rfl
  | policy r => cases o <;> cases r <;> rfl

theorem Boundary.ret_lower (b : Boundary V) (B : SortOf V) :
    (b.ret B).lower = b.lower.onReturn := by cases b <;> rfl

theorem Covers.ret (d : Covers I X Y b) :
    AtPort I [X.result] X.finish (b.ret Y.result) Y := by
  cases d with
  | handler _ _ _ p => exact p
  | reset _ eq same => rw [eq,same]; exact ⟨empty,.pure (.var rfl),fun _ _ => False.elim⟩
  | policy _ _ same done =>
    rw [same]
    exact ⟨empty,.pure (.map (.var rfl) done),fun _ _ => False.elim⟩

theorem Covers.forward (d : Covers I X Y b) (row : X.effects o s)
    (miss : b.arm Y.result o = none) : Y.effects o s := by
  exact d.lower.forward _ _ row (by rw [Boundary.arm_lower b Y.result,miss]; rfl)

theorem Retry.clause {r : Retry V} (ok : r.accepts I f s Y) :
    ClauseType I (I.answer .blocked) s Y Y [I.input .blocked] s (r.blocked Y.result f) := by
  cases r with
  | report =>
    obtain ⟨same,wrap⟩ := ok
    exact .stop same ⟨empty,same ▸ Derive.pure (.map (.var rfl) wrap),fun _ _ => False.elim⟩
  | yieldTo | backoff =>
    obtain ⟨unit,_,_,wait,row⟩ := ok
    exact .bind (wait.append _) row
      (.resume (.lit unit) ⟨empty,.pure (.var rfl),fun _ _ => False.elim⟩)

theorem Covers.arm (d : Covers I X Y b) (row : X.effects o s)
    (hit : b.arm Y.result o = some (m,c)) :
    ClauseType I (I.answer o) s (m.select X Y) Y [I.input o] s c := by
  cases d with
  | handler _ _ _ _ _ cut =>
    rw [Boundary.arm] at hit
    obtain ⟨_,someArm,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    exact (cut _ _ _ row someArm).2
  | reset _ _ _ _ arms =>
    cases o <;> simp [Boundary.arm] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact arms _ _ row
  | policy r f _ _ _ more blocked =>
    cases o <;> simp [Boundary.arm] at hit <;> obtain ⟨rfl,rfl⟩ := hit
    · exact Retry.clause (r := r) (blocked _ row)
    · obtain ⟨same,wrap⟩ := more _ row
      exact .stop same ⟨empty,same ▸ Derive.pure (.map (.var rfl) wrap),fun _ _ => False.elim⟩

/-- Effects and actions share evaluation contexts. Only an effect can
    be caught. Committing an action can change the state at the hole. -/
inductive Signal (V : Type) where
  | question (o : Op) (v : V)
  | io (a : Action)

def Signal.answer (I : Interface V) : Signal V → SortOf V
  | .question o _ => I.answer o
  | .io a => I.reply a

def Signal.passes (I : Interface V) (D : Definitions V) (h : Nat) : Signal V → Prop
  | .question o _ => lookup I D h o = none
  | .io _ => True

inductive Seen (I : Interface V) (D : Definitions V) :
    Body V → Signal V → List (Wrapper V) → Prop where
  | perform : a.read = some v → Seen I D (.perform o a) (.question o v) []
  | action : Seen I D (.action a) (.io a) []
  | bind : Seen I D p e ks → Seen I D (.bind p q) e (.bind q :: ks)
  | map : Seen I D p e ks → Seen I D (.map p f B) e (.bind (.pure (.map f (.var 0)) B) :: ks)
  | thenDo : Seen I D p e ks → Seen I D (.thenDo p q) e (.bind (q.sub (weakenBy 1)) :: ks)
  | handle : Seen I D p e ks → e.passes I D h → Seen I D (.handle h p) e (.handle h :: ks)

def Open (I : Interface V) (ks : List (Wrapper V)) (A : SortOf V) (s : State) (Z : Port V) :=
  ∀ Γ a, Has Γ a A → AtPort I Γ s (surround ks (.pure a A)) Z

inductive Allowed (I : Interface V) : Signal V → Row → State → State → Prop where
  | question : I.input o v → d o s → Allowed I (.question o v) d s s
  | io : a.Valid s t → Allowed I (.io a) d s t

theorem Allowed.widen (a : Allowed I e d s t) (sub : Sub d δ) : Allowed I e δ s t := by
  cases a with
  | question h row => exact .question h (sub _ _ row)
  | io ok => exact .io ok

theorem Seen.cut (defs : WellFormed I D) (hit : Seen I D p e ks)
    (typed : Derive I [] s p X) :
    ∃ t, Allowed I e X.effects s t ∧ Open I ks (e.answer I) t X := by
  induction hit generalizing X s with
  | perform r =>
    cases typed with
    | perform a => exact ⟨_,.question (a.read r) ⟨rfl,rfl⟩,fun _ _ h =>
        ⟨empty,.pure h,fun _ _ => False.elim⟩⟩
  | action =>
    cases typed with
    | action ok => exact ⟨_,.io ok,fun _ _ h => (Derive.pure h).atPort⟩
  | bind _ ih =>
    cases typed with
    | bind a b =>
      obtain ⟨t,ok,frames⟩ := ih a
      exact ⟨t,ok.widen (fun _ _ => Or.inl),fun Γ x h =>
        (frames Γ x h).thenBind (b.append Γ).atPort⟩
  | thenDo _ ih =>
    cases typed with
    | thenDo a b =>
      obtain ⟨t,ok,frames⟩ := ih a
      exact ⟨t,ok.widen (fun _ _ => Or.inl),fun Γ x h =>
        (frames Γ x h).thenBind ((b.append Γ).weaken _).atPort⟩
  | map _ ih =>
    cases typed with
    | map a f =>
      obtain ⟨t,ok,frames⟩ := ih a
      refine ⟨t,ok,fun Γ x h => ?_⟩
      have z := (frames Γ x h).thenBind (Derive.pure (.map (Has.var (i := 0) rfl) f)).atPort
      exact z.widen fun _ _ e => Or.elim e id False.elim
  | @handle _ e _ h _ pass ih =>
    cases typed with
    | handle a row sort last =>
      obtain ⟨t,ok,frames⟩ := ih a
      refine ⟨t,?_,fun Γ x typed => ?_⟩
      · cases ok with
        | question arg mem =>
          exact .question arg ((defs.boundary h).forward (row _ _ mem) pass)
        | io valid => exact .io valid
      · have d := (frames Γ x typed).widen row
        rw [sort,last] at d
        exact d.handle.atPort

theorem Open.formal (d : Open I ks A s X) :
    AtPort I [A] s (surround ks (.pure (.var 0) A)) X :=
  d [A] _ (.var rfl)

def reinstall (m : Depth) (h : Nat) (ks : List (Wrapper V)) :=
  m.select ks (.handle h :: ks)

theorem Open.reinstall (d : Open I ks A s (I.region h).inside) (m : Depth) :
    Open I (SourceEntry.reinstall m h ks) A s
      (m.select (I.region h).inside (I.region h).outside) := by
  cases m with
  | shallow => exact d
  | deep => exact fun Γ x a => (d Γ x a).handle.atPort

def fill (A : SortOf V) (ks : List (Wrapper V)) : ClauseBody V → Body V
  | .stop p => p
  | .resume a q => .bind (surround ks (.pure a A)) q
  | .bind p q => .bind p (fill A ks q)
  | .branch b a p q => .branch b a (fill A ks p) (fill A ks q)

theorem ClauseType.plug (d : ClauseType I A s X Y Γ t c) (hole : Open I ks A s X)
    (shallow : Sub X.effects Y.effects) :
    AtPort I Γ t (fill A ks c) Y := by
  induction d with
  | stop _ p => exact p
  | resume a q =>
    exact ((hole _ _ a).thenBind q).widen fun o s h => Or.elim h (shallow o s) id
  | bind p sub _ ih =>
    exact (p.atPort.thenBind ih).widen fun o s h => Or.elim h (sub o s) id
  | branch a _ _ ih jh =>
    obtain ⟨_,left,row⟩ := ih
    obtain ⟨_,right,ext⟩ := jh
    exact ⟨_,.branch a left right,fun o s h => Or.elim h (row o s) (ext o s)⟩

end Koto.SourceEntry
