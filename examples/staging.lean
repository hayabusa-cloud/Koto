import Proof.Audit

/-! Finite expression images for annotated computations. Both children
    of a sequence must have images. A call, branch or pure evaluation
    may still be pending in the source machine. -/
namespace Koto.SourceEntry.Staging
open Kernel
open Sequence (State Action)
variable {V W : Type}

inductive Tag where
  | deep | shallow | reset | report | yieldTo | backoff
  deriving DecidableEq

def tag : Boundary V → Tag
  | .handler .deep .. => .deep
  | .handler .shallow .. => .shallow
  | .reset _ => .reset
  | .policy .report _ => .report
  | .policy (.yieldTo _) _ => .yieldTo
  | .policy (.backoff _) _ => .backoff

/-- Closed under structural staging. A bind carries an image under
    one additional binder. Each delimiter refers to its complete
    declaration in D, including any retry computation. -/
inductive Image (V : Type) where
  | pure (a : Atom V) (A : SortOf V)
  | bind (first tail : Image V)
  | map (first : Image V) (f : V → V) (B : SortOf V)
  | thenDo (first next : Image V)
  | question (o : Op) (a : Atom V)
  | action (a : Action)
  | delimit (kind : Tag) (h : Nat) (inner : Image V)

def reify (D : Definitions V) : Body V → Option (Image V)
  | .pure a A => some (.pure a A)
  | .bind p q => do return .bind (← reify D p) (← reify D q)
  | .map p f B => do return .map (← reify D p) f B
  | .thenDo p q => do return .thenDo (← reify D p) (← reify D q)
  | .perform o a => some (.question o a)
  | .action a => some (.action a)
  | .handle h p => do return .delimit (tag (D.boundary h)) h (← reify D p)
  | .call .. | .eval .. | .letIn .. | .branch .. => none

def reflect : Image V → Body V
  | .pure a A => .pure a A
  | .bind p q => .bind (reflect p) (reflect q)
  | .map p f B => .map (reflect p) f B
  | .thenDo p q => .thenDo (reflect p) (reflect q)
  | .question o a => .perform o a
  | .action a => .action a
  | .delimit _ h p => .handle h (reflect p)

/-- Direct execution image. The tag is redundant only after checking
    it against the declaration indexed by h. -/
def lower : Image V → Term V
  | .pure a _ => .ret a
  | .bind p q => .bind (lower p) (lower q)
  | .map p f _ => .bind (lower p) (.ret (.map f (.var 0)))
  | .thenDo p q => .bind (lower p) ((lower q).sub (weakenBy 1))
  | .question o a => .perform o a
  | .action a => .action a
  | .delimit _ h p => .handle h (lower p)

theorem lower_reflect (x : Image V) : lower x = (reflect x).lower := by
  induction x <;> simp_all only [lower,reflect,Body.lower]
  rfl

inductive Typed (I : Interface V) (D : Definitions V) :
    Context V → State → Image V → Port V → Prop where
  | pure : Has Γ a A → Typed I D Γ s (.pure a A) ⟨empty,A,s⟩
  | bind : Typed I D Γ s p X → Typed I D (X.result :: Γ) X.finish q Y →
      Typed I D Γ s (.bind p q) (seq X Y)
  | map : Typed I D Γ s p X → (∀ v, X.result v → B (f v)) →
      Typed I D Γ s (.map p f B) ⟨X.effects,B,X.finish⟩
  | thenDo : Typed I D Γ s p X → Typed I D Γ X.finish q Y →
      Typed I D Γ s (.thenDo p q) (seq X Y)
  | question : Has Γ a (I.input o) → Typed I D Γ s (.question o a) ⟨one o s,I.answer o,s⟩
  | action : a.Valid s t → Typed I D Γ s (.action a) ⟨empty,I.reply a,t⟩
  | delimit : k = tag (D.boundary h) → Typed I D Γ s p X → Sub X.effects (I.region h).inside.effects →
      X.result = (I.region h).inside.result → X.finish = (I.region h).inside.finish →
      Typed I D Γ s (.delimit k h p) (I.region h).outside

variable {I : Interface V} {D : Definitions V} {X : Port V}
  {σ : Nat → Atom V} {s : State} {Γ : Context V}

theorem Typed.reflects (d : Typed I D Γ s x X) :
    Derive I Γ s (reflect x) X ∧ reify D (reflect x) = some x := by
  induction d with
  | pure h => exact ⟨.pure h,rfl⟩
  | bind _ _ first second =>
    exact ⟨.bind first.1 second.1,by simp [reflect,reify,first.2,second.2]⟩
  | map _ ok first => exact ⟨.map first.1 ok,by simp [reflect,reify,first.2]⟩
  | thenDo _ _ first second =>
    exact ⟨.thenDo first.1 second.1,by simp [reflect,reify,first.2,second.2]⟩
  | question h => exact ⟨.perform h,rfl⟩
  | action h => exact ⟨.action h,rfl⟩
  | delimit eq _ ext sort endState inner =>
    exact ⟨.handle inner.1 ext sort endState,by simp [reflect,reify,inner.2,eq]⟩

theorem image_iff (d : Derive I Γ s p X) :
    reify D p = some x ↔ Typed I D Γ s x X ∧ reflect x = p := by
  constructor
  · induction d generalizing x <;> simp only [reify,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,reduceCtorEq] <;> intro h
    case pure a => subst x; exact ⟨.pure a,rfl⟩
    case perform a => subst x; exact ⟨.question a,rfl⟩
    case action a => subst x; exact ⟨.action a,rfl⟩
    case bind l r =>
      obtain ⟨_,f,_,g,rfl⟩ := h
      exact ⟨.bind (l f).1 (r g).1,by rw [reflect,(l f).2,(r g).2]⟩
    case map ok l =>
      obtain ⟨_,f,rfl⟩ := h
      exact ⟨.map (l f).1 ok,by rw [reflect,(l f).2]⟩
    case thenDo l r =>
      obtain ⟨_,f,_,g,rfl⟩ := h
      exact ⟨.thenDo (l f).1 (r g).1,by rw [reflect,(l f).2,(r g).2]⟩
    case handle ext sort finish inner =>
      obtain ⟨_,f,rfl⟩ := h
      exact ⟨.delimit rfl (inner f).1 ext sort finish,by rw [reflect,(inner f).2]⟩
    all_goals contradiction
  · rintro ⟨ty,rfl⟩
    exact ty.reflects.2

def Image.sub (σ : Nat → Atom V) : Image V → Image V
  | .pure a A => .pure (a.sub σ) A
  | .bind p q => .bind (p.sub σ) (q.sub (under σ))
  | .map p f B => .map (p.sub σ) f B
  | .thenDo p q => .thenDo (p.sub σ) (q.sub σ)
  | .question o a => .question o (a.sub σ)
  | .action a => .action a
  | .delimit k h p => .delimit k h (p.sub σ)

theorem reflect_sub (x : Image V) (σ : Nat → Atom V) :
    reflect (x.sub σ) = (reflect x).sub σ := by
  induction x generalizing σ <;> simp [Image.sub,reflect,Body.sub, *]

theorem Typed.sub (d : Typed I D Γ s x X) (a : Assign Γ Ψ σ) :
    Typed I D Ψ s (x.sub σ) X := by
  induction d generalizing Ψ σ with
  | pure h => exact .pure (h.sub a)
  | bind _ _ f q => exact .bind (f a) (q (a.under _))
  | map _ ok f => exact .map (f a) ok
  | thenDo _ _ f q => exact .thenDo (f a) (q a)
  | question h => exact .question (h.sub a)
  | action ok => exact .action ok
  | delimit eq _ ext sort stop f => exact .delimit eq (f a) ext sort stop

theorem close (d : Typed I D Γ s x X) (a : Assign Γ Ψ σ) :
    reify D ((reflect x).sub σ) = some (x.sub σ) ∧
      lower (x.sub σ) = (lower x).sub σ ∧
      Kernel.Typed I Ψ X.effects s (lower (x.sub σ)) X.result X.finish := by
  have stage := (d.sub a).reflects
  exact ⟨by rw [← reflect_sub]; exact stage.2,
    by rw [lower_reflect,reflect_sub,Body.sub_lower,lower_reflect],
    by rw [lower_reflect]; exact stage.1.lower⟩

/-- Stop at the first finite image. Each source contraction is charged
    explicitly. Nothing here allows the evaluator to hide divergence. -/
inductive Prepare (I : Interface V) (D : Definitions V) : Body V → Nat → Image V → Prop where
  | ready : reify D p = some x → Prepare I D p 0 x
  | pending : reify D p = none → Contract I D p q → Prepare I D q n x →
      Prepare I D p (n+1) x

theorem Prepare.history (d : Prepare I D p n x) (ty : Derive I [] s p X)
    (wf : WellFormed I D) (g : Gate V W) (loans : Lifetime.Loans)
    (clock : Clock W) (host : Installed.Host) :
    History I D g loans ⟨.active p,clock,host⟩ (List.replicate n .silent)
      ⟨.active (reflect x),clock,host⟩ ∧
    ∃ δ, Typed I D [] s x ⟨δ,X.result,X.finish⟩ ∧ Sub δ X.effects := by
  induction d generalizing X with
  | ready h =>
    obtain ⟨typed,rfl⟩ := (image_iff ty).mp h
    exact ⟨.nil,_,typed,.refl _⟩
  | pending _ step _ ih =>
    obtain ⟨_,typed,inc⟩ := step.preserves wf ty
    obtain ⟨run,δ,valid,more⟩ := ih typed
    rw [List.replicate_succ]
    exact ⟨.cons (.contract step) run,δ,valid,more.trans inc⟩

/-- A silent successor is unique in the annotated language, even
    when the lowered term forgets annotations on the captured stack. -/
private theorem seen_unique (l : Seen I D p e ks) (r : Seen I D p e' js) :
    e = e' ∧ ks = js := by
  induction l generalizing e' js with
  | perform l => cases r with
    | perform r => cases Option.some.inj (l.symm.trans r); exact ⟨rfl,rfl⟩
  | action => cases r; exact ⟨rfl,rfl⟩
  | bind _ ih =>
    cases r with
    | bind h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | map _ ih =>
    cases r with
    | map h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | thenDo _ ih =>
    cases r with
    | thenDo h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | handle _ _ ih =>
    cases r with
    | handle h _ => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

private theorem exclusive (seen : Seen I D p (.question o v) ks) (step : Contract I D p q) :
    False := by
  have ask : Exposed D.lower p.lower o v (ks.map Wrapper.lower) := seen.lower
  have bad := ask.inspect.symm.trans step.lower.inspect
  contradiction

theorem contract_unique (l : Contract I D p q) (r : Contract I D p y) : q = y := by
  induction l generalizing y <;> cases r <;> try rfl
  case eval.eval =>
    rename_i l x _ _ y r
    cases Option.some.inj (l.symm.trans r)
    cases RecursiveFunctions.deterministic x y
    rfl
  case eval.result =>
    rename_i l x _ y r
    cases Option.some.inj (l.symm.trans r)
    exact False.elim (y.no_step x)
  case result.eval =>
    rename_i l x _ _ y r
    cases Option.some.inj (l.symm.trans r)
    exact False.elim (x.no_step y)
  case result.result =>
    rename_i l _ _ _ r
    cases Option.some.inj (l.symm.trans r)
    rfl
  case capture.capture =>
    rename_i s f _ _ _ _ _ g t
    obtain ⟨h,rfl⟩ := seen_unique s t
    cases h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (f.symm.trans g))
    rfl
  all_goals first
    | (rename_i ih step; cases ih step; rfl)
    | (rename_i l _ r; cases Option.some.inj (l.symm.trans r); rfl)
    | solve_by_elim [False.elim,exclusive]
    | contradiction

theorem Prepare.unique (l : Prepare I D p n x) (r : Prepare I D p k y) :
    n = k ∧ x = y := by
  induction l generalizing k with
  | ready ok =>
    cases r with
    | ready eq => exact ⟨rfl,Option.some.inj (ok.symm.trans eq)⟩
    | pending absent => rw [ok] at absent; contradiction
  | pending absent step _ ih =>
    cases r with
    | ready ok => rw [ok] at absent; contradiction
    | pending _ other rest =>
      cases contract_unique step other
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

/-- A well-typed pending computation can take a step forever. -/
def spin : Body V := .eval (.app RecursiveFunctions.loop .unit) .nil .unit

theorem loop_pending (I : Interface V) (D : Definitions V) (s : State) :
    Derive I [] s spin ⟨empty,I.eval .unit,s⟩ ∧ Contract I D spin spin ∧
      ¬ ∃ n x, Prepare I D spin n x := by
  have step : Contract I D spin spin := .eval rfl (RecursiveFunctions.loop_unfold .unit)
  refine ⟨.eval (.app (RecursiveFunctions.loop_type _ _) .unit) .nil,step,?_⟩
  rintro ⟨n,x,h⟩
  induction n with
  | zero => cases h with | ready eq => contradiction
  | succ n ih =>
    cases h with
    | pending _ next rest => cases contract_unique step next; exact ih rest

/-- At a reached source cut, a finite staging prefix leaves the clock
    and host untouched. Executing the image gives exactly the same
    answer or refusal for every suffix. -/
theorem Prepare.execution {g : Gate V W} {a : Start A V W} {loans : Lifetime.Loans}
    {clock : Clock W} {host : Installed.Host} {slots : Installed.Slots}
    (wf : WellFormed I D) (gate : g.Valid I ambient)
    (ok : Linked I D g ambient slots loans X a ⟨.active p,clock,host⟩)
    (d : Prepare (I.frame a.inventory) D p n x) :
    Linked I D g ambient slots loans X a ⟨.active (reflect x),clock,host⟩ ∧
    ∀ ls, execute D.lower g loans ⟨.active p.lower,clock,host⟩ (List.replicate n .silent ++ ls) =
      execute D.lower g loans ⟨.active (lower x),clock,host⟩ ls := by
  obtain ⟨_,_,_,_,ty,_⟩ := ok.source
  obtain ⟨hist,_⟩ := d.history ty (wf.frame _) g loans clock host
  refine ⟨ok.after wf gate hist,fun ls => ?_⟩
  have suffix {m k : Node V W} {pre} (r : Run D.lower g loans m pre k) :
      execute D.lower g loans m (pre ++ ls) = execute D.lower g loans k ls := by
    induction r with
    | nil => rfl
    | cons step _ ih => rw [List.cons_append,execute,step.advance]; exact ih
  rw [lower_reflect]
  exact suffix hist.lower

theorem after_let (D : Definitions V) (I : Interface V) (v : V) (A : SortOf V) :
    Prepare I D (.letIn (.lit v) A (.pure (.var 0) A)) 1 (.pure (.lit v) A) :=
  .pending rfl (.letIn rfl) (.ready rfl)

theorem no_shortcut (D : Definitions V) (p : Body V) :
    reify D (.thenDo p spin) = none := by
  simp only [reify,spin]
  cases reify D p <;> rfl

theorem wrong_policy (d : D.boundary h = .policy (.backoff delayBody) f) :
    ¬ Typed I D Γ s (.delimit .yieldTo h x) X := by
  intro bad
  cases bad with
  | delimit eq => simp [d,tag] at eq

def structural : Body V → Bool
  | .pure .. | .perform .. | .action .. => true
  | .map p .. | .handle _ p => structural p
  | .bind p q | .thenDo p q => structural p && structural q
  | .branch .. | .letIn .. | .call .. | .eval .. => false

theorem immediate (D : Definitions V) (p : Body V) :
    (reify D p).isSome = structural p := by
  induction p with
  | bind p q l r | thenDo p q l r =>
    rw [structural,← l,← r,reify]
    cases reify D p <;> cases reify D q <;> rfl
  | map p _ _ inner | handle _ p inner =>
    rw [structural,← inner,reify]
    cases reify D p <;> rfl
  | _ => rfl

theorem structural_sub (p : Body V) (σ : Nat → Atom V) :
    structural (p.sub σ) = structural p := by
  induction p generalizing σ <;> simp [Body.sub,structural, *]

/-- Source admission always yields a live configuration. Structural
    staging succeeds precisely on this syntactic domain. On success
    the execution image has the original source histories at every
    suffix, including its result, clock and host ledger. -/
theorem entry {e : Source C A V k} {g : Gate V W} {u : Inputs V W}
    {slots : Installed.Slots} {ambient : W → Prop}
    (loans : Lifetime.Loans) (d : Judgment I Γ schema session e out X)
    (wf : WellFormed I D) (inputs : Supplies Γ schema slots u)
    (gate : g.Valid I ambient) (world : ambient u.clock.world) :
    ∃ a p, (∀ b, Enter schema e u b ↔ b = a) ∧
      (start e u a).control = .active p ∧
      Linked I D g ambient slots loans X a (start e u a) ∧
      (reify D p).isSome = structural (surround e.frames e.body) ∧
      ∀ x, reify D p = some x →
        (∃ s δ, Typed (I.frame a.inventory) D [] s x
          ⟨δ,(goal I X a).result,(goal I X a).finish⟩ ∧ Sub δ (goal I X a).effects) ∧
        ∀ ls y, execute D.lower g loans ⟨.active (lower x),u.clock,⟨a.inventory,{}⟩⟩ ls = some y ↔
          ∃ n, History (I.frame a.inventory) D g loans (start e u a) ls n ∧ n.lower = y := by
  obtain ⟨a,unique,_,_,_,_,ok⟩ := soundness loans d wf inputs gate world
  let p := Body.bind ((surround e.frames e.body).sub (e.close u.values a.observations))
    (.action (.release a.owner))
  refine ⟨a,p,unique,rfl,ok,?_,?_⟩
  · simp [immediate,p,structural,structural_sub]
  · intro x ready
    obtain ⟨_,s,_,δ,ty,inc⟩ := ok.source
    obtain ⟨image,same⟩ := (image_iff ty).mp ready
    refine ⟨⟨s,δ,image,inc⟩,fun ls y => ?_⟩
    rw [lower_reflect,same]
    exact ok.accepts _ _

def atClose (m : Depth) (i : CloseCut.Timing) : Image Bool :=
  .delimit (match m with | .deep => .deep | .shallow => .shallow) 0
    (match i with
    | .before => .bind (.question .ask (.var 0)) (.action .close)
    | .after => .bind (.action .close) (.question .ask (.var 1)))

theorem keeps_close (m : Depth) (i : CloseCut.Timing) (v : Bool) :
    Typed (CloseCut.signature i) (Checks.declarations m) [(Checks.source i v).sort]
      CloseCut.waiting (atClose m i) (CloseCut.port i) := by
  cases Checks.judgment i v with
  | letOwner _ _ d _ =>
    apply ((image_iff d).mp _).1
    cases m <;> cases i <;> rfl

theorem cannot_close_twice (I : Interface V) (D : Definitions V) :
    ¬ Typed I D Γ CloseCut.finished (.action .close) X := by
  intro bad
  cases bad with
  | action step => cases step

/-- A single sequence of labels fixes the source configuration itself.
    This is stronger than agreement after erasing annotations. -/
theorem change_unique (l : Change I D g loans m label x)
    (r : Change I D g loans m label y) : x = y := by
  cases l with
  | contract p =>
    cases r with
    | contract q => cases contract_unique p q; rfl
  | save p =>
    cases r with
    | save q =>
      obtain ⟨eq,rfl⟩ := seen_unique p q
      cases eq
      rfl
  | answer => cases r; rfl
  | host l =>
    cases r with
    | host r => cases Option.some.inj (l.symm.trans r); rfl
  | poll p l =>
    cases r with
    | poll q r =>
      obtain ⟨_,rfl⟩ := seen_unique p q
      cases Option.some.inj (l.symm.trans r)
      rfl

theorem history_unique (l : History I D g loans m ls x)
    (r : History I D g loans m ls y) : x = y := by
  induction l generalizing y with
  | nil => cases r; rfl
  | cons first _ ih =>
    cases r with
    | cons next tail => cases change_unique first next; exact ih tail

#koto_audit lower_reflect
#koto_audit Typed.reflects
#koto_audit image_iff
#koto_audit close
#koto_audit Prepare.history
#koto_audit contract_unique
#koto_audit Prepare.unique
#koto_audit loop_pending
#koto_audit Prepare.execution
#koto_audit after_let
#koto_audit no_shortcut
#koto_audit wrong_policy
#koto_audit immediate
#koto_audit entry
#koto_audit keeps_close
#koto_audit cannot_close_twice
#koto_audit change_unique
#koto_audit history_unique

end Koto.SourceEntry.Staging
