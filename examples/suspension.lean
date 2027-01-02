import Proof.Audit

/-! A pending exception in the finite open-frame model. The choice of a
    public exit label is independent of the permission to take that exit. -/
namespace Koto.Examples.Pending

open OpenHandler (Frames erase quiet)
open EffectHandler (Tree)

open OpenHandler.Pending (Use observe)

variable {Op : Type} {R : Op → Type} {E A X V D : Type}

/-- Specialize the library's one-use test to two suspensions at the same
    environment, with the same public view of their resumed computation. -/
theorem observations_iff (p q : Frames Op R (E × A) X) (env : E)
    (left right : D → Prop) (view : Tree Op R X → V) :
    (∀ u result, observe p env left view u result ↔ observe q env right view u result) ↔
      (∀ a, view (erase p (env,a)) = view (erase q (env,a))) ∧
      quiet p = quiet q ∧ (∀ d, left d ↔ right d) :=
  OpenHandler.Pending.observations_iff p q env env left right view

/-- The local exception has one parameter and no possible answer.
    Its caller may have already arranged to close the session after it. -/
def tail (close : Bool) : Frames Unit (fun _ => Empty) (Unit × Empty) Unit :=
  let done := Frames.ret (fun _ => ())
  if close then .act (fun _ => .close) done else done

def request (close : Bool) : Frames Unit (fun _ => Empty) Unit Unit :=
  .ask () (tail close)

private def denied (_ : Unit) := False
private def label (_ : Tree Unit (fun _ => Empty) Unit) := ()

/-- The event and its continuation as a function on actual answers coincide.
    The runner still has different open code to account for at disposal. -/
theorem same_request : erase (request true) () = erase (request false) () := by
  apply congrArg (Tree.ask ())
  exact funext (fun (a : Empty) => a.elim)

theorem saved_close : Sequence.Action.Valid .close ⟨[],some .end⟩ ⟨[],none⟩ :=
  .close

theorem old_exit_impossible :
    ¬ (Nonempty Empty ∨ ∃ d, denied d) := by
  intro possible
  rcases possible with answers | exits
  · exact answers.elim (fun a => a.elim)
  · obtain ⟨_,h⟩ := exits
    exact h

theorem no_exit (u : Use Empty Unit) (result : Option Unit) :
    ¬ observe (tail true) () denied label u result := by
  cases u with
  | resume a => exact a.elim
  | discard => simp [observe,tail,quiet]
  | abort d => simp [observe,denied]

theorem disposal_observable :
    observe (tail false) () denied label .discard none ∧
    ¬ observe (tail true) () denied label .discard none :=
  ⟨⟨rfl,rfl⟩,no_exit .discard none⟩

/-- A named disposition is a separate input of the allowed exit. -/
theorem named_exit (permit : D → Prop) (d : D) :
    observe (tail true) () permit label (.abort d) none ↔ permit d := by
  simp [observe]

open CloseCut (dispose waiting finished frames)

inductive Exit where
  | disconnect

/-- In this example error 7 is terminal for the sole active role.
    The owner supplies a separate finalization route. -/
def permits (routed : Bool) (ctrl : Sequence.Control) : Exit → Sequence.State → Sequence.State → Prop
  | .disconnect, s, t => routed = true ∧ ctrl = .fail 7 ∧
      s.session = some .end ∧ t.session = none ∧ s.owned = t.owned

theorem routed_exit (m : Kernel.Depth) (rs : List Sequence.Resource) :
    let slot := (some (Kernel.capture m 0 (frames .before)),waiting.frame rs)
    let spent := (none,finished.frame rs)
    let finish := dispose (permits true (.fail 7)) .before m rs
    finish (.abort .disconnect) slot spent ∧
    ¬ finish .discard slot spent ∧
    ¬ dispose (permits false (.fail 7)) .before m rs (.abort .disconnect) slot spent ∧
    ¬ dispose (permits true .wouldBlock) .before m rs (.abort .disconnect) slot spent ∧
    ∀ u next, ¬ finish u spent next := by
  have test := fun routed ctrl =>
    CloseCut.terminal (permits routed ctrl) .disconnect m true rs
  obtain ⟨_,reject,iffAbort,spent⟩ := test true (.fail 7)
  exact ⟨iffAbort.mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,reject,
    fun h => Bool.noConfusion (((test false (.fail 7)).2.2.1.mp h).1),
    fun h => Sequence.Control.noConfusion (((test true .wouldBlock).2.2.1.mp h).2.1),spent⟩

/-- The event is already visible even when the runner admits no exit. -/
theorem pending_without_exit :
    (∃ k, erase (request true) () = Tree.ask () k) ∧
    (∀ u result, ¬ observe (tail true) () denied label u result) :=
  ⟨⟨_,rfl⟩,no_exit⟩

private def booleanTail (echo : Bool) : Frames Unit (fun _ => Empty) (Unit × Bool) Bool :=
  .ret fun (_,b) => echo && b

private def returned : Tree Unit (fun _ => Empty) Bool → Bool
  | .ret b => b
  | _ => false

/-- Sharing one possible resume does not settle the choice of answer. -/
theorem choice_of_answer :
    observe (booleanTail true) () denied returned (.resume false) (some false) ∧
    observe (booleanTail false) () denied returned (.resume false) (some false) ∧
    observe (booleanTail true) () denied returned (.resume true) (some true) ∧
    ¬ observe (booleanTail false) () denied returned (.resume true) (some true) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change some true ≠ some false
  decide

#koto_audit observations_iff
#koto_audit same_request
#koto_audit saved_close
#koto_audit old_exit_impossible
#koto_audit no_exit
#koto_audit disposal_observable
#koto_audit named_exit
#koto_audit routed_exit
#koto_audit pending_without_exit
#koto_audit choice_of_answer

end Koto.Examples.Pending

/-! Recover the evaluation context separately from the one-use continuation
    of the observed operation. A right operand may be active only after
    the left value has been obtained. -/
namespace Koto.Examples.Observation
open RunnerBoundary

inductive Context where
  | hole
  | left (k : Context) (right : Term)
  | right (left : Term) (v : Value left) (k : Context)
  | fst (k : Context)
  | snd (k : Context)

def Context.fill (e : Term) : Context → Term
  | .hole => e
  | .left k f => .pair (fill e k) f
  | .right f _ k => .pair f (fill e k)
  | .fst k => .fst (fill e k)
  | .snd k => .snd (fill e k)

theorem exposed (k : Context) : Boundary (k.fill .observe) := by
  induction k with
  | hole => exact .observe
  | left _ _ h => exact .left h
  | right _ v _ h => exact .right v h
  | fst _ h => exact .fst h
  | snd _ h => exact .snd h

theorem locate (b : Boundary e) : ∃ k : Context, k.fill .observe = e := by
  induction b with
  | observe => exact ⟨.hole,rfl⟩
  | @left _ f _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨.left k f,rfl⟩
  | right v _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨.right _ v k,rfl⟩
  | fst _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨.fst k,rfl⟩
  | snd _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨.snd k,rfl⟩

theorem unique : Function.Injective (Context.fill .observe) := by
  intro k l
  induction k generalizing l with
  | hole => cases l <;> simp [Context.fill]
  | left k f ih =>
    cases l with
    | left m g => simp [Context.fill]; rintro same rfl; exact ⟨ih same,rfl⟩
    | right e v m =>
      intro same
      exact (v.no_boundary ((Term.pair.inj same).1 ▸ exposed k)).elim
    | _ => simp [Context.fill]
  | right e v k ih =>
    cases l with
    | left m g =>
      intro same
      exact (v.no_boundary ((Term.pair.inj same).1.symm ▸ exposed m)).elim
    | right f w m =>
      intro same
      obtain ⟨rfl,eq⟩ := Term.pair.inj same
      rw [ih eq]
    | _ => simp [Context.fill]
  | fst k ih => cases l <;> simp [Context.fill]; exact fun eq => ih eq
  | snd k ih => cases l <;> simp [Context.fill]; exact fun eq => ih eq

/-- The frames outside a request depend only on its result type and
    authority, independently of where the runner stores the observation. -/
theorem replace_hole (k : Context) (before : Judgment true l (k.fill e) t r)
    (exchange : ∀ a, Typed e a → Typed f a) (same : owners e = owners f) :
    Judgment true l (k.fill f) t r := by
  obtain ⟨nodup,typed,perm⟩ := judgment_iff.mp before
  clear before
  refine judgment_iff.mpr ⟨nodup,?_,?_⟩
  · clear perm
    induction k generalizing t with
    | hole => exact exchange _ typed
    | left _ _ ih => cases typed with | pair a b => exact .pair (ih a) b
    | right _ _ _ ih => cases typed with | pair a b => exact .pair a (ih b)
    | fst _ ih => cases typed with | fst h u => exact .fst (ih h) u
    | snd _ ih => cases typed with | snd h u => exact .snd (ih h) u
  · have eq : owners (k.fill e) = owners (k.fill f) := by
      clear typed perm
      induction k <;> simp_all [Context.fill,owners]
    rwa [← eq]

#koto_audit locate
#koto_audit exposed
#koto_audit unique
#koto_audit replace_hole

/-- The answer to an observation lives in the runner. Its claim may
    identify a completed view or the unique right to a pending one. -/
inductive Output (Key : Type) where
  | handle (r : Sequence.Resource)
  | pure (v : Pure.Term) (done : Pure.Value v)
  | view (key : Key)
  | pair (a b : Output Key)

variable {Key : Type}

/-- Forget the runner's answer when checking the source type. -/
def Output.source : Output Key → Term
  | .handle r => .handle r
  | .pure v _ => .pure v
  | .view _ => .observe
  | .pair a b => .pair a.source b.source

def Output.claims : Output Key → List Key
  | .handle _ | .pure .. => []
  | .view k => [k]
  | .pair a b => a.claims ++ b.claims

/-- An actual finite evaluation records each answer in execution order.
    No rule inspects source typing or the expected set of claims. -/
inductive Returns : Term → List Key → Output Key → Prop where
  | handle : Returns (.handle r) [] (.handle r)
  | pure (v : Pure.Value a) : Returns (.pure a) [] (.pure a v)
  | answer : Returns .observe [k] (.view k)
  | step : Step e f → Returns f ks result → Returns e ks result
  | pair : Returns e xs a → Returns f ys b → Returns (.pair e f) (xs ++ ys) (.pair a b)
  | fst : Returns e ks (.pair a b) → Returns (.fst e) ks a
  | snd : Returns e ks (.pair a b) → Returns (.snd e) ks b

theorem Output.free {v : Output Key} (ty : Typed v.source t) (un : unrestricted t) :
    owners v.source = [] ∧ v.claims = [] := by
  induction v generalizing t with
  | handle | view => cases ty; contradiction
  | pure => exact ⟨rfl,rfl⟩
  | pair a b ih jh =>
    cases ty with
    | pair l r =>
      have left := ih l un.1
      have right := jh r un.2
      simp [source,owners,claims,left,right]

theorem Returns.preserves {v : Output Key} (ret : Returns e ks v) (typed : Typed e t) :
    Typed v.source t ∧ owners v.source = owners e ∧ v.claims = ks := by
  induction ret generalizing t with
  | handle | pure | answer => exact ⟨typed,rfl,rfl⟩
  | step s _ ih =>
    obtain ⟨ty,same,paid⟩ := ih (preservation typed s)
    exact ⟨ty,same.trans (s.keeps typed).symm,paid⟩
  | pair _ _ ih jh =>
    cases typed with
    | pair l r =>
      obtain ⟨a,hl,kl⟩ := ih l
      obtain ⟨b,hr,kr⟩ := jh r
      refine ⟨.pair a b,?_⟩
      simp [Output.source,owners,Output.claims,hl,hr,kl,kr]
  | fst _ ih =>
    cases typed with
    | fst p un =>
      obtain ⟨ty,same,paid⟩ := ih p
      cases ty with
      | pair l r =>
        obtain ⟨empty,none⟩ := Output.free r un
        exact ⟨l,by simpa [Output.source,owners,empty] using same,
          by simpa [Output.claims,none] using paid⟩
  | snd _ ih =>
    cases typed with
    | snd p un =>
      obtain ⟨ty,same,paid⟩ := ih p
      cases ty with
      | pair l r =>
        obtain ⟨empty,none⟩ := Output.free l un
        exact ⟨r,by simpa [Output.source,owners,empty] using same,
          by simpa [Output.claims,none] using paid⟩

theorem accounting {v : Output Key} (start : Judgment true l e t r)
    (ret : Returns e ks v) (fresh : ks.Nodup) :
    Judgment true l v.source t r ∧ (owners v.source ++ r).Nodup ∧
      v.claims = ks ∧ v.claims.Nodup := by
  obtain ⟨wf,ty,perm⟩ := judgment_iff.mp start
  obtain ⟨ty',held,rfl⟩ := ret.preserves ty
  have result := judgment_iff.mpr ⟨wf,ty',by rwa [held]⟩
  exact ⟨result,result.unique,rfl,fresh⟩

open Argument (width claims project)
open StagedExecution (Evaluates)

/-- The result type alone determines the number of response slots in
    this fragment. The term may still diverge before reaching any slot. -/
theorem count {v : Output Key} (ret : Returns e ks v) (typed : Typed e t) :
    ks.length = width t := by
  obtain ⟨ty,held,rfl⟩ := ret.preserves typed
  clear ret typed held
  induction v generalizing t with
  | pure | handle | view => cases ty; rfl
  | pair a b ih jh =>
    cases ty with
    | pair l r => simp [Output.claims,width,ih l,jh r]

theorem both (r : Sequence.Resource) (k j : Key) :
    let e := Term.snd (.pair (.pure .unit) (.pair .observe (.pair (.handle r) .observe)))
    let v := Output.pair (.view k) (.pair (.handle r) (.view j))
    Judgment true [r] e (.pair .frontier (.pair (.handle r.kind) .frontier)) [] ∧
    Returns e [k,j] v := by
  refine ⟨judgment_iff.mpr ⟨by simp,?_,.refl _⟩,?_⟩
  · exact .snd (.pair (.pure .unit) (.pair .observe (.pair .handle .observe))) trivial
  · exact .snd (.pair (.pure .unit) (.pair .answer (.pair .handle .answer)))

#koto_audit Returns.preserves
#koto_audit accounting
#koto_audit count
#koto_audit both

private theorem erase_value (v : Value e) : Value (project e) := by
  induction v with
  | handle => exact .handle
  | pure h => exact .pure h
  | pair _ _ a b => exact .pair a b

private theorem erase_step (s : Step e f) : Step (project e) (project f) := by
  induction s with
  | pure h => exact .pure h
  | left _ ih => exact .left ih
  | right v _ ih => exact .right (erase_value v) ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | first v w => exact .first (erase_value v) (erase_value w)
  | second v w => exact .second (erase_value v) (erase_value w)

private theorem through (ev : Evaluates e v) (k : Term → Term)
    (step : ∀ {x y}, Step x y → Step (k x) (k y))
    (last : Value v → Evaluates (k v) w) : Evaluates (k e) w := by
  induction ev with
  | value val => exact last val
  | step s _ ih => exact .step (step s) (ih last)

theorem Returns.erase {out : Output Key} (ret : Returns e ks out) :
    Evaluates (project e) (project out.source) := by
  induction ret with
  | handle => exact .value .handle
  | pure h => exact .value (.pure h)
  | answer => exact .value (.pure .unit)
  | step h _ ih => exact .step (erase_step h) ih
  | @pair l xs a r ys b _ _ ih jh =>
    refine through ih (fun v => .pair v (project r)) Step.left fun x => ?_
    exact through jh (.pair (project a.source)) (.right x) fun y => .value (.pair x y)
  | fst _ ih =>
    refine through ih .fst Step.fst fun h => ?_
    cases h with | pair x y => exact .step (.first x y) (.value x)
  | snd _ ih =>
    refine through ih .snd Step.snd fun h => ?_
    cases h with | pair x y => exact .step (.second x y) (.value y)

private theorem identity_result (v : Value e) (ev : Evaluates e r) : e = r := by
  cases ev with
  | value => rfl
  | step s => exact (v.no_step s).elim

private theorem pair_result (ev : Evaluates (.pair e f) v) :
    ∃ x y, Evaluates e x ∧ Evaluates f y ∧ v = .pair x y := by
  generalize eq : Term.pair e f = p at ev
  induction ev generalizing e f with
  | value val =>
    subst_vars
    cases val with | pair x y => exact ⟨_,_,.value x,.value y,rfl⟩
  | step h _ ih =>
    subst_vars
    cases h with
    | left s =>
      obtain ⟨x,y,a,b,rfl⟩ := ih rfl
      exact ⟨x,y,.step s a,b,rfl⟩
    | right _ s =>
      obtain ⟨x,y,a,b,rfl⟩ := ih rfl
      exact ⟨x,y,a,.step s b,rfl⟩

private theorem first_result (ev : Evaluates (.fst e) v) :
    ∃ y, Evaluates e (.pair v y) := by
  generalize eq : Term.fst e = p at ev
  induction ev generalizing e with
  | value val => subst_vars; cases val
  | step h tail ih =>
    subst_vars
    cases h with
    | fst s =>
      obtain ⟨y,rest⟩ := ih rfl
      exact ⟨y,.step s rest⟩
    | first x y =>
      rw [← identity_result x tail]
      exact ⟨_,.value (.pair x y)⟩

private theorem second_result (ev : Evaluates (.snd e) v) :
    ∃ x, Evaluates e (.pair x v) := by
  generalize eq : Term.snd e = p at ev
  induction ev generalizing e with
  | value val => subst_vars; cases val
  | step h tail ih =>
    subst_vars
    cases h with
    | snd s =>
      obtain ⟨x,rest⟩ := ih rfl
      exact ⟨x,.step s rest⟩
    | second x y =>
      rw [← identity_result y tail]
      exact ⟨_,.value (.pair x y)⟩

private theorem pure_result (ev : Evaluates (.pure e) v) :
    ∃ w : Output Nat, Returns (.pure e) [] w ∧ project w.source = v := by
  generalize eq : Term.pure e = p at ev
  induction ev generalizing e with
  | value val =>
    subst_vars
    cases val with | pure h => exact ⟨_,.pure h,rfl⟩
  | step s _ ih =>
    subst_vars
    cases s with
    | pure h =>
      obtain ⟨out,r,same⟩ := ih rfl
      exact ⟨out,.step (.pure h) r,same⟩


/-- Reattach the provider's keys in source order. Projection cannot
    discard a slot, even if its operand is an arbitrarily nested pair. -/
theorem restore (ty : Typed e t) (ev : Evaluates (project e) v) (base : Nat) :
    ∃ w : Output Nat, Returns e (claims base (width t)) w ∧ project w.source = v := by
  induction ty generalizing base v with
  | handle => exact ⟨_,.handle,identity_result .handle ev⟩
  | pure => exact pure_result ev
  | observe => exact ⟨_,.answer,identity_result (.pure .unit) ev⟩
  | @pair e a f b _ _ l r =>
    obtain ⟨x,y,u,w,rfl⟩ := pair_result ev
    obtain ⟨left,lret,rfl⟩ := l u base
    obtain ⟨right,rret,rfl⟩ := r w (base + width a)
    rw [width,claims,← List.range'_append_1]
    exact ⟨_,.pair lret rret,rfl⟩
  | fst _ un ih =>
    obtain ⟨y,rest⟩ := first_result ev
    obtain ⟨out,r,same⟩ := ih rest base
    rw [width,Argument.free un,Nat.add_zero] at r
    cases out <;> simp [Output.source,project] at same
    exact ⟨_,.fst r,same.1⟩
  | snd _ un ih =>
    obtain ⟨x,rest⟩ := second_result ev
    obtain ⟨out,r,same⟩ := ih rest base
    rw [width,Argument.free un,Nat.zero_add] at r
    cases out <;> simp [Output.source,project] at same
    exact ⟨_,.snd r,same.2⟩

/-- The executable runner and the independent source rule agree on the
    readout, the actual ordered claims and the minimum capacity. -/
theorem realizes (ty : Typed e t) (base : Nat) :
    (∃ k s, Argument.run cap ⟨e,0⟩ k = some s ∧ Argument.tick cap s = .finish ∧
        project s.term = v ∧ s.used = used) ↔
    used ≤ cap ∧ ∃ out : Output Nat, Returns e (claims base used) out ∧
      project out.source = v ∧ out.claims = claims base used ∧ out.claims.Nodup := by
  constructor
  · rintro ⟨k,s,ran,done,rfl,rfl⟩
    obtain ⟨ok,_,_,steps,_⟩ := Argument.prefix_sound (Argument.start ty) ran
    have h := Argument.progress ok
    rw [done] at h
    cases h with
    | done val paid =>
      obtain ⟨out,r,eq⟩ := restore ty (steps.evaluates val) base
      rw [← paid] at r
      have ids := (r.preserves ty).2.2
      exact ⟨ok.room,out,r,eq,ids,by rw [ids]; exact List.nodup_range'⟩
  · rintro ⟨room,out,r,rfl,_,_⟩
    have paid : used = width t := by simpa [claims] using count r ty
    subst used
    obtain ⟨k,s,ran,done,eq⟩ := (Argument.capacity ty).mpr ⟨room,r.erase⟩
    have h := Argument.progress (Argument.prefix_sound (Argument.start ty) ran).1
    rw [done] at h
    cases h with | done _ paid => exact ⟨k,s,ran,done,eq,paid⟩

#koto_audit Returns.erase
#koto_audit restore
#koto_audit realizes

/-- A syntactically present request is not evidence of demand. -/
theorem later (n : Nat) :
    let earlier := Term.pure (.app RecursiveFunctions.loop .unit)
    let input := Term.pair earlier .observe
    Typed input (.pair (.pure .unit) .frontier) ∧
    Argument.run 0 ⟨input,0⟩ n = some ⟨input,0⟩ ∧
    Argument.tick 0 ⟨input,0⟩ = .advance ⟨input,0⟩ := by
  refine ⟨.pair (.pure (.app (RecursiveFunctions.loop_type .unit .unit) .unit)) .observe,?_,rfl⟩
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

#koto_audit later

end Koto.Examples.Observation

/-! The input of a stored bind is the actual intermediate state.
    The right premise can therefore resume a nontrivial session. -/
namespace Koto.Examples.Bind
open OpenHandler (Frames erase obligations seq)
open EffectHandler (Tree Post)
open Sequence (Action State)
open Installed (Admissible Closed)

variable {Op : Type} {Ans : Op → Type} {E X Y : Type}
local notation "F" => Frames Op Ans

def Safe (p : F E X) (e : E) (s : State) (post : Post X) :=
  s.WF ∧ obligations p e ∧ Closed (erase p e) ∧ (erase p e).pre post s

private theorem next (a : Action) (s : State) (P : State → Prop) :
    (match a.advance s with | none => False | some u => P u) ↔
      ∃ u, a.Valid s u ∧ P u := by
  cases h : a.advance s <;> simp [h,← Action.advance_iff]

private theorem act (a : E → Action) (p : F E X) (e : E) (s : State) (post : Post X) :
    Safe (.act a p) e s post ↔ s.WF ∧ ∃ u, (a e).Valid s u ∧ Safe p e u post := by
  change (s.WF ∧ obligations p e ∧ Closed (erase p e) ∧
    (match (a e).advance s with | none => False | some u => (erase p e).pre post u)) ↔ _
  rw [next (a e) s ((erase p e).pre post)]
  constructor
  · rintro ⟨wf,ok,fin,u,step,post⟩
    exact ⟨wf,u,step,step.preserves_wf wf,ok,fin,post⟩
  · rintro ⟨wf,u,step,_,ok,fin,post⟩
    exact ⟨wf,ok,fin,u,step,post⟩

private theorem recv (p : F (E × Bool) X) (e : E) (s : State) (post : Post X) :
    Safe (.recv p) e s post ↔
      s.WF ∧ ∃ u, (Action.recv .bool).Valid s u ∧ ∀ b, Safe p (e,b) u post := by
  change (s.WF ∧ (∀ b, obligations p (e,b)) ∧ (∀ b, Closed (erase p (e,b))) ∧
    (match (Action.recv .bool).advance s with
     | none => False | some u => ∀ b, (erase p (e,b)).pre post u)) ↔ _
  rw [next (.recv .bool) s (fun u => ∀ b, (erase p (e,b)).pre post u)]
  constructor
  · rintro ⟨wf,ok,fin,u,step,post⟩
    exact ⟨wf,u,step,fun b => ⟨step.preserves_wf wf,ok b,fin b,post b⟩⟩
  · rintro ⟨wf,u,step,branches⟩
    exact ⟨wf,fun b => (branches b).2.1,fun b => (branches b).2.2.1,
      u,step,fun b => (branches b).2.2.2⟩

private theorem branch (f : E → Bool) (p q : F E X) (e : E) (s : State) (post : Post X) :
    Safe (.branch f p q) e s post ↔ if f e then Safe p e s post else Safe q e s post := by
  cases h : f e <;> simp [Safe,erase,obligations,h]

private theorem guard_ok (b : Bool) (p : F E X) (e : E) (s : State) (post : Post X) :
    Safe (.guard b p) e s post ↔ b = true ∧ Safe p e s post := by
  simp [Safe,obligations,erase,and_assoc,and_left_comm,and_comm]

/-- The right premise is checked at every reachable return with precisely
    the resources and local session left by the first computation. -/
theorem cut (p : F E X) (q : F X Y) (e : E) (s : State) (post : Post Y) :
    Safe (seq p q) e s post ↔ Safe p e s (fun x u => Safe q x u post) := by
  induction p generalizing s with
  | ret x =>
    simp [Safe,seq,OpenHandler.obligations_rename,OpenHandler.erase_rename,obligations,erase,
      Closed,Tree.pre]
  | act _ _ ih => simp only [seq,act,ih]
  | recv _ ih => simp only [seq,recv,ih]
  | branch _ _ _ yes no => simp only [seq,branch,yes,no]
  | ask => simp [Safe,seq,erase,Closed]
  | guard _ _ ih => simp only [seq,guard_ok,ih]

theorem admission (p : F E X) (q : F X Sequence.Value) (e : E) (s : State) (out : Sequence.Result) :
    Admissible (seq p q) e s out ↔ Safe p e s (fun x u => Admissible q x u out) :=
  cut p q e s (fun v last => (⟨v.type,last⟩ : Sequence.Result) = out)

theorem left (v : E → X) (q : F X Y) (e : E) (s : State) (post : Post Y) :
    Safe (seq (.ret v) q) e s post ↔ Safe q (v e) s post := by
  simp only [Safe,seq,OpenHandler.obligations_rename,OpenHandler.erase_rename]

/-- A one-use continuation closes the session. Requiring its body to be
    session-free at a reusable function type would reject this bind. -/
def finish : Frames Unit (fun _ => Unit) Bool Sequence.Value :=
  .act (fun _ => .close) (.ret Sequence.Value.bool)

theorem stored_close (b : Bool) :
    let p := seq (.ret fun _ : Unit => b) finish
    Admissible p () ⟨[],some .end⟩ ⟨.bool,⟨[],none⟩⟩ ∧
      erase p () = .act .close (.ret (.bool b)) ∧
      ¬ (erase finish b).pre (fun _ last => last.session = some .end) ⟨[],some .end⟩ := by
  refine ⟨⟨List.nodup_nil,trivial,trivial,rfl⟩,rfl,?_⟩
  intro h
  change (none : Option Sequence.Session) = some .end at h
  cases h

#koto_audit cut
#koto_audit admission
#koto_audit left
#koto_audit stored_close

end Koto.Examples.Bind

/-! One reset, with an arbitrary sequence of binds up to each shift.
    The answer type R stays fixed. The caller outside the reset may have
    a different answer type and additional effect delimiters. -/
namespace Koto.Examples.Prompt
open OpenHandler (Frames erase quiet obligations allReturns)
open EffectHandler (Tree)
open SavedStack (Stack OpenFrame plug)

inductive Cont (Op : Type) (Ans : Op → Type) (R : Type) : Type → Type → Type 1 where
  | pure (v : E → X) : Cont Op Ans R E X
  | bind (p : Cont Op Ans R E A) (q : Cont Op Ans R (E × A) X) : Cont Op Ans R E X
  | branch (b : E → Bool) (p q : Cont Op Ans R E X) : Cont Op Ans R E X
  | stop (body : Frames Op Ans E R) : Cont Op Ans R E X
  | resume (a : X) (after : Frames Op Ans R R) : Cont Op Ans R E X

variable {Op : Type} {Ans : Op → Type} {R E X : Type}
local notation "F" => Frames Op Ans
local notation "C" => Cont Op Ans R

/-- A source continuation carries a disposition even when there is no
    value to which the continuation can be applied. -/
@[ext] structure Meaning (Op : Type) (Ans : Op → Type) (E R : Type) where
  drop : Bool
  accepts : E → Prop
  run : E → Tree Op Ans R

local notation "M" => Meaning Op Ans

def read (p : F E R) : M E R := ⟨quiet p,obligations p,erase p⟩

def precompose (k : M E R) (f : D → E) : M D R :=
  ⟨k.drop,fun e => k.accepts (f e),fun e => k.run (f e)⟩

/-- Direct interpretation. A shift may stop or invoke k once. A bind
    passes only the code inside the nearest reset to its left operand. -/
def eval {E X : Type} (p : C E X) (k : M (E × X) R) : M E R :=
  match p with
  | .pure v => precompose k fun e => (e,v e)
  | .bind p q => eval p (eval q (precompose k fun e => (e.1.1,e.2)))
  | .branch b p q =>
      let l := eval p k
      let r := eval q k
      ⟨l.drop && r.drop,fun e => if b e then l.accepts e else r.accepts e,
        fun e => if b e then l.run e else r.run e⟩
  | .stop body => ⟨k.drop && quiet body,fun e => k.drop = true ∧ obligations body e,erase body⟩
  | .resume a after =>
      ⟨k.drop && quiet after,
       fun e => k.accepts (e,a) ∧ allReturns (k.run (e,a)) (obligations after),
       fun e => (k.run (e,a)).bind (erase after)⟩

/-- Emit the captured context as ordinary open frames. The stop guard
    checks the whole saved code before erasing its formal answer. -/
def lower {E X : Type} (p : C E X) (k : F (E × X) R) : F E R :=
  match p with
  | .pure v => OpenHandler.rename (fun e => (e,v e)) k
  | .bind p q => lower p (lower q (OpenHandler.rename (fun e => (e.1.1,e.2)) k))
  | .branch b p q => .branch b (lower p k) (lower q k)
  | .stop body => .guard (quiet k) body
  | .resume a after => OpenHandler.dispatch (.resume a after) k

theorem precompose_read (p : F E R) (f : D → E) :
    read (OpenHandler.rename f p) = precompose (read p) f := by
  ext <;> simp [read,precompose,OpenHandler.quiet_rename,OpenHandler.erase_rename,
    OpenHandler.obligations_rename]

theorem exact_lower (p : C E X) (k : F (E × X) R) : read (lower p k) = eval p (read k) := by
  induction p with
  | pure => exact precompose_read ..
  | bind p q hp hq => rw [lower,eval,hp,hq,precompose_read]
  | stop => rfl
  | branch b p q hp hq =>
    rw [lower,eval,← hp,← hq]
    ext <;> simp [read,quiet,obligations,erase]
  | resume a after =>
    apply Meaning.ext
    · simp [read,lower,eval,OpenHandler.dispatch,OpenHandler.quiet_seq,OpenHandler.quiet_rename]
    · funext e
      exact propext (OpenHandler.resume_obligations k a after e)
    · funext e
      simp [read,lower,eval,OpenHandler.dispatch,OpenHandler.erase_seq,OpenHandler.erase_rename]

def reset (p : C E R) := lower p (.ret Prod.snd)

def interpret (p : C E R) : M E R :=
  eval p ⟨true,fun _ => True,fun e => .ret e.2⟩

theorem delimiter (p : C E R) : read (reset p) = interpret p := exact_lower ..

/-- D-SHIFT in a bind context. The code stored at capture has the
    semantics of resetting the entire open tail. Only actual returns
    of this tail can create obligations for the suffix. -/
theorem capture (q : C (E × A) R) (a : A) (after : F R R) (e : E) :
    let p := reset (.bind (.resume a after) q)
    erase p e = ((interpret q).run (e,a)).bind (erase after) ∧
    (obligations p e ↔ (interpret q).accepts (e,a) ∧
       allReturns ((interpret q).run (e,a)) (obligations after)) := by
  rw [← delimiter]
  exact ⟨(OpenHandler.erase_seq ..).trans (by rw [OpenHandler.erase_rename]; rfl),
    OpenHandler.resume_obligations (reset q) a after e⟩

theorem abandon (q : C (E × A) R) (exit : F E R) (e : E) :
    obligations (reset (.bind (.stop exit) q)) e ↔
      (interpret q).drop = true ∧ obligations exit e := by
  rw [← delimiter]
  rfl

theorem contexts (p : C E R) (k : Stack (OpenFrame Op Ans) R X) (e : E) :
    erase (plug k (reset p)) e =
      (k.map OpenFrame.lower).interpret (V := Tree Op Ans) SavedStack.Frame.run
        ((interpret p).run e) := by
  rw [SavedStack.erase_plug,← delimiter]
  rfl

open StagedExecution (Supplies Body Contract Checked Progress Typed Run)
open RunnerBoundary (Term Value)

def Valid (m : M Term Sequence.Value) (c : Contract) :=
  ∀ v, Value v → Supplies c v →
    c.input.WF ∧ m.accepts v ∧ Installed.Closed (m.run v) ∧
      (m.run v).pre (fun x last => (⟨x.type,last⟩ : Sequence.Result) = c.output) c.input

def body (p : Cont Op Ans Sequence.Value Term Sequence.Value) :
    Body Op Ans Sequence.Value := ⟨reset p,.done⟩

/-- Neither an endpoint check nor any assumption on a target step occurs
    in the source criterion. -/
theorem check_iff (p : Cont Op Ans Sequence.Value Term Sequence.Value) :
    Checked (body p) slots c ↔
    Installed.fits slots c.input.owned ∧ Valid (interpret p) c := by
  rw [← delimiter]
  rfl

theorem soundness {p : Cont Op Ans Sequence.Value Term Sequence.Value}
    (schema : Installed.fits slots c.input.owned) (good : Valid (interpret p) c)
    (initial : Supplies c e) (trace : Run (body p) slots loans (.pending e) events last) :
    Typed slots loans c last ∧ Progress (body p) slots loans c last :=
  StagedExecution.soundness (m := .pending e) ((check_iff p).mpr ⟨schema,good⟩) initial trace

/-- A saved computation can close the session without receiving any data.
    The answer type of the first shift is empty. No application of the
    saved code to concrete values can witness the outstanding close. -/
def skip (pending : Bool) : Cont Unit (fun _ => Empty) Unit Unit Unit :=
  .bind (A := Empty) (.stop (.ret id))
    (.stop (if pending then .act (fun _ => .close) (.ret fun _ => ())
      else .ret fun _ => ()))

theorem same_returns : (interpret (skip true)).run = (interpret (skip false)).run := rfl

theorem different_exits :
    ¬ obligations (reset (skip true)) () ∧ obligations (reset (skip false)) () := by
  exact ⟨fun h => Bool.noConfusion h.1, rfl, trivial⟩

/-- The saved close runs before the post-resume suffix. -/
def take (suffix : Frames Unit (fun _ => Empty) Unit Unit) :
    Cont Unit (fun _ => Empty) Unit Unit Unit :=
  .bind (.resume () suffix) (.stop (.act (fun _ => .close) (.ret fun _ => ())))

theorem close_once (suffix : Frames Unit (fun _ => Empty) Unit Unit) :
    erase (reset (take suffix)) () = .act .close (erase suffix ()) := by
  change (read (reset (take suffix))).run () = _
  rw [delimiter]
  rfl

#koto_audit exact_lower
#koto_audit capture
#koto_audit abandon
#koto_audit contexts
#koto_audit check_iff
#koto_audit soundness
#koto_audit same_returns
#koto_audit different_exits
#koto_audit close_once

end Koto.Examples.Prompt

/-! A runner can request another world only when resuming. The exit test
    checks the saved open frames directly, before erasing the formal answer.
    A rejection leaves the claim with its owner. -/
namespace Koto.Examples.IndexedExit

open OpenHandler.Pending (Use observe)
variable {Op : Type} {R : Op → Type} {E A D W : Type}

structure Request (Op : Type) (R : Op → Type) (E A D W : Type) where
  frames : OpenHandler.Frames Op R (E × A) Sequence.Value
  env : E
  permit : D → Bool
  world : W
  credit : Nat

inductive Exit (W D : Type) where
  | resume (world : W) (credit : Nat) (graph : Branch.Program)
  | discard
  | abort (disposition : D)

def decideExit (le : W → W → Bool) (p : Request Op R E A D W) (w : W) : Use A D → Option (Exit W D)
  | .resume a => do
    guard (p.credit > 0 && le p.world w)
    let graph ← OpenHandler.extract p.frames (p.env,a)
    return .resume w (p.credit-1) graph
  | .discard => if OpenHandler.quiet p.frames then some .discard else none
  | .abort d => if p.permit d then some (.abort d) else none

variable {p : Request Op R E A D W} {le : W → W → Bool} {slots : Installed.Slots}
  {initial : Sequence.State} {out : Sequence.Result}

/-- World, index and saved session work are independent obligations.
    A resume that passes the two dynamic tests installs exactly the tree
    observed at this answer, with the original return contract. -/
theorem resume_iff (ok : ∀ a, Installed.Admissible p.frames (p.env,a) initial out)
    (schema : Installed.fits slots initial.owned) (w : W) (a : A) (n : Nat) (b : Branch.Program) :
    decideExit le p w (.resume a) = some (.resume w n b) ↔
      le p.world w = true ∧ p.credit = n+1 ∧
      observe p.frames p.env (fun d => p.permit d) id (.resume a)
        (some (EffectHandler.liftEndpoint b)) ∧
      Installed.Ready slots (Installed.layout b 0) 0 (Installed.start b initial) out := by
  obtain ⟨image,_,saved,ready⟩ := Installed.install
    (k := .done) (p := p.frames) (env := (p.env,a)) (ok a) schema
  change OpenHandler.extract p.frames (p.env,a) = some image at saved
  have eq : OpenHandler.erase p.frames (p.env,a) = EffectHandler.liftEndpoint image :=
    (EffectHandler.endpoint_exact ..).mp ((OpenHandler.extract_iff ..).mp saved).2
  simp only [decideExit, saved, observe, eq, id_eq, Option.some.injEq]
  by_cases allow : p.credit > 0 ∧ le p.world w
  · simp [guard,allow.1,allow.2]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨by omega,rfl,ready⟩
    · rintro ⟨index,same,_⟩
      have matchGraph := congrArg EffectHandler.endpoint same
      rw [EffectHandler.endpoint_lift,EffectHandler.endpoint_lift] at matchGraph
      exact ⟨by omega,(Option.some.inj matchGraph).symm⟩
  · simp [guard,allow,failure]
    intro edge index
    exact (allow ⟨by omega,edge⟩).elim

theorem discard_iff (w : W) :
    decideExit le p w .discard = some .discard ↔
    observe p.frames p.env (fun d => p.permit d) id .discard none := by
  simp [decideExit,observe]

theorem abort_iff (w : W) (d : D) :
    decideExit le p w (.abort d) = some (.abort d) ↔
    observe p.frames p.env (fun d => p.permit d) id (.abort d) none := by
  simp [decideExit,observe]

/-- The owner keeps one pending claim and its incarnation. A failed
    operation has no successor, leaving the input cell unchanged. -/
structure Cell (P : Type _) where
  generation : Nat
  pending : Option P

def store (s : Cell P) (p : P) : Option (Cell P) :=
  match s.pending with
  | none => some ⟨s.generation, some p⟩
  | some _ => none

def use (le : W → W → Bool) (s : Cell (Request Op R E A D W))
    (key : Nat) (w : W) (u : Use A D) : Option (Exit W D × Cell (Request Op R E A D W)) :=
  if key = s.generation then
    s.pending.bind fun pending =>
      (decideExit le pending w u).map fun result => (result,⟨key+1,none⟩)
  else none

theorem consumed {s t : Cell (Request Op R E A D W)}
    (done : use le s key w u = some (result,t)) :
    key = s.generation ∧ t = ⟨key+1,none⟩ ∧
    ∃ pending, s.pending = some pending ∧ decideExit le pending w u = some result := by
  unfold use at done
  split at done
  next same =>
    obtain ⟨pending,seen,found⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    exact ⟨same,rfl,_,seen,ok⟩
  next => contradiction

inductive Reach : Cell (Request Op R E A D W) → Cell (Request Op R E A D W) → Prop where
  | same : Reach s s
  | store : Reach s t → IndexedExit.store t fresh = some v → Reach s v
  | used : Reach s t → use extendsTo t key w u = some (result,v) → Reach s v

theorem monotone {s t : Cell (Request Op R E A D W)} (steps : Reach s t) :
    s.generation ≤ t.generation := by
  induction steps with
  | same => exact Nat.le_refl _
  | store _ put ih =>
    unfold store at put
    split at put
    · cases Option.some.inj put
      exact ih
    · contradiction
  | used _ done ih =>
    obtain ⟨rfl,rfl,_⟩ := consumed done
    exact Nat.le_succ_of_le ih

theorem no_reuse {s t v : Cell (Request Op R E A D W)}
    (done : use le s key w u = some (result,t)) (steps : Reach t v)
    (next : W) (attempt : Use A D) : use le v key next attempt = none := by
  obtain ⟨_,rfl,_⟩ := consumed done
  have bound : key+1 ≤ v.generation := monotone steps
  have old : key ≠ v.generation := by omega
  simp [use,old]

theorem fresh_use (put : store s p = some t) :
    use le t s.generation w u =
      (decideExit le p w u).map (fun result => (result,⟨s.generation+1,none⟩)) := by
  unfold store at put
  split at put
  · cases Option.some.inj put
    simp [use]
  · contradiction

theorem resume_refused (a : A) (w : W)
    (denied : p.credit = 0 ∨ le p.world w = false) :
    decideExit le p w (.resume a) = none := by
  cases denied with
  | inl zero => simp [decideExit,zero,guard,failure]
  | inr edge => simp [decideExit,edge,guard,failure]

#koto_audit resume_iff
#koto_audit discard_iff
#koto_audit abort_iff
#koto_audit fresh_use
#koto_audit no_reuse
#koto_audit resume_refused

open StagedExecution (Contract Live Run)
open Prompt (Cont interpret reset)
open Sequence (Value Result)

variable {c : Contract} {s t : Cell (Request Op R E A D W)}

/-- The owner may reuse the cell independently of any number of worker
    changes. The residual protocol and all live loans still belong to the
    one execution started by the original reply. -/
theorem serve {le : W → W → Bool} {slots : Installed.Slots}
    {body : StagedExecution.Body Op R X}
    (pending : s.pending = some p)
    (q : Cont Op R Value (E × A) Value) (saved : p.frames = reset q)
    (well : c.input.WF) (layout : Installed.fits slots c.input.owned)
    (ok : ∀ a, (interpret q).accepts (p.env,a) ∧
      Installed.Closed ((interpret q).run (p.env,a)) ∧
      ((interpret q).run (p.env,a)).pre (fun x last => (⟨x.type,last⟩ : Result) = c.output) c.input)
    (reply : use le s key w (.resume a) = some (.resume w n b,t))
    (steps : Run body slots loans
       (.running (Installed.layout b 0) 0 ⟨c.input.owned,{}⟩) events (.running code pc h)) :
    le p.world w = true ∧ p.credit = n+1 ∧
    (∀ later, Reach t later → ∀ next attempt, use le later key next attempt = none) ∧
    (interpret q).run (p.env,a) = EffectHandler.liftEndpoint b ∧
    Installed.Progress loans slots (EndpointTarget.table code) pc h c.output ∧
    ∃ u, BranchExecution.Run loans (Installed.start b c.input) events u ∧
      Live slots loans c code pc h u ∧
      Installed.replay loans ⟨c.input.owned,{}⟩ events = some h := by
  have typed : ∀ x, Installed.Admissible p.frames (p.env,x) c.input c.output := by
    rw [← Prompt.delimiter] at ok
    rw [saved]
    exact fun x => ⟨well,ok x⟩
  obtain ⟨_,_,pending',which,chosen⟩ := consumed reply
  cases Option.some.inj (which.symm.trans pending)
  obtain ⟨edge,credit,visible,ready⟩ := (resume_iff typed layout w a n b).mp chosen
  have start : Live slots loans c (Installed.layout b 0) 0 ⟨c.input.owned,{}⟩
      (Installed.start b c.input) :=
    ⟨ready,rfl,by simp [BranchExecution.Owned,Installed.start],Installed.Partition.start _,
      Lifetime.initial_safe _,Lifetime.initial_wellFormed⟩
  obtain ⟨_,_,_,u,eq,trace,live⟩ := StagedExecution.running_trace start steps
  cases eq
  obtain ⟨host,_⟩ := Installed.project ready trace
  refine ⟨edge,credit,fun _ later => no_reuse reply later,?_,?_,u,trace,live,
    host.trans (congrArg some live.2.1)⟩
  · rw [← Prompt.delimiter,← saved]
    simp only [observe, id_eq, Option.some.injEq] at visible
    exact visible.symm
  · have part := live.2.2.2.1
    rw [← live.2.1] at part ⊢
    exact Installed.progress live.1 part

#koto_audit serve

end Koto.Examples.IndexedExit

/-! An open program asks a local question just before closing a session.
    The deep handler resumes once. An ambient request escapes the handler
    and parks the remaining work. The caller keeps a separate descriptor.
    A worker takes over the final release while the buffer is on loan. -/
namespace Koto.Examples.Worker
open Kernel
open StagedExecution.Example
open Sequence (Value)

def codec : Codec Value := ⟨id,fun _ _ eq => eq,fun v => v == .bool true⟩
def yes : SortOf Value := fun _ => True
def remaining : Row := fun o s => o = .ask ∧ s = spec.input
def inside : Row := fun o s => (o = .ask ∨ o = .user 0) ∧ s = spec.input
def closed : Sequence.State := ⟨[buf],none⟩
def contract : Interface Value where
  input := fun _ => yes
  answer := fun _ => yes
  fn := fun _ => ⟨yes,spec.input,inside,yes,spec.input⟩
  region := fun _ => ⟨⟨inside,yes,closed⟩,⟨remaining,yes,closed⟩⟩
  eval := fun _ => yes
  reply := fun _ => yes

def answer : Clause Value := .resume (.lit .unit) (.ret (.var 0))

def program : Program Value where
  code := fun _ => .bind (.perform (.user 0) (.var 0)) (.perform .ask (.var 0))
  handler := fun _ => generic .deep (.ret (.var 0)) fun
    | .user 0 => some answer
    | _ => none
  pureValue := fun _ => .unit
  reply := fun a b => match a with
    | .recv .bool => .bool b
    | _ => .unit

theorem definition : Checked contract program where
  code := fun _ => .bind (.perform (.var rfl) ⟨.inr rfl,rfl⟩)
    (.perform (.var rfl) ⟨.inl rfl,rfl⟩)
  handler := fun _ => {
    returns := .ret (.var rfl)
    forward := by
      rintro o s ⟨rfl | rfl,rfl⟩ miss
      · exact ⟨rfl,rfl⟩
      · contradiction
    cuts := by
      rintro o s m c ⟨rfl | rfl,rfl⟩ hit
      · contradiction
      · cases hit
        exact ⟨by simp,.resume (.lit trivial) (.ret (.var rfl))⟩ }
  pureValue := fun _ _ _ _ => trivial
  reply := fun _ _ => trivial

def gate : Gate Value Nat := ⟨fun w u => decide (w ≤ u),fun _ _ _ v => v == .unit⟩
def clock : Clock Nat := ⟨3,8,1⟩
def after : Clock Nat := ⟨4,9,0⟩
def readout : RunnerBoundary.Term → Value := fun _ => .unit
def tailCode : Branch.Program := .seq (.release buf) (.pure .unit)
def body : Term Value := .bind
  (.handle 0 (.bind (.call (fun _ => 0) (.map id (.var 0))) (.action .close)))
  (expand codec tailCode)

private theorem accepts (input : SortOf Value) : Typed contract [input] remaining spec.input body
    (codec.port remaining spec.output).result spec.output.state := by
  refine .bind (.handle (.bind (.call (.map (.var rfl) (B := yes) (fun _ _ => trivial))
    (fun _ _ => ⟨trivial,rfl,.refl _,rfl,rfl⟩)) (.action .close)) (.refl _)) ?_
  exact expand_iff.mpr (.seq (.release (by simp)) .pure)

theorem open_body : Typed contract [Argument spec readout] remaining spec.input body
    (codec.port remaining spec.output).result spec.output.state := accepts _

theorem evaluated : StagedExecution.Evaluates arg (.handle buf) :=
  .step (.fst (.right .handle (.pure (.beta .unit)))) (.step (.first .handle (.pure .unit))
    (.value .handle))

def start := enter body readout (.handle buf) clock
def waiting : List (Label Value Nat) := [
  .io (.host (.admit request)),.silent,.silent,.silent,.save,
  .io (.host (.cancel request)),.io (.host (.cqe request true))]

def untilMove : List (Label Value Nat) := waiting ++ [
  .resume 8 4 .unit,.silent,.io (.poll .close ⟨⟨1,.errMore⟩,false⟩),
  .io (.poll .close ⟨⟨0,.ok⟩,false⟩),.silent,.silent,.silent]

theorem at_cut :
    execute program gate borrows start untilMove =
      some ⟨.active (expand codec tailCode),after,stopped⟩ := by rfl

theorem reject :
    execute program gate borrows start (waiting ++ [.resume 7 4 .unit]) = none ∧
    execute program gate borrows start (waiting ++ [.resume 8 2 .unit]) = none ∧
    execute program gate borrows start (waiting ++ [.resume 8 4 (.bool false)]) = none ∧
    execute program gate borrows start (untilMove ++ [.io release]) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem empty_answer :
    ¬ Arm contract (fun _ => False) spec.input
        (contract.region 0).outside (contract.region 0).outside [] spec.input
        (.stop (.action .close)) := by
  intro bad
  cases bad with
  | stop eq _ => contradiction

def shifted : Branch.Code := [.ret .unit,.action (.release buf) 0]
def suffixEvents : List BranchExecution.Event := [
  .poll (.release buf) ⟨⟨0,.wouldBlock⟩,false⟩,.host (.cqe request false),release]

theorem runtime :
    StagedExecution.Run (ask true) kinds borrows (.running replacement 0 stopped)
      suffixEvents (.running shifted 0 finalHost) := by
  refine .cons (.replace (p := tailCode) (fresh := shifted) (dst := 1) rfl rfl) ?_
  refine .cons (.poll (e := .poll (.release buf) ⟨⟨0,.wouldBlock⟩,false⟩)
    (dst := 1) (next := stopped) rfl rfl) ?_
  refine .cons (.poll (e := .host (.cqe request false)) (dst := 1) (next := settled) rfl rfl) ?_
  exact .cons (.poll (e := release) (dst := 0) (next := finalHost) rfl rfl) .nil

theorem resumed :
    ∃ ls, execute program gate borrows start (untilMove ++ ls) =
      some ⟨.active (.ret (.lit .unit)),after,finalHost⟩ ∧
      ls.flatMap Label.events = suffixEvents ∧ Custody spec borrows finalHost ∧
      Installed.dispatch (EndpointTarget.table replacement) 0
        (suffixEvents.flatMap BranchExecution.Event.replies) = some (1,2) := by
  have ok : gate.Valid contract (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  have same : codec.agrees program := by intro b; cases b <;> rfl
  obtain ⟨rest,ls,full,io,owned,live,_⟩ :=
    installed_execution (b := tailCode) (readout := readout) (start := clock) (p := body)
      definition ok same argument evaluated trivial (by simp [Installed.fits,spec,buf,kinds])
      open_body at_cut rfl runtime
  have eq := EndpointReplacement.unique_residual live.1.2.2
    (Branch.Represents.pure (v := .unit) rfl)
  rw [eq] at full
  exact ⟨ls,full,io,owned,rfl⟩

/-- A release can be ready at the worker while the owner still has a
    kernel loan. Change the worker layout between the two attempts. -/
def tagged : Layout Value (Value × Nat) := ⟨fun x => (x,0),Prod.fst,fun _ => rfl⟩

def retry : Layout.Schedule Value Nat Value (Value × Nat) :=
  .issue (.poll (.release buf) ⟨⟨0,.wouldBlock⟩,false⟩)
    (.move tagged (.issue (.poll (.release buf) ⟨⟨0,.ok⟩,false⟩) .done))

def readyCache := (Layout.same Value).launch program ⟨.active (expand codec tailCode),after,stopped⟩

def released := retry.playWith gate (Layout.same Value) (fun _ => program) readyCache

theorem local_release :
    released.map tagged.observe = some (.computing,after) ∧
    Independent.run (Sites.settle borrows) stopped (Role.Sites.receipts [release]) = none ∧
    Independent.run (Sites.settle borrows) stopped (Role.Sites.receipts suffixEvents) =
      some finalHost ∧
    (released.bind (Live.ticks 1 |>.playWith gate tagged (fun _ => program))).map tagged.observe =
      some (.returned .unit,after) :=
  ⟨rfl,rfl,rfl,rfl⟩

def retryPlan : LiveRevision.Plan replacement suffixEvents :=
  .input _ (.input _ (.input _ .stop))

/-- The initial cache comes from a suspended caller that resumed and
    closed the session. The numeric endpoint can finish before the cache
    processes the bind. Installation does not recreate the loan. -/
theorem paired_release :
    ∃ y, released = some y ∧
      Live.Paired contract program (fun _ => True) kinds borrows spec.input.owned
        codec remaining spec.output after tagged y finalHost ⟨replacement,1⟩ := by
  have ok : gate.Valid contract (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  have agree : codec.agrees program := by intro b; cases b <;> rfl
  have phys := Physical.start (s := spec.input) (loans := borrows) (slots := kinds)
    (by simp [Sequence.State.WF,spec]) (by simp [Installed.fits,spec,buf,kinds])
  have arg : Argument spec readout (readout (.handle buf)) :=
    ⟨_,(input argument evaluated).2,(input argument evaluated).1,rfl⟩
  have startPair := Live.install tailCode
    (Live.launch (L := Layout.same Value) (t := clock) (Z := codec.port remaining spec.output)
      definition.guarded ok trivial phys open_body (assign_single arg) at_cut)
  obtain ⟨y,played⟩ := Option.isSome_iff_exists.mp (show released.isSome from rfl)
  obtain ⟨dst,ran,next,_⟩ := Live.handoff definition.guarded ok agree startPair
    (s := retry) (tables := fun _ => program) (fun _ _ => .refl _ _) retryPlan rfl
    played local_release.2.2.1
  have same : some (LiveRevision.Cursor.mk replacement 1) = some dst := ran
  cases Option.some.inj same
  exact ⟨y,played,next⟩

private def moveRows (move : Bool) : LiveRevision.Rows :=
  [if move then some 1 else none,none]

private theorem validMove (move : Bool) :
    LiveRevision.Valid replacement shifted (moveRows move) := by
  refine ⟨rfl,?_⟩
  intro i j found
  match i with
  | 0 =>
    cases move with
    | false => contradiction
    | true =>
      cases Option.some.inj (show some 1 = some j from found)
      exact ⟨tailCode,tailCode,Branch.matchCode_sound rfl,Branch.matchCode_sound rfl,rfl⟩
  | 1 => contradiction
  | _ + 2 => contradiction

private def changePlan (move : Bool) : LiveRevision.Plan replacement suffixEvents :=
  .input _ (.change (moveRows move) (validMove move)
    (.input _ (.input _ .stop)) (.input _ (.input _ .stop)))

/-- The release is still blocked at the change. A hit moves the same
    offer to row one and a miss keeps it at row zero. The two drivers
    therefore return at different rows with the same public value. -/
private def runChange (src dst : String) (move : Bool) : Bool := Id.run do
  let some file := Artifact.emit src replacement | return false
  let some script := Artifact.lower (fun _ => dst) (changePlan move) | return false
  let some result := Artifact.run file script kinds 0 | return false
  let some (tag,_) := result.driver result.pc .offer | return false
  return result.pc == (if move then 0 else 1) && tag == EndpointTarget.valueTag .unit

#guard ["go","hpp","cs","ts","wasm"].all fun src =>
  ["go","hpp","cs","ts","wasm"].all fun dst =>
    runChange src dst true && runChange src dst false

#koto_audit validMove
#koto_audit definition
#koto_audit open_body
#koto_audit at_cut
#koto_audit local_release
#koto_audit paired_release
#koto_audit reject
#koto_audit empty_answer
#koto_audit resumed

/-- Two retained views straddle a buffer. The first slot may be filled
    before the second exists. The original handle survives the projection. -/
def observed : RunnerBoundary.Term :=
  .snd (.pair (.pure .unit) (.pair .observe (.pair (.handle buf) .observe)))

def observedSpec : StagedExecution.Contract :=
  { spec with argument := .pair .frontier (.pair (.handle .buffer) .frontier) }

theorem supplied : StagedExecution.Supplies observedSpec observed := by
  refine ⟨RunnerBoundary.judgment_iff.mpr ⟨?_,?_,.refl _⟩,rfl⟩
  · exact argument.1.1
  · exact .snd (.pair (.pure .unit) (.pair .observe (.pair .handle .observe))) trivial

theorem shortage :
    let first : Argument.Pending := ⟨observed,1⟩
    Argument.run 1 ⟨observed,0⟩ 1 = some first ∧ Argument.tick 1 first = .blocked ∧
    Argument.run 2 first 2 = Argument.run 2 ⟨observed,0⟩ 3 ∧
    Argument.execute program gate borrows body readout clock 1 observed 3 untilMove = none ∧
    Argument.execute program gate borrows body readout clock 2 observed 3
      (untilMove ++ [.io release]) = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem observed_move :
    ∃ ls, Argument.execute program gate borrows body readout clock 2 observed 3
      (untilMove ++ ls) = some (2,⟨.active (.ret (.lit .unit)),after,finalHost⟩) ∧
      ls.flatMap Label.events = suffixEvents ∧ Custody observedSpec borrows finalHost := by
  have ok : gate.Valid contract (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  have same : codec.agrees program := by intro b; cases b <;> rfl
  have pre : Argument.execute program gate borrows body readout clock 2 observed 3 untilMove =
      some (2,⟨.active (expand codec tailCode),after,stopped⟩) := by rfl
  obtain ⟨rest,ls,full,_,io,owned,live,_⟩ :=
    Argument.installed (b := tailCode) (d := remaining) (readout := readout)
      definition ok same supplied trivial (by simp [Installed.fits,observedSpec,spec,buf,kinds])
      (accepts _) pre rfl runtime
  have eq := EndpointReplacement.unique_residual live.1.2.2
    (Branch.Represents.pure (v := .unit) rfl)
  rw [eq] at full
  exact ⟨ls,full,io,owned⟩

#koto_audit supplied
#koto_audit shortage
#koto_audit observed_move

/-! A saved continuation can use a callback chosen by the answer. The
    host may settle a loan while the selected function is still running. -/
namespace Late

def callback : RecursiveFunctions.Ty := .all (.arr (.var 0) (.var 0))

def select : Value → RecursiveFunctions.Term
  | .bool true => .tabs (.lam (.var 0))
  | _ => .tabs RecursiveFunctions.loop

theorem selection (x : Value) :
    RecursiveFunctions.Value (select x) ∧ RecursiveFunctions.Typed [] (select x) callback := by
  unfold select
  split
  · exact ⟨.tabs .lam,RecursiveFunctions.polymorphic_identity⟩
  · exact ⟨.tabs .recFun,.tabs .recFun (RecursiveFunctions.loop_type _ _)⟩

def invoke : RecursiveFunctions.Term := .app (.inst (.var 0)) (.var 1)
def operands : Arguments Value :=
  .cons (.var 0) select (.cons (.lit .unit) (fun _ => .unit) .nil)
def application : Term Value := .runPure invoke operands

def query : Term Value :=
  .bind (.perform .ask (.lit .unit)) (.bind application (.action (.release buf)))

def output : Port Value := ⟨fun o s => o = .ask ∧ s = closed,yes,⟨[],none⟩⟩

theorem typed : Typed contract [] output.effects closed query output.result output.finish := by
  have body : RecursiveFunctions.Typed [callback,.unit] (.app (.inst (.var 0)) (.var 1)) .unit :=
    .app (.inst (b := .arr (.var 0) (.var 0)) (.var rfl) .unit) (.var rfl)
  exact .bind (.perform (.lit trivial) ⟨rfl,rfl⟩)
    (.bind (.runPure body (.cons (.var rfl) (fun x _ => selection x)
      (.cons (.lit (A := yes) trivial) (fun _ _ => ⟨.unit,.unit⟩) .nil)))
      (.action (.release (by simp [buf]))))

def admit : Gate Value Nat :=
  ⟨gate.extendsTo,fun _ _ _ v => match v with | .bool _ => true | _ => false⟩

def initial : Node Value Nat := ⟨.active query,clock,⟨[buf],{}⟩⟩

/-- All accepted schedules retain the contract, including arbitrary
    interleavings of completions with the callback. -/
theorem safe (run : execute program admit borrows initial ls = some u) :
    Safe contract (fun _ => True) kinds borrows [buf] output u := by
  have valid : admit.Valid contract (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ _ => trivial⟩
  have start : Safe contract (fun _ => True) kinds borrows [buf] output initial :=
    ⟨trivial,closed,Physical.start (s := closed) (slots := kinds) (loans := borrows)
      (by simp [Sequence.State.WF,closed]) (by simp [Installed.fits,closed,buf,kinds]),typed⟩
  exact ((execute_iff definition valid start).mp run).preserves definition valid start

def choose (b : Bool) : List (Label Value Nat) :=
  [.io (.host (.admit request)),.save,.io (.host (.cancel request)),
    .resume 8 4 (.bool b),.silent,.silent]

def completion : Label Value Nat := .io (.host (.cqe request false))

/-- Instantiation took the last tick in choose. The ordinary call,
    value export and bind need three more. The loan is still live. -/
theorem returning :
    let ready := choose true ++ [.silent,.silent,.silent]
    execute program admit borrows initial ready =
        some ⟨.active (.action (.release buf)),after,stopped⟩ ∧
    execute program admit borrows initial (ready ++ [.io release]) = none ∧
    execute program admit borrows initial (ready ++ [completion,.io release]) =
        some ⟨.active (.ret (.lit .unit)),after,finalHost⟩ :=
  ⟨rfl,rfl,rfl⟩

def stillRunning : Term Value :=
  .bind (.eval (.app RecursiveFunctions.loop .unit)) (.action (.release buf))

theorem divergent :
    execute program admit borrows initial (choose false ++ [completion]) =
        some ⟨.active stillRunning,after,settled⟩ ∧
    advance program admit borrows ⟨.active stillRunning,after,settled⟩ .silent =
        some ⟨.active stillRunning,after,settled⟩ ∧
    advance program admit borrows ⟨.active stillRunning,after,settled⟩ (.io release) = none :=
  ⟨rfl,rfl,rfl⟩

open RecursiveFunctions.CallbackBudget (check ticks Fits finishes_iff)

/-- A host that can supply only the identity function has a tight
    three-tick budget for the invocation. The full interface has none. -/
theorem restricted (k : Nat) :
    check [callback,.unit] invoke k = some false ∧
    (Fits program admit borrows id after stopped k (application.sub (single (.bool true))) ↔
      3 ≤ k) := by
  have repeats (n : Nat) : ticks n (.app RecursiveFunctions.loop .unit) = none := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (ticks n (.app RecursiveFunctions.loop .unit)).map Nat.succ = none
      rw [ih]; rfl
  constructor
  · cases k with
    | zero => rfl
    | succ k =>
      change some ((ticks k (.app RecursiveFunctions.loop .unit)).map Nat.succ).isSome = _
      rw [repeats]; rfl
  · let z : RecursiveFunctions.Term := .app (.inst (.tabs (.lam (.var 0)))) .unit
    have ty : RecursiveFunctions.Typed [] z .unit :=
      .app (RecursiveFunctions.instantiate_identity .unit) .unit
    have r : (operands.sub (single (.bool true))).close invoke = some z := rfl
    unfold Fits application
    rw [Term.sub,OpenEvaluation.worker_iff id r ty,← finishes_iff ty]
    match k with
    | 0 | 1 | 2 => decide
    | _+3 => exact iff_of_true rfl (by omega)

/-- A computation with the correct type cannot stand in for a value
    under a type abstraction. The inspector would get stuck. -/
theorem pending :
    let z := RecursiveFunctions.Term.app RecursiveFunctions.loop .unit
    RecursiveFunctions.Typed [] z .unit ∧
      RecursiveFunctions.Typed [.unit] (.tabs (.var 0)) (.all .unit) ∧
      ¬ RecursiveFunctions.Typed [] (.tabs z) (.all .unit) ∧
      inspect program (.eval (.tabs z)) = .invalid := by
  refine ⟨.app (RecursiveFunctions.loop_type _ _) .unit,.tabs .var (.var rfl),?_,rfl⟩
  intro bad
  cases bad with
  | tabs v _ => cases v

#koto_audit typed
#koto_audit safe
#koto_audit returning
#koto_audit divergent
#koto_audit restricted
#koto_audit pending

end Late
end Koto.Examples.Worker
