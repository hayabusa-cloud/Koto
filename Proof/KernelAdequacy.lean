import Proof.KernelRelation

/-! Adequacy for the executable language. A related gate may inspect
    the new value representation, but must make the same decision.
    The scheduler supplies related answers and identical physical events. -/
namespace Koto.Kernel.Relational
variable {V U W : Type}

structure Gates (R : V → U → Prop) (g : Gate V W) (f : Gate U W) : Prop where
  world : g.extendsTo = f.extendsTo
  answer : ∀ w o a b x y, R a b → R x y → g.permits w o a x = f.permits w o b y

inductive Labels (R : V → U → Prop) : Label V W → Label U W → Prop where
  | silent : Labels R .silent .silent
  | save : Labels R .save .save
  | resume : R x y → Labels R (.resume n w x) (.resume n w y)
  | io : Labels R (.io e) (.io e)

inductive Positions (R : V → U → Prop) : Focus V → Focus U → Prop where
  | active : Terms R p q → Positions R (.active p) (.active q)
  | parked : R a b → Frames R ks js → Positions R (.parked o a ks) (.parked o b js)

inductive Nodes (R : V → U → Prop) : Node V W → Node U W → Prop where
  | atCut : Positions R p q → Nodes R ⟨p,t,h⟩ ⟨q,t,h⟩

variable {R : V → U → Prop} {P : Program V} {Q : Program U}
  {g : Gate V W} {f : Gate U W} {loans : Lifetime.Loans}

theorem Nodes.observe {x : Node V W} {y : Node U W}
    (prog : Programs R P Q) (rel : Nodes R x y) :
    x.time = y.time ∧ x.host = y.host ∧
    match x.focus, y.focus with
    | .active p, .active q => Decisions R (inspect P p) (inspect Q q)
    | .parked o a ks, .parked u b js => o = u ∧ R a b ∧ Frames R ks js
    | _,_ => False := by
  cases rel with
  | atCut pos =>
    refine ⟨rfl,rfl,?_⟩
    cases pos with
    | active terms => exact inspection prog terms
    | parked arg frames => exact ⟨rfl,arg,frames⟩

private theorem poll (env : Programs R P Q) (terms : Terms R p q)
    (a : Sequence.Action) (r : Branch.Reply) (t : Clock W) (h : Installed.Host) :
    Match (Nodes R) (advance P g loans ⟨.active p,t,h⟩ (.io (.poll a r)))
      (advance Q f loans ⟨.active q,t,h⟩ (.io (.poll a r))) := by
  have law := inspection env terms
  simp only [advance]
  generalize inspect P p = s, inspect Q q = u at *
  cases law with
  | action frames =>
    rename_i b
    by_cases eq : a = b
    · subst b
      cases obs : Installed.observe loans h (.poll a r) with
      | none => simp [guard]; exact .none
      | some k =>
        by_cases ok : r.observation.control = .ok
        · simp [guard,deliver,ok]
          exact .both (.atCut (.active (frames.plug (.ret (.lit (env.reply _ _))))))
        · simp [guard,deliver,ok]
          exact .both (.atCut (.active terms))
    · simp [guard,eq,Option.bind]
      exact .none
  | _ => exact .none

theorem step (env : Programs R P Q) (gates : Gates R g f)
    (rel : Nodes R x y) (event : Labels R l r) :
    Match (Nodes R) (advance P g loans x l) (advance Q f loans y r) := by
  cases rel with
  | @atCut _ _ t h pos =>
    cases event with
    | @io e =>
      cases e with
      | host e =>
        cases obs : Installed.observe loans h (.host e) with
        | none => simp [advance,obs]; exact .none
        | some => simp [advance,obs]; exact .both (.atCut pos)
      | poll a r =>
        cases pos with
        | active ts => exact poll env ts a r t h
        | parked => exact .none
    | silent | save =>
      cases pos with
      | parked => exact .none
      | @active p q terms =>
        have law := inspection env terms
        simp only [advance]
        generalize inspect P p = s, inspect Q q = u at *
        cases law <;> first | exact .none
                            | exact .both (.atCut (.active (by assumption)))
                            | exact .both (.atCut (.parked (by assumption) (by assumption)))
    | resume arg =>
      cases pos with
      | active => exact .none
      | parked param frames =>
        rcases t with ⟨w,n,_|k⟩
        · exact .none
        simp [advance,guard,gates.world,gates.answer _ _ _ _ _ _ param arg]
        split
        · exact .both (.atCut (.active (frames.plug (.ret (.lit arg)))))
        · exact .none

inductive History (R : V → U → Prop) : List (Label V W) → List (Label U W) → Prop where
  | nil : History R [] []
  | cons : Labels R l r → History R ls rs → History R (l :: ls) (r :: rs)

theorem execute_related (env : Programs R P Q) (gates : Gates R g f)
    (rel : Nodes R x y) (events : History R ls rs) :
    Match (Nodes R) (execute P g loans x ls) (execute Q f loans y rs) := by
  induction events generalizing x y with
  | nil => exact .both rel
  | @cons l r _ _ pair _ ih =>
    have law := step (loans := loans) env gates rel pair
    simp only [execute]
    generalize advance P g loans x l = a, advance Q f loans y r = b at *
    cases law with
    | none => exact .none
    | both next => exact ih next

/-- All observable cases at the runner boundary. A value can be exposed
    through any observation that respects the private relation. -/
inductive Observation (B : Type) where
  | returned (value : B)
  | computing
  | request (op : Op) (argument : B)
  | suspended (op : Op) (argument : B)
  | offer (a : Sequence.Action)
  | invalid

def read (P : Program V) (view : V → B) (m : Node V W) :
    Observation B × Clock W × Installed.Host :=
  (match m.focus with
  | .parked op v _ => .suspended op (view v)
  | .active p => match inspect P p with
    | .done v => .returned (view v)
    | .next _ => .computing
    | .save op v _ => .request op (view v)
    | .action a _ => .offer a
    | .invalid => .invalid, m.time, m.host)

theorem Nodes.read_eq {x : Node V W} {y : Node U W} (h : Nodes R x y)
    (env : Programs R P Q) (respects : ∀ a b, R a b → left a = right b) :
    read P left x = read Q right y := by
  cases h with
  | atCut focus =>
    cases focus with
    | parked r _ => simp [read,respects _ _ r]
    | @active p q ts =>
      have rel := inspection env ts
      simp only [read]
      generalize inspect P p = s, inspect Q q = u at *
      cases rel with
      | done r | save r _ => simp [respects _ _ r]
      | _ => rfl

/-- Open substitution followed by any surrounding sequence of binds and
    handlers. A handler can answer, forward, abandon or reinstate a stack. -/
theorem fundamental (env : Programs R P Q) (gates : Gates R g f)
    (body : Terms R p q) (args : Env R σ τ) (context : Frames R ks js)
    (events : History R ls rs) (t : Clock W) (h : Installed.Host) (loans : Lifetime.Loans) :
    Match (Nodes R)
      (execute P g loans ⟨.active (plug ks (p.sub σ)),t,h⟩ ls)
      (execute Q f loans ⟨.active (plug js (q.sub τ)),t,h⟩ rs) :=
  execute_related env gates (.atCut (.active (context.plug (body.sub args)))) events

/-- Equality includes refusal and the next offer after any accepted
    prefix. In particular it observes parked work and pending loans. -/
theorem adequacy {left : V → B} {right : U → B}
    (env : Programs R P Q) (gates : Gates R g f)
    (respects : ∀ a b, R a b → left a = right b)
    (body : Terms R p q) (args : Env R σ τ) (context : Frames R ks js)
    (events : History R ls rs) (t : Clock W) (h : Installed.Host) (loans : Lifetime.Loans) :
    (execute P g loans ⟨.active (plug ks (p.sub σ)),t,h⟩ ls).map (read P left) =
    (execute Q f loans ⟨.active (plug js (q.sub τ)),t,h⟩ rs).map (read Q right) := by
  have rel := fundamental env gates body args context events t h loans
  generalize execute P g loans _ ls = a, execute Q f loans _ rs = b at *
  cases rel with
  | none => rfl
  | both link => exact congrArg some (link.read_eq env respects)

/-- A change of representation preserves the typed execution boundary in
    both directions. An accepted prefix chooses neither a scheduler nor a
    closed body. Its residual is a new pair of related starting states. -/
theorem typed_cut {I : Interface V} {J : Interface U}
    (env : Programs R P Q) (gates : Gates R g f)
    (p : Guarded word I P) (q : Guarded other J Q)
    (a : g.Valid I world) (b : f.Valid J world)
    (l : Safe I world slots loans initial Z x) (r : Safe J world slots loans initial Y y)
    (rel : Nodes R x y) (events : History R ls rs) :
    (execute P g loans x ls = none ∧ execute Q f loans y rs = none) ∨
    ∃ u v, Run P g loans x ls u ∧ Run Q f loans y rs v ∧ Nodes R u v ∧
      Safe I world slots loans initial Z u ∧ Safe J world slots loans initial Y v ∧
      Frontier P g loans Z u ∧ Frontier Q f loans Y v := by
  have law := execute_related (loans := loans) env gates rel events
  generalize ex : execute P g loans x ls = m, ey : execute Q f loans y rs = n at *
  cases law with
  | none => exact .inl ⟨rfl,rfl⟩
  | both same =>
    have s := (p.execute_iff a l).mp ex
    have t := (q.execute_iff b r).mp ey
    have sl := s.preserves_guarded p a l
    have sr := t.preserves_guarded q b r
    exact .inr ⟨_,_,s,t,same,sl,sr,sl.frontier,sr.frontier⟩

private theorem same (a : Atom V) : Atoms Eq a a := by
  induction a with
  | var => exact .var
  | lit => exact .lit rfl
  | map _ _ ih => exact .map (by rintro _ _ rfl; rfl) ih
  | pair _ _ _ ih jh => exact .pair (by rintro _ _ _ _ rfl rfl; rfl) ih jh

/-- The diagonal covers all kernel syntax, even a caller-supplied test. -/
theorem diagonal (p : Term V) : Terms Eq p p := by
  induction p with
  | ret => exact .ret (same _)
  | bind _ _ ih jh => exact .bind ih jh
  | branch _ _ _ _ ih jh => exact .branch (by rintro _ _ rfl; rfl) (same _) ih jh
  | perform => exact .perform (same _)
  | handle _ _ ih => exact .handle ih
  | call => exact .call (by rintro _ _ rfl; rfl) (same _)
  | runPure _ args =>
    apply Terms.runPure
    induction args with
    | nil => exact .nil
    | cons _ _ _ ih => exact .cons (same _) (by rintro _ _ rfl; rfl) ih
  | action => exact .action

theorem Programs.diagonal (P : Program V) : Programs Eq P P := by
  refine ⟨fun _ => Relational.diagonal _,fun _ => Relational.diagonal _,?_,fun _ => rfl,
    fun _ _ => rfl⟩
  intro h o
  cases (P.handler h).lookup o with
  | none => exact .none
  | some pair =>
    rcases pair with ⟨m,c⟩
    apply Clauses.some
    induction c with
    | stop => exact .stop (Relational.diagonal _)
    | resume => exact .resume (same _) (Relational.diagonal _)
    | bind _ _ ih => exact .bind (Relational.diagonal _) ih
    | branch _ _ _ _ ih jh => exact .branch (by rintro _ _ rfl; rfl) (same _) ih jh

/-- Allowing every total Boolean test forces equality. A single test
    suffices to expose the difference in a session send. -/
def test (f : V → Bool) (v : V) : Term V :=
  .branch f (.lit v) (.action (.send (.bool true))) (.action (.send (.bool false)))

theorem test_typed (I : Interface V) (f : V → Bool) (x : V)
    (same : I.reply (.send (.bool true)) = I.reply (.send (.bool false))) :
    Typed I [] d ⟨rs,some (.send .bool s)⟩ (test f x)
      (I.reply (.send (.bool false))) ⟨rs,some s⟩ := by
  refine .branch (A := fun _ => True) (.lit trivial) ?_ (.action .send)
  rw [← same]
  exact .action .send

def nextOffer (P : Program V) (p : Term V) : Option Sequence.Action :=
  match inspect P p with
  | .next q => match inspect P q with
    | .action a _ => some a
    | _ => none
  | _ => none

theorem all_tests [DecidableEq V] (P : Program V) (x y : V) :
    (∀ f, nextOffer P (test f x) = nextOffer P (test f y)) ↔ x = y := by
  constructor
  · intro same
    apply Decidable.byContradiction
    intro ne
    have eq := same (fun v => decide (x = v))
    simp [nextOffer,test,inspect,Atom.read,ne] at eq
  · rintro rfl f; rfl

end Koto.Kernel.Relational
