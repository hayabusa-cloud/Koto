import Proof.Audit

/-! Two sequencing equations at the boundary of the runner. Reassociation
    preserves even the exact schedule. Right unit can remove a silent step
    and depends on what the caller can observe during that step. -/
namespace Koto.SourceEntry.Sequencing
open Kernel Kernel.Relational Kernel.Relational.Sequencing Kernel.Internal
variable {V W B : Type} {I : Interface V} {Γ : Context V} {X Y Z : Port V}
  {P : Program V} {g : Gate V W} {loans : Lifetime.Loans} {x y : Node V W}
  {p q r : Body V}

/-- Make room under the inner binder for the first result. The final
    continuation sees the second result and the original environment. -/
def reassoc (p q r : Body V) :=
  Body.bind p (.bind q (r.sub (under (weakenBy 1))))

theorem assoc_typed (a : Derive I Γ s p X)
    (b : Derive I (X.result :: Γ) X.finish q Y)
    (c : Derive I (Y.result :: Γ) Y.finish r Z) :
    Derive I Γ s (.bind (.bind p q) r) (seq (seq X Y) Z) ∧
    Derive I Γ s (reassoc p q r) (seq (seq X Y) Z) := by
  have wk : Assign Γ (X.result :: Γ) (weakenBy 1) :=
    fun _ _ eq => .var (by simpa using eq)
  have merge : seq (seq X Y) Z = seq X (seq Y Z) := by
    have eq : union (union X.effects Y.effects) Z.effects =
        union X.effects (union Y.effects Z.effects) :=
      funext fun _ => funext fun _ => propext or_assoc
    simp only [seq,eq]
  refine ⟨.bind (.bind a b) c,?_⟩
  rw [merge]
  exact .bind a (.bind b (c.sub (wk.under _)))

def unit (A : SortOf V) : Body V := .pure (.var 0) A

theorem unit_typed (d : Derive I Γ s p X) :
    Derive I Γ s (.bind p (unit X.result)) X := by
  have e : seq X ⟨empty,X.result,X.finish⟩ = X := by
    have u : union X.effects empty = X.effects :=
      funext fun _ => funext fun _ => propext (or_iff_left (fun h => h))
    simp [seq,u]
  exact e ▸ (Derive.bind d (Derive.pure (.var (by simp)) :
    Derive I (X.result :: Γ) X.finish (unit X.result) ⟨empty,X.result,X.finish⟩))

def chain (q r : Term V) : Term V := .bind q (r.sub (under (weakenBy 1)))

theorem handoff (q r : Term V) (x : Node V W) (v : V) :
    enter (chain q r) x v = attach r (enter q x v) := by
  have eq : (fun i => (under (weakenBy 1) i).sub (under (single v))) = Atom.var := by
    funext i
    cases i <;> rfl
  simp only [chain,Relational.Sequencing.enter,attach,Term.sub,compose,eq,Term.sub_id]

private theorem unready (q : Term V) (x : Node V W) (c : Label V W) :
    cut P (attach q x) c = none := by
  cases c <;> try rfl
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => rfl
  | active p => cases eq : inspect P p <;> simp [cut,ready,attach,inspect,eq]

theorem assoc (P : Program V) (g : Gate V W) (loans : Lifetime.Loans) (view : V → B)
    (q r : Term V) (x : Node V W) (cs : List (Label V W)) :
    (execute P g loans (attach r (attach q x)) cs).map (read P view) =
      (execute P g loans (attach (chain q r) x) cs).map (read P view) := by
  induction cs generalizing x with
  | nil =>
    obtain ⟨f,t,h⟩ := x
    cases f with
    | parked => rfl
    | active p => cases eq : inspect P p <;> simp [execute,Relational.read,attach,inspect,eq]
  | cons a cs ih =>
    rw [execute,execute,transport,unready,transport,transport]
    cases cut P x a with
    | some v => simp only [handoff,Option.map_some]
    | none =>
      cases h : advance P g loans x a with
      | none => rfl
      | some z => exact ih z

def ret : Term V := .ret (.var 0)

abbrev SeenBy (B W : Type) := Observation B × Clock W × Installed.Host

/-- A caller may check the clock and the host at any cut. A test
    accepting an intermediate computing state must still accept the
    return that can immediately follow it. -/
def Admits (view : V → B) (test : SeenBy B W → Prop) : Prop :=
  ∀ v t h, test (.computing,t,h) → test (.returned (view v),t,h)

private theorem decided (view : V → B) (ok : ready P x = some v) :
    read P view x = (.returned (view v),x.time,x.host) := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => contradiction
  | active p =>
    cases eq : inspect P p <;> simp [ready,eq] at ok
    subst v
    simp [Relational.read,eq]

private theorem unchanged (view : V → B) (wait : ready P x = none) :
    read P view (attach ret x) = read P view x := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => rfl
  | active p => cases eq : inspect P p <;>
      simp [ready,Relational.read,attach,inspect,eq] at wait ⊢

private theorem pending (view : V → B) (ok : ready P x = some v) :
    read P view (attach ret x) = (.computing,x.time,x.host) := by
  obtain ⟨f,t,h⟩ := x
  cases f with
  | parked => contradiction
  | active p =>
    cases eq : inspect P p <;> simp [ready,eq] at ok
    simp [Relational.read,attach,inspect,eq]

/-- After the last handoff only events at the owner can succeed.
    These act identically before and after inserting a literal. -/
private theorem returned (view : V → B) (cs : List (Label V W))
    (ok : ready P x = some v) :
    (execute P g loans (Relational.Sequencing.enter ret x v) cs).map (read P view) =
      (execute P g loans x cs).map (read P view) := by
  induction cs generalizing x with
  | nil => rw [execute,execute,Option.map_some,Option.map_some,decided view ok]; rfl
  | cons c cs ih =>
    obtain ⟨f,t,h⟩ := x
    cases f with
    | parked => contradiction
    | active p =>
      cases eq : inspect P p <;> simp [ready,eq] at ok
      subst v
      cases c with
      | io e =>
        cases e with
        | host event =>
          rw [execute,execute]
          simp only [Relational.Sequencing.enter,advance]
          cases Installed.observe loans h (.host event) with
          | none => rfl
          | some j => exact ih (x := ⟨.active p,t,j⟩) (by simp [ready,eq])
        | poll => simp [execute,advance,eq,Relational.Sequencing.enter,ret,Term.sub,Atom.sub,
            single,inspect,Atom.read]
      | silent | save | resume =>
        simp [execute,advance,eq,Relational.Sequencing.enter,ret,Term.sub,Atom.sub,
          single,inspect,Atom.read]

private theorem remove (view : V → B) (test : SeenBy B W → Prop) (ok : Admits view test)
    (run : execute P g loans (attach ret x) cs = some y) (seen : test (read P view y)) :
    May P g loans (fun z => test (read P view z)) x (visible cs) := by
  induction cs generalizing x with
  | nil =>
    have h := Option.some.inj run
    rw [← h] at seen
    refine ⟨[],x,rfl,rfl,?_⟩
    cases eq : ready P x with
    | none => rwa [unchanged view eq] at seen
    | some v =>
      rw [pending view eq] at seen
      rw [decided view eq]
      exact ok _ _ _ seen
  | cons c cs ih =>
    rw [execute,transport] at run
    cases step : cut P x c with
    | some v =>
      rw [step] at run
      have eq : c = .silent ∧ ready P x = some v := by
        cases c <;> simp [cut] at step ⊢
        exact step
      obtain ⟨rfl,done⟩ := eq
      have eq := returned (g := g) (loans := loans) view cs done
      change execute P g loans (Relational.Sequencing.enter ret x v) cs = some y at run
      rw [run,Option.map_some] at eq
      obtain ⟨z,ran,same⟩ := Option.map_eq_some_iff.mp eq.symm
      exact ⟨cs,z,ran,rfl,by simpa only [same] using seen⟩
    | none =>
      rw [step] at run
      cases next : advance P g loans x c with
      | none => rw [next] at run; contradiction
      | some z =>
        rw [next] at run
        obtain ⟨ds,w,ran,same,holds⟩ := ih run
        exact ⟨c::ds,w,by rw [execute,next]; exact ran,by cases c <;> simp [visible,same],holds⟩

def Test (P : Program V) (view : V → B) (test : SeenBy B W → Prop) (x : Node V W) :=
  test (read P view x)

theorem right_unit (view : V → B) (test : SeenBy B W → Prop) (ok : Admits view test)
    (x : Node V W) (word : List (Label V W)) :
    May P g loans (Test P view test) (attach ret x) word ↔
    May P g loans (Test P view test) x word := by
  constructor
  · rintro ⟨cs,z,run,rfl,seen⟩
    exact remove view test ok run seen
  · rintro ⟨cs,z,run,rfl,seen⟩
    have kept := keep_run ret run
    unfold Test at seen
    cases eq : ready P z with
    | none =>
      exact ⟨cs,_,kept,rfl,by unfold Test; rwa [unchanged view eq]⟩
    | some v =>
      have vis : visible (cs ++ [.silent]) = visible cs := by
        clear run kept
        induction cs with
        | nil => rfl
        | cons c cs ih => cases c <;> simp [visible,ih]
      refine ⟨cs ++ [.silent],Relational.Sequencing.enter ret z v,?_,vis,?_⟩
      · rw [append_run,kept]
        change execute P g loans (attach ret z) [.silent] = _
        rw [execute,hand ret eq]; rfl
      · rw [decided view eq] at seen
        exact seen

private theorem pure_empty (P : Program V) (t : Clock W) (h : Installed.Host)
    (word : visible cs = []) (v : V)
    (run : execute P g loans ⟨.active (.ret (.lit v)),t,h⟩ cs = some y) :
    y = ⟨.active (.ret (.lit v)),t,h⟩ := by
  cases cs with
  | nil => exact (Option.some.inj run).symm
  | cons c cs =>
    cases c with
    | silent => contradiction
    | _ => contradiction

def atHost (p : Body V) (t : Clock W) (h : Installed.Host) : Node V W :=
  ⟨.active p.lower,t,h⟩

/-- For reassociation the caller may also count every silent step.
    A rejected label gives none on both sides. -/
theorem assoc_source (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (view : V → B) (p q r : Body V) (t : Clock W) (h : Installed.Host)
    (cs : List (Label V W)) :
    (execute P g loans (atHost (.bind (.bind p q) r) t h) cs).map (read P view) =
    (execute P g loans (atHost (reassoc p q r) t h) cs).map (read P view) := by
  have eq : atHost (reassoc p q r) t h =
      attach (chain q.lower r.lower) (atHost p t h) := by
    simp only [atHost,reassoc,Body.lower,Body.sub_lower,attach,chain]
  rw [eq]
  exact assoc P g loans view q.lower r.lower (atHost p t h) cs

/-- It already suffices to test necessity on a typed pure literal. -/
theorem unit_iff (I : Interface V) (s : Sequence.State)
    (P : Program V) (g : Gate V W) (loans : Lifetime.Loans)
    (view : V → B) (test : SeenBy B W → Prop) :
    (∀ (p : Body V) X, Derive I [] s p X → ∀ t h word,
      May P g loans (Test P view test) (atHost (.bind p (unit X.result)) t h) word ↔
      May P g loans (Test P view test) (atHost p t h) word) ↔ Admits view test := by
  constructor
  · intro all v t h accepts
    let p : Body V := .pure (.lit v) (fun _ => True)
    have typed : Derive I [] s p ⟨empty,fun _ => True,s⟩ := .pure (.lit trivial)
    obtain ⟨cs,z,run,vis,seen⟩ := (all p _ typed t h []).mp ⟨[],_,rfl,rfl,accepts⟩
    cases pure_empty P t h vis v run
    exact seen
  · exact fun ok p _ _ t h word => right_unit view test ok (atHost p t h) word

theorem computing_rejected (v : V) (t : Clock W) (h : Installed.Host) :
    ¬ Admits (W := W) (id : V → V) (fun z => z.1 = .computing) :=
  fun ok => by cases ok v t h rfl

/-- An actual contraction, including left unit, pure map and pure then,
    takes one silent step under any bind or handler context. -/
theorem in_context {D : Definitions V} (step : Contract I D p q) (ks : List (Wrapper V))
    (t : Clock W) (h : Installed.Host) (g : Gate V W) (loans : Lifetime.Loans) :
    advance D.lower g loans (atHost (surround ks p) t h) .silent =
      some (atHost (surround ks q) t h) := by
  have lifted : Contract I D (surround ks p) (surround ks q) := by
    induction ks with
    | nil => exact step
    | cons w ks ih =>
      cases w with
      | bind => exact .bind ih
      | handle => exact .handle ih
  simp only [atHost,advance,lifted.lower.inspect]
  rfl

theorem erase_contraction {D : Definitions V} (step : Contract I D p q)
    (ks : List (Wrapper V)) (t : Clock W) (h : Installed.Host)
    (A : Node V W → Prop) (admit : Recovers D.lower g loans A) (word : List (Label V W)) :
    May D.lower g loans A (atHost (surround ks p) t h) word ↔
    May D.lower g loans A (atHost (surround ks q) t h) word :=
  weak_step admit (in_context step ks t h g loans) word

theorem boundary (view : V → B) (obs : Observation B) (stable : obs ≠ .computing)
    (t : Clock W) (h : Installed.Host) :
    Admits view (fun z => z = (obs,t,h)) :=
  fun _ _ _ eq => False.elim (stable (congrArg Prod.fst eq.symm))

theorem custody (view : V → B) (test : Clock W → Installed.Host → Prop) :
    Admits view (fun z => test z.2.1 z.2.2) :=
  fun _ _ _ => id

#koto_audit assoc_typed
#koto_audit unit_typed
#koto_audit handoff
#koto_audit assoc
#koto_audit assoc_source
#koto_audit right_unit
#koto_audit unit_iff
#koto_audit computing_rejected
#koto_audit in_context
#koto_audit erase_contraction
#koto_audit boundary
#koto_audit custody

end Koto.SourceEntry.Sequencing
