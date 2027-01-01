import Proof.KernelBind

/-! Two ways to miss the computation following a bind. The witnesses
    use the evaluator and its actual owner transitions. -/
namespace Koto.Kernel.Relational.Sequencing

variable (P : Program Bool) (g : Gate Bool W) (loans : Lifetime.Loans)
  (t : Clock W) (h : Installed.Host)

def sameRunner := Comparison.mk P P g g loans id id Eq

def answer (b : Bool) : Term Bool := .ret (.lit b)
def first : Term Bool := .bind (answer true) (answer true)

def pending (t : Clock W) (h : Installed.Host) : Node Bool W :=
  ⟨.active first,t,h⟩

theorem first_typed (I : Interface Bool) (d : Row) (s : Sequence.State) :
    Typed I [] d s first (fun _ => True) s :=
  .bind (A := fun _ => True) (.ret (.lit trivial)) (.ret (.lit trivial))

/-- No visible command, including a host event, can substitute for the
    silent reduction of the inner bind. -/
theorem visible_only (ls : List (Label Bool W)) (skip : .silent ∉ ls)
    (ok : execute P g loans (pending t h) ls = some y) : ready P y = none := by
  induction ls generalizing h with
  | nil =>
    rw [execute,Option.some.injEq] at ok
    subst y
    rfl
  | cons c cs ih =>
    simp at skip
    rw [execute,Option.bind_eq_some_iff] at ok
    obtain ⟨q,step,tail⟩ := ok
    cases c with
    | silent => exact (skip.1 rfl).elim
    | save => contradiction
    | resume => contradiction
    | io e =>
      cases e with
      | poll => contradiction
      | host e =>
        simp only [advance,Option.map_eq_some_iff] at step
        obtain ⟨j,_,rfl⟩ := step
        exact ih j skip.2 tail

theorem silent_return :
    Agree (sameRunner P g loans) 0 (pending t h) (pending t h) ∧
    ¬ Agree (sameRunner P g loans) 0 (attach (answer true) (pending t h))
      (attach (answer false) (pending t h)) := by
  constructor
  · exact Nodes.bounded (Programs.diagonal P) (g := g) (f := g)
      ⟨rfl,by intros; subst_vars; rfl⟩ (fun _ _ eq => eq)
      (.atCut (.active (diagonal first))) _ _
  · intro agree
    let c : Command (@Eq Bool) W := ⟨.silent,.silent,.silent⟩
    let y : Node Bool W := ⟨.active (answer true),t,h⟩
    have reached : Reach (sameRunner P g loans) (pending t h) (pending t h) [c] y y :=
      ⟨rfl,rfl⟩
    have later := necessary agree [c] y y true true (Nat.le_refl _) reached rfl rfl
    have neq : Observation.returned true = Observation.returned false :=
      congrArg Prod.fst later.current
    cases neq

def closing (b : Bool) : Term Bool := .bind (.action .close) (answer b)

theorem closing_typed (I : Interface Bool) (d : Row) (b : Bool) :
    Typed I [] d ⟨[],some .end⟩ (closing b) (fun _ => True) ⟨[],none⟩ :=
  .bind (.action .close) (.ret (.lit trivial))

def pollClose (q : Sequence.Control) : Label Bool W :=
  .io (.poll .close ⟨⟨0,q⟩,false⟩)

def atClose (t : Clock W) (h : Installed.Host) (b : Bool) : Node Bool W :=
  ⟨.active (closing b),t,h⟩

theorem retry (b : Bool) :
    advance P g loans (atClose t h b) (pollClose .wouldBlock) = some (atClose t h b) :=
  rfl

theorem after_retry (b : Bool) :
    execute P g loans (atClose t h b) [pollClose .wouldBlock,pollClose .ok,.silent] =
      some ⟨.active (answer b),t,h⟩ :=
  rfl

/-- The current readout and the blocked poll agree. The completed retry
    exposes a different Boolean without changing either owner's ledger. -/
theorem blocked_conflict :
    read P id (atClose t h true) = read P id (atClose t h false) ∧
    ¬ Agree (sameRunner P g loans) 2 (atClose t h true) (atClose t h false) := by
  refine ⟨rfl,?_⟩
  intro agree
  let poll (q) : Command (@Eq Bool) W := ⟨pollClose q,pollClose q,.io⟩
  let go : Command (@Eq Bool) W := ⟨.silent,.silent,.silent⟩
  have both := (bounded_iff _).mp agree [poll .wouldBlock,poll .ok,go] (Nat.le_refl _)
  have eq : Observation.returned true = Observation.returned false :=
    congrArg Prod.fst (Option.some.inj both)
  cases eq

end Koto.Kernel.Relational.Sequencing
